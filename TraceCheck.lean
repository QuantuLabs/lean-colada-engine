/-
  `tracecheck DIR`: replay the Percolator traces and check the per-function vectors written by
  `percolator-vectors` (format: `docs/TRACES.md`) against the Lean model. See
  `docs/TRACE_CHECK.md`.
-/
import ColadaEngine.DiffPercolator.Ops
import ColadaEngine.DiffPercolator.Vectors
import ColadaEngine.DiffPercolator.Readers

open Lean ColadaEngine.Percolator ColadaEngine.DiffPercolator

structure OpStat where
  steps : Nat := 0
  ok : Nat := 0
  resultMismatch : Nat := 0
  stateMismatch : Nat := 0
  notWired : Nat := 0

structure Run where
  stats : Std.HashMap String OpStat := {}
  divergences : Array String := #[]
  totalDivergences : Nat := 0
  steps : Nat := 0
  resultMismatches : Nat := 0
  stateMismatches : Nat := 0
  notWired : Std.HashSet String := {}
  decodeErrors : Nat := 0

abbrev RunM := StateT Run IO

def bump (op : String) (f : OpStat → OpStat) : RunM Unit :=
  modify fun r => { r with stats := r.stats.insert op (f (r.stats.getD op {})) }

def record (msg : String) : RunM Unit := do
  modify fun r => { r with totalDivergences := r.totalDivergences + 1 }
  if (← get).divergences.size < 5 then
    modify fun r => { r with divergences := r.divergences.push msg }
  -- every divergence goes to stderr, one line, for the model-error report
  IO.eprintln (msg.replace "\n" " | ")

def describe (file : String) (step : String) (op : String) (args : Json) : String :=
  s!"trace {file} step {step} op {op} owner {owner op}\n  args {args.compress}"

/-- Replay one trace file, line by line. -/
def replayFile (path : System.FilePath) : RunM Unit := do
  let h ← IO.FS.Handle.mk path .read
  let file := path.fileName.getD path.toString
  let header ← match Json.parse (← h.getLine) with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"{file}: header: {e}")
  let M ← match fnat header "max_accounts" with
    | .ok m => pure m
    | .error e => throw (IO.userError s!"{file}: {e}")
  let mut model : Option RiskEngine := none
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let j ← match Json.parse line with
      | .ok j => pure j
      | .error e => throw (IO.userError s!"{file}: {e}")
    let step := (j.getObjValAs? String "step").toOption.getD "?"
    let op := (j.getObjValAs? String "op").toOption.getD "?"
    let args := (j.getObjVal? "args").toOption.getD .null
    let some rustOut := (do decodeOutcome (← jget j "out")).toOption
      | throw (IO.userError s!"{file} step {step}: no outcome")
    modify fun r => { r with steps := r.steps + 1 }
    bump op fun s => { s with steps := s.steps + 1 }
    -- views: outcome only, state unchanged
    if op.startsWith "view." then
      match model with
      | none => bump op fun s => { s with notWired := s.notWired + 1 }
      | some e =>
        match applyView M e op args with
        | .error msg =>
          modify fun r => { r with decodeErrors := r.decodeErrors + 1 }
          record s!"{describe file step op args}\n  decode error: {msg}"
        | .ok none =>
          bump op fun s => { s with notWired := s.notWired + 1 }
          modify fun r => { r with notWired := r.notWired.insert op }
        | .ok (some out) =>
          if out.same rustOut then bump op fun s => { s with ok := s.ok + 1 }
          else
            bump op fun s => { s with resultMismatch := s.resultMismatch + 1 }
            modify fun r => { r with resultMismatches := r.resultMismatches + 1 }
            record s!"{describe file step op args}\n  result: model {out.render} rust {rustOut.render}"
      continue
    let rustState ← match (do decodeState M (← jget j "state")) with
      | .ok s => pure s
      | .error e => throw (IO.userError s!"{file} step {step}: state: {e}")
    let applied : D (Option Applied) :=
      if step == "0" then (applyInit M op args).map some
      else match model with
        | none => .ok none
        | some e => applyOp M e op args
    match applied with
    | .error msg =>
      modify fun r => { r with decodeErrors := r.decodeErrors + 1 }
      record s!"{describe file step op args}\n  decode error: {msg}"
    | .ok none =>
      bump op fun s => { s with notWired := s.notWired + 1 }
      modify fun r => { r with notWired := r.notWired.insert op }
    | .ok (some ap) =>
      -- on `err` / `panic` the runtime rolls back: the model must be unchanged
      let prev := if step == "0" then some (zeroEngine M) else model
      let after := match ap.out with
        | .ok _ => ap.state
        | _ => prev
      let resOk := ap.out.same rustOut
      let diffs := match after with
        | some s => diffStates s rustState
        | none => #[("<state>", "<none>", "<rust state>")]
      -- step 0 `new` has no prior state; a rolled-back `new` panic has no state to compare
      let diffs := if step == "0" && !(match ap.out with | .ok _ => true | _ => false) then #[]
        else diffs
      if resOk && diffs.isEmpty then bump op fun s => { s with ok := s.ok + 1 }
      else
        if !resOk then
          bump op fun s => { s with resultMismatch := s.resultMismatch + 1 }
          modify fun r => { r with resultMismatches := r.resultMismatches + 1 }
        if !diffs.isEmpty then
          bump op fun s => { s with stateMismatch := s.stateMismatch + 1 }
          modify fun r => { r with stateMismatches := r.stateMismatches + 1 }
        let fields := diffs.toList.take 40 |>.map fun (k, m, r) => s!"\n  {k}: model {m} rust {r}"
        record (describe file step op args ++
          s!"\n  result: model {ap.out.render} rust {rustOut.render}" ++ String.join fields ++
          (if diffs.size > 40 then s!"\n  … {diffs.size - 40} more fields" else ""))
    -- continue from the Rust state (identical to the model's when there was no divergence)
    model := some rustState

def main (argv : List String) : IO UInt32 := do
  let dir : System.FilePath := argv.headD "vectors"
  let entries ← dir.readDir
  let names := (entries.map (·.fileName)).qsort (· < ·)
  let traces := names.filter fun n => n.startsWith "percolator.trace." && n.endsWith ".jsonl"
  let vecs := names.filter fun n => n.startsWith "percolator." && !n.startsWith "percolator.trace."
    && n.endsWith ".jsonl"
  -- per-function vectors
  let mut vecChecked := 0
  let mut vecMismatches := 0
  let mut unchecked : Array String := #[]
  for n in vecs do
    let r ← checkVectorFile readerEvaluator (dir / n)
    match r with
    | none => unchecked := unchecked.push n
    | some (cnt, bad, first) =>
      vecChecked := vecChecked + 1
      vecMismatches := vecMismatches + bad
      IO.println s!"vector {n} {cnt} {bad}{if bad > 0 then " first: " ++ first else ""}"
  for n in unchecked do IO.println s!"vector {n} not_wired"
  -- traces
  let ((), run) ← (traces.forM fun (n : String) => replayFile (dir / n)).run {}
  IO.println "op steps ok result_mismatch state_mismatch not_wired"
  let views := (run.stats.toList.map (·.1)).filter (·.startsWith "view.")
  for op in ["new"] ++ allOps ++ (views.toArray.qsort (· < ·)).toList do
    let s := run.stats.getD op {}
    IO.println s!"{op} {s.steps} {s.ok} {s.resultMismatch} {s.stateMismatch} {s.notWired}"
  for d in run.divergences do IO.println s!"DIVERGENCE {d}"
  let wired := allOps.filter fun op =>
    !run.notWired.contains op && (run.stats.getD op {}).steps > 0
  let nw := allOps.filter fun op => run.notWired.contains op
  let nwViews := views.filter fun op => run.notWired.contains op
  IO.println s!"traces={traces.size} divergences={run.totalDivergences} decode_errors={run.decodeErrors} views_not_wired={",".intercalate nwViews}"
  IO.println s!"ops={wired.length}/30 steps={run.steps} result_mismatches={run.resultMismatches} state_mismatches={run.stateMismatches} vector_files={vecChecked}/{vecs.size} vector_mismatches={vecMismatches} not_wired={",".intercalate nw}"
  let bad := run.resultMismatches + run.stateMismatches + vecMismatches + run.decodeErrors
  return if bad > 0 then 1 else 0
