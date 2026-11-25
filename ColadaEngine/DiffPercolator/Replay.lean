/-
  The trace replay loop (`docs/TRACE_CHECK.md`), parameterised by the model dispatch so that
  model modules that cannot share one environment are replayed by the same code.
-/
import ColadaEngine.DiffPercolator.Codec

namespace ColadaEngine.DiffPercolator

open Lean ColadaEngine.Percolator

/-- A model dispatch: mutating ops, views, and the branch that owns each op. -/
structure Dispatch where
  op : Nat → RiskEngine → String → Json → D (Option Applied)
  view : Nat → RiskEngine → String → Json → D (Option Outcome)
  owner : String → String

/-- The 30 mutating ops of `docs/TRACES.md`. -/
def allOps : List String :=
  ["init_in_place", "set_pnl", "set_capital", "recompute_aggregates", "add_user", "add_lp",
   "settle_maintenance_fee", "set_owner", "set_reserved_pnl", "deposit_fee_credits",
   "add_fee_credits", "set_risk_reduction_threshold", "close_account", "garbage_collect_dust",
   "keeper_crank", "liquidate_at_oracle", "update_warmup_slope", "accrue_funding",
   "set_funding_rate_for_next_interval", "accrue_funding_with_rate", "touch_account",
   "settle_mark_to_oracle", "touch_account_full", "deposit", "withdraw", "execute_trade",
   "settle_loss_only", "settle_warmup_to_capital", "top_up_insurance_fund", "advance_slot"]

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
  flagChecked : Nat := 0
  flagMismatches : Nat := 0

abbrev RunM := StateT Run IO

def bump (op : String) (f : OpStat → OpStat) : RunM Unit :=
  modify fun r => { r with stats := r.stats.insert op (f (r.stats.getD op {})) }

def record (msg : String) : RunM Unit := do
  modify fun r => { r with totalDivergences := r.totalDivergences + 1 }
  if (← get).divergences.size < 5 then
    modify fun r => { r with divergences := r.divergences.push msg }
  -- every divergence goes to stderr, one line, for the model-error report
  IO.eprintln (msg.replace "\n" " | ")

def describe (d : Dispatch) (file : String) (step : String) (op : String) (args : Json) : String :=
  s!"trace {file} step {step} op {op} owner {d.owner op}\n  args {args.compress}"

/-- Replay one trace file, line by line. -/
def replayFile (d : Dispatch) (path : System.FilePath) : RunM Unit := do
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
        match d.view M e op args with
        | .error msg =>
          modify fun r => { r with decodeErrors := r.decodeErrors + 1 }
          record s!"{describe d file step op args}\n  decode error: {msg}"
        | .ok none =>
          bump op fun s => { s with notWired := s.notWired + 1 }
          modify fun r => { r with notWired := r.notWired.insert op }
        | .ok (some out) =>
          if out.same rustOut then bump op fun s => { s with ok := s.ok + 1 }
          else
            bump op fun s => { s with resultMismatch := s.resultMismatch + 1 }
            modify fun r => { r with resultMismatches := r.resultMismatches + 1 }
            record s!"{describe d file step op args}\n  result: model {out.render} rust {rustOut.render}"
      continue
    let rustState ← match (do decodeState M (← jget j "state")) with
      | .ok s => pure s
      | .error e => throw (IO.userError s!"{file} step {step}: state: {e}")
    let applied : D (Option Applied) :=
      if step == "0" then (applyInit M op args).map some
      else match model with
        | none => .ok none
        | some e => d.op M e op args
    match applied with
    | .error msg =>
      modify fun r => { r with decodeErrors := r.decodeErrors + 1 }
      record s!"{describe d file step op args}\n  decode error: {msg}"
    | .ok none =>
      bump op fun s => { s with notWired := s.notWired + 1 }
      modify fun r => { r with notWired := r.notWired.insert op }
    | .ok (some ap) =>
      -- on `err` / `panic` the runtime rolls back: the model must be unchanged
      let prev := if step == "0" then some (zeroEngine M) else model
      let after := match ap.out with
        | .ok _ => ap.state
        | _ => prev
      -- the model's pre-failure mutations against the Rust flag, where the model exposes them
      match ap.failDiffered, (j.getObjVal? "rolled_back_state_differed").toOption with
      | some b, some (.bool rb) =>
        modify fun r => { r with flagChecked := r.flagChecked + 1 }
        if b != rb && rustOut.same ap.out then
          modify fun r => { r with flagMismatches := r.flagMismatches + 1 }
          record s!"{describe d file step op args}\n  rolled_back_state_differed: model {b} rust {rb}"
      | _, _ => pure ()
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
        record (describe d file step op args ++
          s!"\n  result: model {ap.out.render} rust {rustOut.render}" ++ String.join fields ++
          (if diffs.size > 40 then s!"\n  … {diffs.size - 40} more fields" else ""))
    -- continue from the Rust state (identical to the model's when there was no divergence)
    model := some rustState


/-- Per-op table, the first divergences, and the summary line; returns the mismatch count. -/
def report (run : Run) (vecChecked vecTotal vecMismatches : Nat) : IO Nat := do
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
  IO.println s!"rolled_back_state_differed checked={run.flagChecked} mismatches={run.flagMismatches}"
  IO.println s!"traces_divergences={run.totalDivergences} decode_errors={run.decodeErrors} views_not_wired={",".intercalate nwViews}"
  IO.println s!"ops={wired.length}/30 steps={run.steps} result_mismatches={run.resultMismatches} state_mismatches={run.stateMismatches} vector_files={vecChecked}/{vecTotal} vector_mismatches={vecMismatches} not_wired={",".intercalate nw}"
  return run.resultMismatches + run.stateMismatches + vecMismatches + run.decodeErrors +
    run.flagMismatches

/-- Check every vector file and replay every trace of `dir`; returns the mismatch count. -/
def runAll (d : Dispatch) (vec : System.FilePath → IO (Option (Nat × Nat × String)))
    (dir : System.FilePath) : IO Nat := do
  let entries ← dir.readDir
  let names := (entries.map (·.fileName)).qsort (· < ·)
  let traces := names.filter fun n => n.startsWith "percolator.trace." && n.endsWith ".jsonl"
  let vecs := names.filter fun n => n.startsWith "percolator." && !n.startsWith "percolator.trace."
    && n.endsWith ".jsonl"
  if traces.isEmpty && vecs.isEmpty then
    IO.println s!"no percolator vector or trace file in {dir}"
    return 1
  let mut vecChecked := 0
  let mut vecMismatches := 0
  let mut unchecked : Array String := #[]
  for n in vecs do
    match ← vec (dir / n) with
    | none => unchecked := unchecked.push n
    | some (cnt, bad, first) =>
      vecChecked := vecChecked + 1
      vecMismatches := vecMismatches + bad
      IO.println s!"vector {n} {cnt} {bad}{if bad > 0 then " first: " ++ first else ""}"
  for n in unchecked do IO.println s!"vector {n} not_wired"
  let ((), run) ← (traces.forM fun (n : String) => replayFile d (dir / n)).run {}
  report run vecChecked vecs.size vecMismatches

end ColadaEngine.DiffPercolator
