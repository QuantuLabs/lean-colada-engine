/-
  `diffcheck`: runs every specification on the inputs of `diff/vectors/*.jsonl` and compares its
  result (value and error variant) with the Rust's. See `docs/DIFF.md`.

  Usage: `diffcheck [DIR]` (default `diff/vectors`). Exit code 1 on any mismatch or unreadable row.
-/
import ColadaEngine.Diff.Wire

open Lean (Json)
open ColadaEngine.Diff

structure Tally where
  rows : Nat := 0
  ok : Nat := 0
  mismatches : Nat := 0
  skipped : Nat := 0
  shown : Array String := #[]

def maxShown : Nat := 3

def Tally.miss (t : Tally) (detail : String) : Tally :=
  { t with mismatches := t.mismatches + 1,
           shown := if t.shown.size < maxShown then t.shown.push detail else t.shown }

/-- Checks one vector line. -/
def checkRow (w : Wire) (t : Tally) (line : String) : Tally :=
  let t := { t with rows := t.rows + 1 }
  match (do
    let row ← Json.parse line
    let i ← field row "in"
    let out ← field row "out"
    pure (i, out) : Except String (Json × Json)) with
  | .error e => t.miss s!"  unreadable row ({e}): {line}"
  | .ok (i, out) =>
    match out.getObjVal? "panic" with
    | .ok msg =>
      match w.domain i with
      | .ok false => { t with skipped := t.skipped + 1 }
      | .ok true => t.miss s!"  Rust panics ({msg.compress}) inside the specification's domain: {line}"
      | .error e => t.miss s!"  domain check failed ({e}): {line}"
    | .error _ =>
      match w.run i with
      | .error e => t.miss s!"  input not decoded ({e}): {line}"
      | .ok results =>
        let bad := results.filter (fun (_, r) => r.compress != out.compress)
        if bad.isEmpty then { t with ok := t.ok + 1 }
        else
          let got := ", ".intercalate (results.map (fun (l, r) => s!"{l}={r.compress}"))
          t.miss s!"  in={i.compress}\n    rust={out.compress}\n    {got}"

def checkLines (w : Wire) (h : IO.FS.Handle) : IO Tally := do
  let mut t : Tally := {}
  repeat
    let line ← h.getLine
    if line.isEmpty then break
    let line := line.trimAsciiEnd.toString
    unless line.isEmpty do t := checkRow w t line
  return t

def functionOf (header : String) : Except String String := do
  (← Json.parse header).getObjValAs? String "function"

def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "diff/vectors"
  unless ← dir.isDir do
    IO.eprintln s!"no vector directory {dir}: run scripts/diff-vectors.sh"
    return 2
  let entries ← dir.readDir
  let files := (entries.filter (·.fileName.endsWith ".jsonl")).qsort (·.fileName < ·.fileName)
  let mut checked := 0
  let mut rows := 0
  let mut mismatches := 0
  let mut notWired : Array String := #[]
  for e in files do
    let h ← IO.FS.Handle.mk e.path .read
    let header := (← h.getLine).trimAsciiEnd.toString
    let name ← match functionOf header with
      | .ok n => pure n
      | .error err => do
        IO.println s!"{e.fileName}: bad header ({err})"
        mismatches := mismatches + 1
        continue
    match wires.find? (·.name == name) with
    | none => notWired := notWired.push name
    | some w =>
      let t ← checkLines w h
      checked := checked + 1
      rows := rows + t.rows
      mismatches := mismatches + t.mismatches
      IO.println s!"{name} {t.rows} {t.ok} {t.mismatches} {t.skipped}"
      for s in t.shown do IO.println s
  let nw := if notWired.isEmpty then "none" else ",".intercalate notWired.toList
  IO.println s!"functions={checked}/{files.size} rows={rows} mismatches={mismatches} not_wired={nw}"
  return if mismatches == 0 then 0 else 1
