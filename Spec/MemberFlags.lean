/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
/-!
# The member flag test `flag_above_one` of `oracle/evidence.rs` on every input

Hand-written specification of `flag_above_one` (`programs/engine/src/oracle/evidence.rs:349`,
program commit 5b65de6c, engine tree 35112c97): the flag bytes `68 + 65 i` of the members
`i < k` of a membership record, read in order. On every input: `none` where the Rust panics (the
first flag byte read lies past the end of the record), `some true` at the first flag byte above 1
read before that, otherwise `some false`. On a record that holds the `k` flag bytes, the answer is
the `.any` over the member flags that `recordOk` of `Spec/OracleEvidence.lean` uses
(`flagAboveOneAt_long`). Plain Lean on natural numbers; nothing here is extracted. This file does
not establish what the caller (`layout_row`) passes.
-/
@[expose] public section

namespace RealSpec.MemberFlags

/-- The loop of `flag_above_one` (evidence.rs:351) from member `i` over `m` members: `none` (a
    panic, an index outside the record) when the flag byte `68 + 65 i` lies past the end of the
    record, `some true` when it is above 1, otherwise the members after it. -/
def flagScan (rec : List Nat) : Nat → Nat → Option Bool
  | _, 0 => some false
  | i, m + 1 =>
    if rec.length ≤ 68 + 65 * i then none
    else if rec[68 + 65 * i]! > 1 then some true
    else flagScan rec (i + 1) m

/-- `flag_above_one` (evidence.rs:349) on every input, the record and its member count `k`: the
    loop from member 0 over `k` members. -/
def flagAboveOneAt (rec : List Nat) (k : Nat) : Option Bool := flagScan rec 0 k

/-- On a record that holds the flag bytes of the members `i .. i + m`, the loop is the `.any`
    over those flag bytes. -/
theorem flagScan_long (rec : List Nat) : ∀ (m i : Nat), 65 * (i + m) + 4 ≤ rec.length →
    flagScan rec i m = some ((List.range' i m).any (fun j => decide (rec[68 + 65 * j]! > 1)))
  | 0, _, _ => rfl
  | m + 1, i, h => by
    have h1 : ¬ rec.length ≤ 68 + 65 * i := by omega
    simp only [flagScan, h1, ↓reduceIte, List.range'_succ, List.any_cons]
    by_cases hg : rec[68 + 65 * i]! > 1
    · simp only [hg, ↓reduceIte, decide_true, Bool.true_or]
    · simp only [hg, ↓reduceIte, decide_false, Bool.false_or]
      exact flagScan_long rec m (i + 1) (by omega)

/-- On a record of at least `65 k + 4` bytes, `flag_above_one` answers the `.any` over the member
    flags used by `recordOk` (`Spec/OracleEvidence.lean`). -/
theorem flagAboveOneAt_long (rec : List Nat) (k : Nat) (h : 65 * k + 4 ≤ rec.length) :
    flagAboveOneAt rec k = some ((List.range k).any (fun i => decide (rec[68 + 65 * i]! > 1))) := by
  rw [flagAboveOneAt, flagScan_long rec k 0 (by omega), List.range_eq_range']

/-- Evaluated instance: one member whose flag byte (68) is 2. -/
theorem flagAboveOneAt_witness : flagAboveOneAt (List.replicate 68 0 ++ [2]) 1 = some true := by
  decide

/-- Evaluated instance: a record too short for the flag byte of its member panics. -/
theorem flagAboveOneAt_short : flagAboveOneAt (List.replicate 68 0) 1 = none := by decide

/-- Negative control: a flag byte of 1 is not above 1. -/
theorem flagAboveOneAt_rejects : flagAboveOneAt (List.replicate 68 0 ++ [1]) 1 ≠ some true := by
  decide

end RealSpec.MemberFlags
