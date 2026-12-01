/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Aeneas.Std.Array

/-!
# Interface of `accounting::ring::plan_trader_ring`

`accounting::ring::plan_trader_ring` (ring.rs:108) and `accounting::ring::advance_trader_ring`
(ring.rs:19) at the program candidate 3131d3ec (`3131d3ec` of the Colada program repository):
the plan that matures the cells of a 50-cell claim ring up to an issue slot and adds `atoms` to
the issue cell, and the step that matures the cells of one side of an owner bucket up to a slot.
Their signatures as Aeneas gives them, and what they return, read through the seven fields of
`TraderRingApplyPlanVNext` and the four fields of each side of `OwnerBucketTraderVNext`.

No extracted body: `Refines` and `AdvanceRefines` state what the extracted functions return; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Ring

/-- The seven fields of `TraderRingApplyPlanVNext`, as numbers. -/
structure Plan where
  enabled : Bool
  clearMask : Nat
  issueIndex : Nat
  nextCursor : Nat
  nextMaturitySlot : Nat
  nextMatureAmount : Nat
  nextIssueCellAmount : Nat

/-- `TraderRingApplyPlanVNext::DISABLED`: every field zero, `enabled` false. -/
def disabled : Plan := ⟨false, 0, 0, 0, 0, 0, 0⟩

/-- The cells that mature when the maturity slot moves from `slot` to `slot + gap`: all 50 cells,
    in order, when `gap ≥ 50`; otherwise the cells `(slot + e) % 50` for `e = 1, …, gap`. -/
def matured (slot gap : Nat) : List Nat :=
  if 50 ≤ gap then List.range 50 else (List.range' 1 gap).map (fun e => (slot + e) % 50)

/-- The mask `m` with the bit of every cell of `cells` set. -/
def maskFrom (m : Nat) (cells : List Nat) : Nat := cells.foldl (fun m i => m ||| 2 ^ i) m

/-- `plan_trader_ring` on a ring whose cell `i` holds `ring i`, the mature amount `mature`, the
    cursor `cursor`, the maturity slot `slot`, the issue slot `issueSlot` and the issued amount
    `atoms`. With no atoms, the disabled plan. Otherwise the error codes 12 (`Overflow`: the issue
    slot plus 50, the mature amount plus the matured cells, or the issue cell plus `atoms` do not
    fit in 64 bits), `2^32 + 2` (`InvalidAccountData`: a cursor outside the ring or not the cell of
    the maturity slot) and 75 (`OperationSequenceMismatch`: an issue slot before the maturity
    slot); or the plan that clears the matured cells, moves their sum into the mature amount, sets
    the cursor and the maturity slot to the issue slot, and adds `atoms` to the issue cell (which
    counts as empty when it has just matured). -/
def plan (ring : Nat → Nat) (mature cursor slot issueSlot atoms : Nat) : Except Nat Plan :=
  if atoms = 0 then .ok disabled
  else if 2 ^ 64 ≤ issueSlot + 50 then .error 12
  else if 50 ≤ cursor ∨ cursor ≠ slot % 50 then .error (2 ^ 32 + 2)
  else if issueSlot < slot then .error 75
  else
    let cells := matured slot (issueSlot - slot)
    let total := mature + (cells.map ring).sum
    if 2 ^ 64 ≤ total then .error 12
    else
      let cell := if issueSlot % 50 ∈ cells then 0 else ring (issueSlot % 50)
      if 2 ^ 64 ≤ cell + atoms then .error 12
      else .ok ⟨true, maskFrom 0 cells, issueSlot % 50, issueSlot % 50, issueSlot, total,
        cell + atoms⟩

/-- The extracted function, the plan type and its error type, read through `read` and `code`. -/
structure Model where
  E : Type
  P : Type
  code : E → Nat
  read : P → Plan
  plan_trader_ring : Array Std.U64 50#usize → Std.U64 → Std.U8 → Std.U64 → Std.U64 → Std.U64 →
    Result (core.result.Result P E)

/-- The value of cell `i` of a ring. -/
def cell (ring : Array Std.U64 50#usize) (i : Nat) : Nat := (ring.val.getD i 0#u64).val

/-- `plan_trader_ring` returns (no panic, no failed arithmetic check) a Rust result that reads as
    `plan` of its arguments. -/
structure Refines (m : Model) : Prop where
  plan_eq : ∀ ring mature cursor slot issueSlot atoms,
    Interface.Refines m.code (m.plan_trader_ring ring mature cursor slot issueSlot atoms) m.read
      (plan (cell ring) mature.val cursor.val slot.val issueSlot.val atoms.val)

/-- One side (owner or fee) of an owner bucket: its ring cells, mature amount, cursor and
    maturity slot. -/
structure Side where
  ring : Nat → Nat
  mature : Nat
  cursor : Nat
  slot : Nat

/-- The ring `ring` with the cells of `cells` emptied. -/
def clear (ring : Nat → Nat) (cells : List Nat) (i : Nat) : Nat := if i ∈ cells then 0 else ring i

/-- `advance_trader_ring` on one side at the slot `now`: the error codes `2^32 + 2`
    (`InvalidAccountData`: a cursor outside the ring or not the cell of the maturity slot), 75
    (`OperationSequenceMismatch`: `now` before the maturity slot) and 12 (`Overflow`: the mature
    amount plus the matured cells does not fit in 64 bits); or the side with the matured cells
    emptied, their sum moved into the mature amount, and the cursor and the maturity slot set to
    `now`. -/
def advance (s : Side) (now : Nat) : Except Nat Side :=
  if 50 ≤ s.cursor ∨ s.cursor ≠ s.slot % 50 then .error (2 ^ 32 + 2)
  else if now < s.slot then .error 75
  else
    let cells := matured s.slot (now - s.slot)
    let total := s.mature + (cells.map s.ring).sum
    if 2 ^ 64 ≤ total then .error 12
    else .ok ⟨clear s.ring cells, total, now % 50, now⟩

/-- The extracted `advance_trader_ring`, the bucket and kind types, the two sides of a bucket and
    whether a kind is the owner side. -/
structure AdvanceModel where
  E : Type
  B : Type
  K : Type
  code : E → Nat
  owner : B → Side
  fee : B → Side
  isOwner : K → Bool
  advance_trader_ring : B → K → Std.U64 → Result (core.result.Result Unit E × B)

/-- The side of `b` that the kind `k` names. -/
def AdvanceModel.side (m : AdvanceModel) (k : m.K) (b : m.B) : Side :=
  if m.isOwner k then m.owner b else m.fee b

/-- `advance_trader_ring` returns (no panic, no failed arithmetic check) a Rust result that reads
    as `advance` of the side its kind names, `Ok` read as that side of the returned bucket; on
    `Ok` the other side is unchanged. -/
structure AdvanceRefines (m : AdvanceModel) : Prop where
  advance_eq : ∀ b k now, ∃ r b', m.advance_trader_ring b k now = ok (r, b') ∧
    readR m.code (fun _ => m.side k b') r = advance (m.side k b) now.val ∧
    (r = .Ok () → (if m.isOwner k then m.fee b' = m.fee b else m.owner b' = m.owner b))

end Interface.Ring
