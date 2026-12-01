/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.RingRows
/-!
# The module row `layout_module` of `oracle/evidence.rs` on every input

Hand-written specification, on every input, of `layout_module`
(`programs/engine/src/oracle/evidence.rs:358`, program commit 5b65de6c, engine tree 35112c97), one
row of the third loop of `layout`. It takes the 16-byte descriptor `x[o .. o + 16]` at the row's
start `o` in the geometry: an index panic when `r` is not a row of the geometry, an integer
overflow when `o + 16` passes the usize maximum `umax`, a range panic when the account is shorter
than `o + 16`. It then reads the module offset (u32 at 4) and length (u16 at 8) and the length of
the row's temporal kind in `MODULE_LENS` (an index panic for a kind from 7 on). It refuses
(`InvalidAccountData`) when the length is not that kind's, when exactly one of the offset and the
length is 0, or when a block with a length does not start at the cursor; otherwise it moves the
cursor past the block (an integer overflow when that passes `umax`). Where the row starts at
`rowStart`, its kind is at most 6 and the cursor plus the length stays inside `umax`, this is
`moduleStep` of `Spec/OracleEvidence.lean` (`moduleRowAt_eq_moduleStep`). Plain Lean on natural
numbers; nothing here is extracted. This file does not establish what the caller passes.
-/
@[expose] public section

namespace RealSpec.ModuleRow
open RealSpec.OracleEvidence (le MODULE_LENS INVALID_ACCOUNT_DATA rowStart moduleStep)
open RealSpec.RingRows (Panic)

/-- The descriptor of row `r` (evidence.rs:360) for the row starts `rows` of the geometry, on
    every input: an index panic when `r` is not a row, an overflow when the row's start plus 16
    passes `umax`, a range panic when the account `x` is shorter than that; otherwise the row's
    start. -/
def descStart (umax : Nat) (x : List Nat) (rows : List Nat) (r : Nat) : Except Panic Nat :=
  if rows.length ≤ r then .error .index
  else if umax < rows[r]! + 16 then .error .overflow
  else if x.length < rows[r]! + 16 then .error .range
  else .ok rows[r]!

/-- `layout_module` (evidence.rs:358) after its descriptor `d`, from the cursor: an index panic
    for a temporal kind (byte 3) from 7 on; `InvalidAccountData` when the length (u16 at 8) is
    not the kind's `MODULE_LENS`, when exactly one of the length and the offset (u32 at 4) is 0,
    or when a nonzero length's offset is not the cursor; an overflow when the cursor plus the
    length passes `umax`; otherwise the cursor plus the length. -/
def moduleTail (umax : Nat) (d : List Nat) (cursor : Nat) : Except Panic (Except Nat Nat) :=
  if 7 ≤ d[3]! then .error .index
  else if le d 8 2 ≠ MODULE_LENS[d[3]!]! ∨ decide (le d 8 2 = 0) ≠ decide (le d 4 4 = 0) ∨
      (le d 8 2 ≠ 0 ∧ le d 4 4 ≠ cursor) then .ok (.error INVALID_ACCOUNT_DATA)
  else if umax < cursor + le d 8 2 then .error .overflow
  else .ok (.ok (cursor + le d 8 2))

/-- `layout_module` (evidence.rs:358) on every input: the panics of `descStart`, then
    `moduleTail` on the 16 bytes at the row's start. -/
def moduleRowAt (umax : Nat) (x : List Nat) (rows : List Nat) (r cursor : Nat) :
    Except Panic (Except Nat Nat) :=
  (descStart umax x rows r).bind (fun o => moduleTail umax ((x.drop o).take 16) cursor)

/-- Evaluated instance: a zero descriptor (kind 0, no block) leaves the cursor. -/
theorem moduleRowAt_witness : moduleRowAt 3000 (List.replicate 16 0) [0] 0 5 = .ok (.ok 5) := rfl

/-- Evaluated instance: a temporal kind of 7 is an index panic. -/
theorem moduleRowAt_kind : moduleRowAt 3000 ([0, 0, 0, 7] ++ List.replicate 12 0) [0] 0 5 =
    .error .index := rfl

/-- Evaluated instance: a descriptor past the account is a range panic. -/
theorem moduleRowAt_range : moduleRowAt 3000 [] [0] 0 5 = .error .range := rfl

/-- Negative control: the cursor does not move without a block. -/
theorem moduleRowAt_rejects : moduleRowAt 3000 (List.replicate 16 0) [0] 0 5 ≠ .ok (.ok 0) := by
  rw [moduleRowAt_witness]; exact fun h => by cases h

/-- Where row `r` starts at `rowStart n r` of `Spec/OracleEvidence.lean`, its descriptor ends
    inside `umax` and the account, its temporal kind is at most 6 and the cursor plus its length
    stays inside `umax`, `moduleRowAt` is `moduleStep`. -/
theorem moduleRowAt_eq_moduleStep (umax : Nat) (x rows : List Nat) (n r cursor : Nat)
    (hr : r < rows.length) (hrow : rows[r]! = rowStart n r) (hu : rowStart n r + 16 ≤ umax)
    (hin : rowStart n r + 16 ≤ x.length) (hk : ((x.drop (rowStart n r)).take 16)[3]! ≤ 6)
    (hc : cursor + le ((x.drop (rowStart n r)).take 16) 8 2 ≤ umax) :
    moduleRowAt umax x rows r cursor = .ok (moduleStep x n cursor r) := by
  have h1 : ¬ rows.length ≤ r := by omega
  have h2 : ¬ umax < rows[r]! + 16 := by omega
  have h3 : ¬ x.length < rows[r]! + 16 := by omega
  have h7 : ¬ 7 ≤ ((x.drop (rowStart n r)).take 16)[3]! := by omega
  have h8 : ¬ umax < cursor + le ((x.drop (rowStart n r)).take 16) 8 2 := by omega
  simp only [moduleRowAt, descStart, h1, h2, h3, ↓reduceIte]
  show moduleTail umax ((x.drop rows[r]!).take 16) cursor = _
  rw [hrow]
  simp only [moduleTail, moduleStep, h7, h8, ↓reduceIte]
  split <;> rfl

/-- Witness on the parameterized model: the hypotheses of `moduleRowAt_eq_moduleStep` hold for a
    zero account, a one-entry list of row starts and a `usize` maximum of 100000
    (`moduleRowAt_eq_moduleStep_witness_ten` for the Rust's shapes). -/
theorem moduleRowAt_eq_moduleStep_witness :
    moduleRowAt 100000 (List.replicate (rowStart 1 0 + 16) 0) [rowStart 1 0] 0 5 =
      .ok (moduleStep (List.replicate (rowStart 1 0 + 16) 0) 1 5 0) := by
  have hd : ((List.replicate (rowStart 1 0 + 16) 0).drop (rowStart 1 0)).take 16 =
      List.replicate 16 0 := by
    rw [List.drop_replicate, Nat.add_sub_cancel_left, List.take_replicate, Nat.min_self]
  exact moduleRowAt_eq_moduleStep 100000 _ _ 1 0 5 (by decide) rfl (by decide)
    (Nat.le_of_eq (List.length_replicate ..).symm) (by rw [hd]; decide) (by rw [hd]; decide)

set_option maxRecDepth 20000 in
/-- Source-shaped witness: the hypotheses of `moduleRowAt_eq_moduleStep` hold for a zero account,
    the ten row starts of a geometry (row 0 at `rowStart 1 0`, the nine others 0) and the 64-bit
    `usize` maximum `2^64 - 1`. -/
theorem moduleRowAt_eq_moduleStep_witness_ten :
    moduleRowAt (2 ^ 64 - 1) (List.replicate (rowStart 1 0 + 16) 0)
        (rowStart 1 0 :: List.replicate 9 0) 0 5 =
      .ok (moduleStep (List.replicate (rowStart 1 0 + 16) 0) 1 5 0) := by
  have hd : ((List.replicate (rowStart 1 0 + 16) 0).drop (rowStart 1 0)).take 16 =
      List.replicate 16 0 := by
    rw [List.drop_replicate, Nat.add_sub_cancel_left, List.take_replicate, Nat.min_self]
  exact moduleRowAt_eq_moduleStep (2 ^ 64 - 1) _ _ 1 0 5 (by decide) rfl (by decide)
    (Nat.le_of_eq (List.length_replicate ..).symm) (by rw [hd]; decide) (by rw [hd]; decide)

end RealSpec.ModuleRow
