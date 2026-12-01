/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.OracleEvidence
/-!
# The ring rows of `oracle/evidence.rs` on every input

Hand-written specification, on every input, of the two row helpers that read a row's ring:
`contributor_ring_slot_row` (`programs/engine/src/oracle/evidence.rs:383`) and
`classic_live_depth_row` (:413), program commit 5b65de6c, engine tree 35112c97. Both first take
the ring of row `r`, `x[o + RING_AT .. o + RING_AT + RING_LEN]` for the row's start `o` in the
geometry. They panic when `r` is not a row of the geometry (an index outside an array), when
`o + 944` passes the usize maximum `umax` (an integer overflow), and when the account is shorter
than `o + 944` (a slice range outside the slice). Otherwise they answer `ringSlotStep` and
`depthStep` of `Spec/OracleEvidence.lean` at `o`. Plain Lean on natural numbers; nothing here is
extracted. This file does not establish what the callers pass.

The evaluated instances on `[0]` exercise the parameterized model on a one-entry list of row
starts and small `usize` maxima; the instances named `…_ten` take the Rust's shapes: the ten row
starts of a `Geometry`, the 64-bit `usize` maximum `2^64 - 1`, the index stop at row 10 and an
overflow reached with a representable row start.
-/
@[expose] public section

namespace RealSpec.RingRows
open RealSpec.OracleEvidence (ringSlotStep depthStep)

/-- How a helper panics: an index outside an array or a slice (`index`), an integer overflow
    (`overflow`), or a slice range outside the slice (`range`). -/
inductive Panic where
  | index
  | overflow
  | range
deriving DecidableEq

/-- The ring of row `r` (evidence.rs:385 and :415) for the row starts `rows` of the geometry, on
    every input: an index panic when `r` is not a row, an overflow when the row's start plus 944
    passes `umax`, a range panic when the account `x` is shorter than that; otherwise the row's
    start. -/
def ringStart (umax : Nat) (x : List Nat) (rows : List Nat) (r : Nat) : Except Panic Nat :=
  if rows.length ≤ r then .error .index
  else if umax < rows[r]! + 944 then .error .overflow
  else if x.length < rows[r]! + 944 then .error .range
  else .ok rows[r]!

/-- `contributor_ring_slot_row` (evidence.rs:383) on every input: the panics of `ringStart`,
    otherwise `ringSlotStep` at the row's start from the state `st` (bits seen, oldest newest slot
    over all rows, oldest over the contributors). A refusal is projected to its error code: the
    state the Rust returns with it (`seen` and `oldest` unchanged, `all` lowered to
    `min all newest`, evidence.rs:387) is not part of this value; the theorem the census row of
    `contributor_ring_slot_row` cites states it on the refusal branch. -/
def ringSlotRowAt (umax : Nat) (x : List Nat) (rows : List Nat) (r mask nowSlot : Nat)
    (st : Nat × Nat × Nat) : Except Panic (Except Nat (Nat × Nat × Nat)) :=
  (ringStart umax x rows r).map (ringSlotStep x mask nowSlot st)

/-- `classic_live_depth_row` (evidence.rs:413) on every input: the panics of `ringStart`,
    otherwise `depthStep` at the row's start from the state `st` (bits seen, depth). -/
def liveDepthRowAt (umax : Nat) (x : List Nat) (rows : List Nat) (r slot mask : Nat)
    (st : Nat × Nat) : Except Panic (Except Nat (Nat × Nat)) :=
  (ringStart umax x rows r).map (depthStep x mask slot st)

/-- A row inside the account, its ring end at most `umax`: the row's start. -/
theorem ringStart_ok (umax : Nat) (x rows : List Nat) (r : Nat) (hr : r < rows.length)
    (hu : rows[r]! + 944 ≤ umax) (hx : rows[r]! + 944 ≤ x.length) :
    ringStart umax x rows r = .ok rows[r]! := by
  have h1 : ¬ rows.length ≤ r := by omega
  have h2 : ¬ umax < rows[r]! + 944 := by omega
  have h3 : ¬ x.length < rows[r]! + 944 := by omega
  simp only [ringStart, h1, h2, h3, ↓reduceIte]

/-- Evaluated instance of the parameterized model: row 1 of a one-entry list is an index panic
    (`ringStart_index_ten` for the ten entries of the Rust). -/
theorem ringStart_index : ringStart 3000 [] [0] 1 = .error .index := rfl

/-- Evaluated instance of the parameterized model: a ring end above a `usize` maximum of 900 is an
    overflow (`ringStart_overflow_ten` on the 64-bit `usize`). -/
theorem ringStart_overflow : ringStart 900 [] [0] 0 = .error .overflow := rfl

/-- Evaluated instance of the parameterized model: a ring end past the account is a range
    panic. -/
theorem ringStart_range : ringStart 3000 [] [0] 0 = .error .range := rfl

/-- Evaluated instance of the parameterized model: a 944-byte account holds the ring of the row
    at 0. -/
theorem ringStart_witness : ringStart 3000 (List.replicate 944 0) [0] 0 = .ok 0 :=
  ringStart_ok 3000 _ [0] 0 (by decide) (by decide) (by rw [List.length_replicate]; decide)

/-- Negative control: an account shorter than the ring gives no row start. -/
theorem ringStart_rejects : ringStart 3000 [] [0] 0 ≠ .ok 0 := by
  rw [ringStart_range]; exact fun h => by cases h

set_option maxRecDepth 20000 in
/-- Source-shaped instance, on the 64-bit `usize` and the ten row starts of a geometry: row 10 is
    an index panic. -/
theorem ringStart_index_ten : ringStart (2 ^ 64 - 1) [] (List.replicate 10 0) 10 = .error .index :=
  rfl

set_option maxRecDepth 20000 in
/-- Source-shaped instance: a row starting at `2^64 - 944`, a `usize`, has its ring end at `2^64`,
    past the 64-bit `usize` maximum: an overflow. -/
theorem ringStart_overflow_ten :
    ringStart (2 ^ 64 - 1) [] ((2 ^ 64 - 944) :: List.replicate 9 0) 0 = .error .overflow := rfl

set_option maxRecDepth 20000 in
/-- Source-shaped instance: row 1 of a ten-entry geometry, at offset 0, on an empty account is a
    range panic. -/
theorem ringStart_range_ten : ringStart (2 ^ 64 - 1) [] (List.replicate 10 0) 1 = .error .range :=
  rfl

set_option maxRecDepth 20000 in
/-- Source-shaped instance: the hypotheses of `ringStart_ok` hold for row 0 of a ten-entry
    geometry on a 944-byte account and the 64-bit `usize`. -/
theorem ringStart_witness_ten :
    ringStart (2 ^ 64 - 1) (List.replicate 944 0) (List.replicate 10 0) 0 = .ok 0 :=
  ringStart_ok _ _ (List.replicate 10 0) 0 (by decide) (by decide)
    (by rw [List.length_replicate]; decide)

end RealSpec.RingRows
