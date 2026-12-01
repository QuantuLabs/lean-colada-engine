/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.Basic
public import Interface.OracleEvidence
public import Spec.RingRows
/-!
# Interface of the ring rows of `oracle/evidence.rs`

`contributor_ring_slot_row` (`programs/engine/src/oracle/evidence.rs:383`) and
`classic_live_depth_row` (:413), at the program commit 5b65de6c (engine tree 35112c97), with the
signatures Aeneas gives them, and `Refines` on every input: each one panics as `ringSlotRowAt` and
`liveDepthRowAt` of `Spec/RingRows.lean` say (an index outside an array as `arrayOutOfBounds`, an
integer overflow as `integerOverflow`, a slice range outside the slice as `panic`), and otherwise
returns their answer. The geometry is the extraction's type `G`, read through `rows`, the start of
each of its rows; the account is read as the list of its byte values
(`Interface.OracleEvidence.bytes`), an error as its code. On a refusal, the values the helper
leaves in its `&mut` outputs are not stated (the callers stop at the refusal). This file states
the properties; it does not prove them and does not establish what the callers pass.
-/
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RingRows
open RealSpec.RingRows
open Interface.OracleEvidence (bytes)

/-- The failure of the extraction for a panic of the specification. -/
def panicError : Panic → Error
  | .index => .arrayOutOfBounds
  | .overflow => .integerOverflow
  | .range => .panic

/-- `x` fails as the panic of `s`, or returns an answer that reads through `f` as `s`'s answer. -/
def RefinesX {R V : Type} (x : Result R) (f : R → V) (s : Except Panic V) : Prop :=
  match s with
  | .error p => x = fail (panicError p)
  | .ok v => ∃ r, x = ok r ∧ f r = v

/-- The answer of `contributor_ring_slot_row`: `Ok` with the bits seen and the two slots, or the
    error's code. -/
def slotR {E : Type} (code : E → Nat)
    (res : core.result.Result Unit E × Std.U64 × Std.U64 × Std.U64) :
    Except Nat (Nat × Nat × Nat) :=
  match res.1 with
  | .Ok _ => .ok (res.2.1.val, res.2.2.1.val, res.2.2.2.val)
  | .Err e => .error (code e)

/-- The answer of `classic_live_depth_row`: `Ok` with the bits seen and the depth, or the error's
    code. -/
def depthR {E : Type} (code : E → Nat) (res : core.result.Result Unit E × Std.U64 × Std.U128) :
    Except Nat (Nat × Nat) :=
  match res.1 with
  | .Ok _ => .ok (res.2.1.val, res.2.2.val)
  | .Err e => .error (code e)

/-- `contributor_ring_slot_row` as Aeneas extracts it, with the extraction's error type and its
    code, the geometry type `G` and the start of each row of a geometry. -/
structure SlotModel where
  E : Type
  code : E → Nat
  G : Type
  rows : G → List Nat
  contributor_ring_slot_row : Slice Std.U8 → G → Std.Usize → Std.U64 → Std.U64 → Std.U64 →
    Std.U64 → Std.U64 → Result ((core.result.Result Unit E) × Std.U64 × Std.U64 × Std.U64)

/-- On every input, `contributor_ring_slot_row` refines `ringSlotRowAt`. -/
structure SlotRefines (m : SlotModel) : Prop where
  contributor_ring_slot_row : ∀ x g r mask nowSlot seen all oldest,
    RefinesX (m.contributor_ring_slot_row x g r mask nowSlot seen all oldest) (slotR m.code)
      (ringSlotRowAt Usize.max (bytes x) (m.rows g) r.val mask.val nowSlot.val
        (seen.val, all.val, oldest.val))

/-- `classic_live_depth_row` as Aeneas extracts it, with the extraction's error type and its
    code, the geometry type `G` and the start of each row of a geometry. -/
structure DepthModel where
  E : Type
  code : E → Nat
  G : Type
  rows : G → List Nat
  classic_live_depth_row : Slice Std.U8 → G → Std.Usize → Std.U64 → Std.U64 → Std.U64 →
    Std.U128 → Result ((core.result.Result Unit E) × Std.U64 × Std.U128)

/-- On every input, `classic_live_depth_row` refines `liveDepthRowAt`. -/
structure DepthRefines (m : DepthModel) : Prop where
  classic_live_depth_row : ∀ x g r slot mask seen depth,
    RefinesX (m.classic_live_depth_row x g r slot mask seen depth) (depthR m.code)
      (liveDepthRowAt Usize.max (bytes x) (m.rows g) r.val slot.val mask.val
        (seen.val, depth.val))

end Interface.RingRows
