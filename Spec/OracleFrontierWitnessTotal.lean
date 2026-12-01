/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OracleFrontierTotal

/-!
# `validate_witness` on every snapshot

`Spec/OracleFrontier.lean` states `validate_witness` (`oracle/frontier.rs:172` under
programs/engine/src, program commit 5b65de6c) with default zero reads past the end of the
snapshot, where the Rust stops. Two of its reads are of the snapshot, both ranges
`&s[a..a + 8]`: the revision at 96 and the index at 294. `validateWitnessTotal` answers, for every
witness and snapshot, `validateWitness` from 302 bytes on; below, the checks in the order of the
code: the three checks of the witness alone (`witness-header`, `witness-format`,
`witness-reserved`), the revision read (a range stop on fewer than 104 bytes) and its check
(`witness-revision`), then the index check (`witness-index`), whose read stops when the index byte
is below 64. `validateWitnessTotal_of_le` states the agreement inside the premise. Nothing
extracted.
-/

@[expose] public section

namespace RealSpec.OracleFrontier

/-- `validate_witness` on every input: `validateWitness` on a snapshot of at least 302 bytes.
    Below: `witness-header`, `witness-format` and `witness-reserved` on the witness alone; a range
    stop at the revision read `&s[96..104]` on fewer than 104 bytes; `witness-revision` when the
    revisions differ; `witness-index` when the index byte is 64 or more; a range stop at the index
    read `&s[294..302]` otherwise. -/
def validateWitnessTotal (w l : List Nat) : Except Stop (Except Rule Unit) :=
  if 302 ≤ l.length then .ok (validateWitness w l)
  else if !(decide (w.length = WITNESS_LEN) && decide (range w 0 8 = WITNESS_MAGIC) &&
      decide (u16 w 8 = 0) && decide (u16 w 10 = WITNESS_LEN)) then .ok (.error .witnessHeader)
  else if !(decide (w[13]! = 1) && decide (w[15]! = 0)) then .ok (.error .witnessFormat)
  else if !zero (range w 128 136) then .ok (.error .witnessReserved)
  else if l.length < 104 then .error .panic
  else if u64 w 16 ≠ u64 l 96 then .ok (.error .witnessRevision)
  else if 64 ≤ w[14]! then .ok (.error .witnessIndex)
  else .error .panic

theorem validateWitnessTotal_of_le {w l : List Nat} (h : 302 ≤ l.length) :
    validateWitnessTotal w l = .ok (validateWitness w l) := by
  simp only [validateWitnessTotal, h, ↓reduceIte]

/-- A witness of 136 bytes that passes `witness-header`, `witness-format` and
    `witness-reserved`, with revision 0 and index byte 0. -/
def witnessZero : List Nat := WITNESS_MAGIC ++ [0, 0, 136, 0, 0, 1, 0, 0] ++ List.replicate 120 0

set_option maxRecDepth 4000 in
/-- On the empty snapshot the existing specification answers `witness-index`, through its default
    zero reads; the total one stops at the revision read `&s[96..104]`. -/
theorem validateWitnessTotal_empty :
    validateWitness witnessZero [] = .error .witnessIndex ∧
      validateWitnessTotal witnessZero [] = .error .panic :=
  ⟨rfl, rfl⟩

set_option maxRecDepth 4000 in
/-- On 200 zero bytes the revisions agree, and the index read `&s[294..302]` stops. -/
theorem validateWitnessTotal_zeros200 :
    validateWitnessTotal witnessZero (List.replicate 200 0) = .error .panic :=
  rfl

/-- The checks of the witness come before any read of the snapshot: an empty witness is refused
    with `witness-header`, even on an empty snapshot. -/
theorem validateWitnessTotal_header :
    validateWitnessTotal [] [] = .ok (.error .witnessHeader) :=
  rfl

set_option maxRecDepth 4000 in
/-- On 302 zero bytes, inside the premise, the answer is `validateWitness`'s: `witness-index`
    (the index read is 0, not `2^0`). -/
theorem validateWitnessTotal_zeros302 :
    validateWitnessTotal witnessZero (List.replicate 302 0) = .ok (.error .witnessIndex) :=
  rfl

end RealSpec.OracleFrontier
