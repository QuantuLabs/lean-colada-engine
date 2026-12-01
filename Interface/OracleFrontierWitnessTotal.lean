/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleFrontierTotal
public import Spec.OracleFrontierWitnessTotal

/-!
# `validate_witness` on every snapshot

`Interface.OracleFrontier.Refines` states `validate_witness` (`oracle/frontier.rs:172` under
programs/engine/src, program commit 5b65de6c) on the snapshots of at least 302 bytes.
`WitnessStops` states its outcome on the shorter ones, as
`RealSpec.OracleFrontier.validateWitnessTotal` gives it, and `validate_witness_total` joins the
two into one statement for every witness and snapshot, beside the other frontier statements of
`Interface/OracleFrontierTotal.lean`.

No extracted body: the extracted code and the proof that it satisfies `WitnessStops` are kept
outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleFrontierTotal
open Interface.OracleFrontier

/-- `validate_witness` on a snapshot shorter than 302 bytes: the outcome of
    `RealSpec.OracleFrontier.validateWitnessTotal`. -/
structure WitnessStops (m : Model) : Prop where
  validate_witness : ∀ w s : Slice Std.U8, s.val.length < 302 →
    Outcome id (m.validate_witness w s)
      ((RealSpec.OracleFrontier.validateWitnessTotal (vals w.val) (vals s.val)).map toR)

/-- `validate_witness` on every input. -/
theorem validate_witness_total {m : Model} (h : Interface.OracleFrontier.Refines m)
    (t : WitnessStops m) (w s : Slice Std.U8) :
    Outcome id (m.validate_witness w s)
      ((RealSpec.OracleFrontier.validateWitnessTotal (vals w.val) (vals s.val)).map toR) := by
  by_cases hs : 302 ≤ s.val.length
  · rw [RealSpec.OracleFrontier.validateWitnessTotal_of_le (by rw [vals_length]; exact hs)]
    exact ⟨_, h.validate_witness w s hs, rfl⟩
  · exact t.validate_witness w s (by omega)

end Interface.OracleFrontierTotal
