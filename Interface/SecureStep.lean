/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.SecureCandidateM

/-!
# Interface of the secure reference step and the open breaker of `secure.rs`

The secure reference step and the open breaker of `secure.rs` at the program candidate 006d4f53
(`006d4f53` of the Colada program repository): `secure_reference_step_at` (secure.rs:41),
`secure_reference_step` (:31), `secure_breaker_allows_open_sides` (:118) and
`secure_breaker_allows_open` (:114). Their signatures as Aeneas gives them, and what they return,
read through the four fields of `SecureReferenceVNext` and stated against
`Spec/SecureCandidateM.lean`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SecureStep
open RealSpec.SecureCandidateM (Reference StepMode candidateStepAt candidateStep
  breakerAllowsOpenSides breakerAllowsOpen P_MAX_Q32)

/-- The extracted functions, with the reference and mode types of the extraction, the four fields
    of a reference (`lifted`, `ref_q32`, `slot`, `unix`) and the reading of a mode. -/
structure Model where
  Ref : Type
  Mode : Type
  lifted : Ref → Bool
  ref_q32 : Ref → Std.U128
  slot : Ref → Std.U64
  unix : Ref → Std.I64
  mode : Mode → StepMode
  step_at : Std.U128 → Ref → Std.U64 → Std.U64 → Std.I64 → Mode → Result Ref
  step : Ref → Std.U64 → Std.U64 → Std.I64 → Mode → Result Ref
  breaker_sides : Std.U64 → Std.U128 → Bool → Bool → Result Bool
  breaker : Std.U64 → Std.U128 → Bool → Result Bool

/-- A reference read through its four fields. -/
def Model.ref (m : Model) (r : m.Ref) : Reference :=
  ⟨m.lifted r, (m.ref_q32 r).val, (m.slot r).val, (m.unix r).val⟩

/-- From a reference whose price is at most `P_MAX_Q32` (and, for `step_at`, at a rate below
    `2^55`), each step never fails or panics and returns the reference of the specification; for a
    reference price below `2^114`, each breaker returns the answer of the specification. -/
structure Refines (m : Model) : Prop where
  step_at : ∀ (rate : Std.U128) (r : m.Ref) (p slot : Std.U64) (unix : Std.I64) (mode : m.Mode),
    rate.val < 2 ^ 55 → (m.ref_q32 r).val ≤ P_MAX_Q32 →
    ∃ r', m.step_at rate r p slot unix mode = ok r' ∧
      m.ref r' = candidateStepAt rate.val (m.ref r) p.val slot.val unix.val (m.mode mode)
  step : ∀ (r : m.Ref) (p slot : Std.U64) (unix : Std.I64) (mode : m.Mode),
    (m.ref_q32 r).val ≤ P_MAX_Q32 →
    ∃ r', m.step r p slot unix mode = ok r' ∧
      m.ref r' = candidateStep (m.ref r) p.val slot.val unix.val (m.mode mode)
  breaker_sides : ∀ (p : Std.U64) (ref : Std.U128) (buy both : Bool), ref.val < 2 ^ 114 →
    m.breaker_sides p ref buy both = ok (breakerAllowsOpenSides p.val ref.val buy both)
  breaker : ∀ (p : Std.U64) (ref : Std.U128) (buy : Bool), ref.val < 2 ^ 114 →
    m.breaker p ref buy = ok (breakerAllowsOpen p.val ref.val buy)

end Interface.SecureStep
