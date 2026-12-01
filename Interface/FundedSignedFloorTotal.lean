/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Stop
public import Spec.FundedSignedFloorTotal

/-!
# `funded_signed_floor` on every input

`Interface.Pnl.Refines.funded_signed_floor` states `funded_signed_floor` (`pnl.rs:8` under
programs/engine/src, program commit 5b65de6c) for a quotient with `quotient + 1 < 2^127`.
`FundedSignedFloorOutcome` states it on every input against
`RealSpec.FundedSignedFloorTotal.fundedSignedFloorTotal`: the `i128` value, or `integerOverflow`
where the Rust's checked addition or negation stops. `of_total` recovers the statement inside
the premise.

No extracted body: the extracted code and the proof that it has these outcomes are kept outside
this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.FundedSignedFloorTotal
open RealSpec.FundedSignedFloorTotal (fundedSignedFloorTotal fundedSignedFloorTotal_of_lt)
open ColadaEngineM.Funding (fundedSignedFloor)

/-- A function with the signature of `funded_signed_floor` has, on every input, the outcome of
    `fundedSignedFloorTotal`, its `i128` result read as an integer. -/
def FundedSignedFloorOutcome (f : Bool → Std.U128 → Bool → Result Std.I128) : Prop :=
  ∀ (neg : Bool) (q : Std.U128) (rem : Bool),
    Interface.Outcome (fun z : Std.I128 => z.val) (f neg q rem)
      (fundedSignedFloorTotal neg q.val rem)

/-- The statement on every input gives back the statement inside the premise
    `quotient + 1 < 2^127`. -/
theorem of_total {f : Bool → Std.U128 → Bool → Result Std.I128}
    (h : FundedSignedFloorOutcome f) (neg : Bool) (q : Std.U128) (rem : Bool)
    (hq : q.val + 1 < 2 ^ 127) :
    ∃ z, f neg q rem = ok z ∧ z.val = fundedSignedFloor neg q.val rem := by
  have t := h neg q rem
  rw [fundedSignedFloorTotal_of_lt hq] at t
  obtain ⟨a, ha, hv⟩ := t
  exact ⟨a, ha, hv⟩

end Interface.FundedSignedFloorTotal
