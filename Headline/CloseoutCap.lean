/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CloseoutCap

/-!
# Headline theorems on `liquidation_reward_cap_atoms` and `closeout_capacity_sufficient_vnext`

Headline theorems on the extracted `liquidation_reward_cap_atoms` and
`closeout_capacity_sufficient_vnext`, from `Interface.CloseoutCap` and the specification of
`Spec/CloseoutCap.lean`.

Rust source: `accounting/liquidation.rs` and `convert.rs` under `programs/engine/src` at commit
d8a4d29f, as `Interface.CloseoutCap` gives it.

The theorems take the `Refines` statements of `Interface.CloseoutCap` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.deprecated false

namespace Headline.CloseoutCap
open Interface.CloseoutCap RealSpec.CloseoutCap

variable {m : Model}

/-- When the conversion of 50,000,000 quote units at the upper price returns the value `w`, the
    reward cap returns, and it is `w` when `w` fits in 64 bits, `u64::MAX` otherwise. -/
theorem reward_cap_value (h : Refines m) {p : Std.U128} {d : Std.U8}
    {w : Array Std.U64 4#usize} (hp : m.payout fifty p d = ok (.Ok w)) :
    ∃ v, m.liquidation_reward_cap_atoms p d = ok (.Ok v) ∧
      v.val = min (Interface.U256.value w) U64_MAX := by
  obtain ⟨v, hv, hvv⟩ := (h.reward_cap p d _ hp).spec_ok (w := narrow (Interface.U256.value w)) rfl
  exact ⟨v, hv, hvv.trans (narrow_eq_min _)⟩

/-- When that conversion refuses, the reward cap refuses with the code its error becomes. -/
theorem reward_cap_error (h : Refines m) {p : Std.U128} {d : Std.U8} {e : m.M}
    (hp : m.payout fifty p d = ok (.Err e)) :
    ∃ e', m.liquidation_reward_cap_atoms p d = ok (.Err e') ∧
      m.code e' = Interface.Error.mathCode (m.math e) :=
  (h.reward_cap p d _ hp).spec_err rfl

/-- When the conversion of the backing returns: the capacity check answers that the capacity
    covers the required quote only with a certificate in the solvency account that is ready,
    accepted at the margin's revision and at the solvency revision just before the present one,
    with a live valuation, whose maximum covers the quote, and when the converted backing less the
    bad debt covers it too. -/
theorem sufficient_true (h : Refines m) {g : m.G} {s : m.S} {o : m.O} {d : Std.U8}
    {req : Std.U64} {carried : Bool} {slot : Std.U64} {r} (hq : m.quote g o d = ok r)
    (hx : m.closeout_capacity_sufficient_vnext g s o d req carried slot = ok (.Ok true)) :
    ∃ k, m.cert s = some k ∧ m.ready k = true ∧ m.srcMargin k = m.marginRev g ∧
      m.srcSolvency k + 1 = m.solvencyRev s ∧ live carried slot.val (m.validUntil s) = true ∧
      req.val ≤ m.maxAbsorb k ∧ req.val ≤ current (wideOk r) (m.badDebt g) := by
  have hs := (h.sufficient g s o d req carried slot r hq).ok_spec hx
  obtain ⟨c, hc, h1, h2, h3, h4, h5, h6⟩ := RealSpec.CloseoutCap.sufficient_true hs
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hc
  exact ⟨k, hk, h1, h2, h3, h4, h5, h6⟩

/-- When the conversion of the backing returns: the only refusal of the capacity check is
    `CloseoutCapacityUnavailable`, and only when the solvency account holds no usable
    certificate. -/
theorem sufficient_refused (h : Refines m) {g : m.G} {s : m.S} {o : m.O} {d : Std.U8}
    {req : Std.U64} {carried : Bool} {slot : Std.U64} {r} (hq : m.quote g o d = ok r) {e : m.E}
    (hx : m.closeout_capacity_sufficient_vnext g s o d req carried slot = ok (.Err e)) :
    m.code e = UNAVAILABLE ∧ ∀ k, m.cert s = some k →
      usable (m.rdK k) (m.marginRev g) (m.solvencyRev s)
        (live carried slot.val (m.validUntil s)) = false := by
  have hs := (h.sufficient g s o d req carried slot r hq).err_spec hx
  obtain ⟨h1, h2⟩ := RealSpec.CloseoutCap.sufficient_error hs
  exact ⟨h1, fun k hk => h2 _ (by rw [hk]; rfl)⟩

end Headline.CloseoutCap
