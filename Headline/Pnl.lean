/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Pnl
public import Props.PnlClosePropsM

/-!
# Headline theorems on the extracted pnl functions of the program candidate 006d4f53

Headline theorems on the extracted pnl functions of the program candidate 006d4f53, from
`Interface.Pnl` and the properties in `Props/FundingM.lean` and `Props/PnlClosePropsM.lean`.

Rust source: `num/i128.rs`, `funding.rs` and `pnl.rs` under `programs/engine/src` at commit
006d4f53, as `Interface.Pnl` gives it.

The theorems take the `Refines` statements of `Interface.Pnl` as hypotheses; the extracted code and
the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Pnl
open Interface.Pnl ColadaEngineM.Funding RealSpec.PnlCloseM

variable {m : Model}

theorem i128_in (x : Std.I128) : inI128 x.val := by
  have h := x.hBounds
  have c := consts
  simp [IScalarTy.numBits] at h
  show I128_MIN ≤ x.val ∧ x.val ≤ I128_MAX
  rw [c.1, c.2.1]
  omega

theorem i128_bounds (x : Std.I128) : -2 ^ 127 ≤ x.val ∧ x.val ≤ 2 ^ 127 - 1 := by
  have h := i128_in x
  have c := consts
  rw [show inI128 x.val = (I128_MIN ≤ x.val ∧ x.val ≤ I128_MAX) from rfl, c.1, c.2.1] at h
  exact h

theorem u64_le (x : Std.U64) : x.val ≤ 2 ^ 64 - 1 := by
  have h := x.hBounds
  simp [UScalarTy.numBits] at h
  omega

/-- `div_i128_floor` by `2^64` answers the floor quotient `n / 2^64`, for every `i128`
    numerator. -/
theorem div_floor_q64 (h : Refines m) (n d : Std.I128) (hd : d.val = 2 ^ 64) :
    ∃ q, m.div_i128_floor n d = ok (.Ok q) ∧ q.val = n.val / 2 ^ 64 := by
  have hs : (divFloor n.val d.val).mapError fundingCode = .ok (n.val / 2 ^ 64) := by
    rw [hd, divFloor_q64 n.val (i128_in n)]
    rfl
  exact Interface.Refines.spec_ok (h.div_i128_floor n d) hs

/-- On the funded path (`funded_loss` present) an accepted `close_owner_delta` never takes more
    than the position's allocated atoms and never pays more than its entry notional. -/
theorem close_funded_bounds (h : Refines m) {s : m.S} {p : m.P} {exec : Std.U64}
    {cur v : Std.I128} (hf : m.funded_loss_is_some s = true)
    (hx : m.close_owner_delta s p exec cur = ok (.Ok v)) :
    -((m.allocated_atoms p).val : Int) ≤ v.val ∧ v.val ≤ (m.entry_notional_quote_e6 p).val := by
  have hs := Interface.Refines.ok_spec (h.close_owner_delta s p exec cur) hx
  rw [hf] at hs
  exact funded_bounds (mapError_eq_ok.mp hs)

/-- `close_owner_delta` never refuses with `ArithmeticOverflow` (code `2^32 + 3`): its two
    checked `i128` sums never leave `i128`. -/
theorem close_never_overflow (h : Refines m) (s : m.S) (p : m.P) (exec : Std.U64)
    (cur : Std.I128) {e : m.E} (hx : m.close_owner_delta s p exec cur = ok (.Err e)) :
    m.code e ≠ 2 ^ 32 + 3 := by
  intro hc
  have hs := Interface.Refines.err_spec (h.close_owner_delta s p exec cur) hx
  rw [hc] at hs
  cases hcd : closeOwnerDelta (m.funded_loss_is_some s) (m.secure_reference_is_none s)
      (m.position p) exec.val cur.val with
  | ok w => rw [hcd] at hs; cases hs
  | error e' =>
    rw [hcd] at hs
    have he' : closeCode e' = 2 ^ 32 + 3 := Except.error.inj hs
    have hov : e' = .arithmeticOverflow := by
      cases e' with
      | math me => cases me <;> simp [closeCode, mathCode] at he'
      | funding fe => cases fe <;> simp [closeCode, fundingCode] at he'
      | invalidAccountData => simp [closeCode] at he'
      | arithmeticOverflow => rfl
    subst hov
    exact never_overflow _ _ _ _ _ (u64_le (m.entry_price_parent_mantissa p)) (u64_le exec)
      (i128_bounds (m.funding_checkpoint p)) (i128_bounds cur) hcd

end Headline.Pnl
