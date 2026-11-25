/-
  `percolator/tests/kani.rs` harness 55 (`proof_trading_credits_fee_to_user`, kani.rs:2650), end to
  end through `execute_trade` (`colada.rs:2978`): the frames of `FinalFBc.lean` around the
  commit-stage theorem `tradeCommit_fee` (`Kani/Part2Q2.lean`).
-/
import ColadaEngine.Percolator.Kani.FinalFBc
import ColadaEngine.Percolator.Kani.Part2Q2

namespace ColadaEngine.Percolator.KaniFB

open ColadaEngine.Percolator ColadaEngine.Percolator.Local ColadaEngine.Percolator.Kani

/-! ## Harness 55 end to end -/

section fill
variable {M : Nat} {e e' : RiskEngine}

/-- Helper: adding a fee below `2^127` to a non-negative `i128` balance keeps it a non-negative
    `i128`. -/
theorem sat_add_fee_nonneg {c : Int} {fee : Nat} (hR : InR c) (h0 : 0 ≤ c) (hf : fee < 2 ^ 127) :
    InR (i128_sat_add c (u128_as_i128 fee)) ∧ 0 ≤ i128_sat_add c (u128_as_i128 fee) := by
  refine ⟨satI_inR _, ?_⟩
  rw [u128_as_i128_small hf]
  unfold InR I128_MIN I128_MAX at hR
  unfold i128_sat_add satI
  simp only [show (128 - 1 : Nat) = 127 from rfl]
  split
  · omega
  · split <;> omega

/-- The fill stage of `execute_trade` (`colada.rs:3076–3449`) credits the user with exactly the
    trading fee: the user's `fee_credits` end as the prior balance plus the fee computed by
    `tradeFee` on the fill (saturating `i128` add). Preconditions: the market charges no
    maintenance fee (`maintenance_fee_per_slot = 0`, Kani's `test_params`; otherwise the fill first
    charges the maintenance fee accrued since `last_fee_slot`); the user's prior balance is a
    non-negative `i128` (a fresh account has 0; a negative balance is fee debt, which the fill's
    warmup settlement may repay from capital); LP slot ≠ user slot (`tradeChecks` requires one LP
    and one user account); the user slot is inside the slab (`is_used` checked by `tradeChecks`). -/
theorem tradeFill_fee_credits_exact {l u now o p : Nat} {x : Int}
    (hr : e.params.maintenance_fee_per_slot = 0) (hne : l ≠ u) (hu : u < e.accounts.size)
    (hR : InR (acc e u).fee_credits) (h0 : 0 ≤ (acc e u).fee_credits)
    (h : tradeFill M e l u now o p x = .ok e') :
    ∃ fee, tradeFee e.params.trading_fee_bps p x = .ok fee ∧
      (acc e' u).fee_credits = i128_sat_add (acc e u).fee_credits (u128_as_i128 fee) := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨es, una, lna⟩, h2, fee, hf, g, _, _, _, ec, h3, h4⟩ := h
  have k1 := tradeSettle_keep hr h2
  have hsz := (tradeSettle_samePos h2).size
  rw [k1.2] at hf
  refine ⟨fee, hf, ?_⟩
  have hc := (tradeCommit_fee h3 hne (by rw [hsz]; exact hu)).1
  rw [k1.1 u hR h0] at hc
  have hn := sat_add_fee_nonneg hR h0 (tradeFee_lt hf)
  rw [← hc] at hn
  rw [(tradeAfter_keep h4).1 u hn.1 hn.2, hc]

/-- **Harness 55** `proof_trading_credits_fee_to_user` (kani.rs:2650), end to end, for every engine,
    every matcher, price, size and slot: a successful `execute_trade` whose matcher fills a
    non-zero size credits the user's `fee_credits` with exactly the trading fee on that fill
    (`tradeFee`, which is `ceil(notional × trading_fee_bps / 10_000)`; the harness's 1 000 is
    `tradeFee 10 10^6 10^6`). Preconditions: those of `tradeFill_fee_credits_exact`, and the
    matcher's fill size is not zero (with size 0 the Rust returns `Ok` without trading,
    `colada.rs:3034`; `NoOpMatcher` fills the requested size, 10^6 in the harness). -/
theorem execute_trade_fee_credits_exact {matcher : MatchingEngine} {l u now o : Nat} {size : Int}
    {X : TradeExecution}
    (hr : e.params.maintenance_fee_per_slot = 0) (hne : l ≠ u) (hu : u < e.accounts.size)
    (hR : InR (acc e u).fee_credits) (h0 : 0 ≤ (acc e u).fee_credits)
    (hm : matcher (acc e l).matcher_program (acc e l).matcher_context (acc e l).account_id o size =
      .ok X)
    (hx : X.size ≠ 0)
    (h : execute_trade M matcher e l u now o size = .ok e') :
    ∃ fee, tradeFee e.params.trading_fee_bps X.price X.size = .ok fee ∧
      (acc e' u).fee_credits = i128_sat_add (acc e u).fee_credits (u128_as_i128 fee) := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, _, x, hx1, b, hb, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  have hxX : x = X := by
    have : matcher (acc e l).matcher_program (acc e l).matcher_context (acc e l).account_id o size =
        .ok x := hx1
    rw [hm] at this; cases this; rfl
  subst hxX
  have hb1 : b = true := by
    unfold validateExecution at hb
    repeat' (split at hb)
    all_goals first
      | (exact absurd ‹_ = 0› hx)
      | (cases hb; rfl)
      | (cases hb; done)
      | (simp only [bind, Except.bind] at hb; repeat' (split at hb)) 
    all_goals first
      | (exact absurd ‹_ = 0› hx)
      | (cases hb; rfl)
      | (cases hb; done)
  subst hb1
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  exact tradeFill_fee_credits_exact (e := { e with current_slot := now }) hr hne hu hR h0 h

end fill


end ColadaEngine.Percolator.KaniFB
