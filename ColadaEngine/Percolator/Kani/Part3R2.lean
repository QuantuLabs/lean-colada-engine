/-
  Kani harnesses 99, 100, 102, 117–121 of `percolator/tests/kani.rs`, restated on the trading
  model (`Percolator/Trading.lean`, wt/i) for every engine and every value.
-/
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator ColadaEngine.Percolator.Local

/-- The trade PnL of a fill (`colada.rs:3150–3160`): the user is credited exactly
    `t = trunc((oracle − exec_price) · exec_size / 10^6)` and the LP is debited exactly the same
    `t`; the user's capital loses exactly the fee and nothing else. -/
theorem tradeLegs_pnl {user lp : Account} {o p fee : Nat} {x : Int} {g : TradeLegs}
    (h : tradeLegs user lp o p fee x = .ok g) :
    g.new_user_pnl = user.pnl + (((o : Int) - p) * x).tdiv 1000000 ∧
    g.new_lp_pnl = lp.pnl - (((o : Int) - p) * x).tdiv 1000000 ∧
    g.new_user_capital + fee = user.capital := by
  refine ⟨?_, ?_, tradeLegs_capital h⟩ <;>
  · unfold tradeLegs at h
    simp only [ex_bind_ok, okOr_ok] at h
    obtain ⟨_, _, _, _, h⟩ := h
    split at h
    · simp [ex_throw_bind_ok] at h
    simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
    obtain ⟨d, hd, t, ht, q, hq, pu, hpu, pl, hpl, c, _, rfl⟩ := h
    have h1 := i128_checked_sub_some hd
    have h2 : t = d * x := by
      unfold i128_checked_mul chkI at ht; split at ht
      · cases ht; rfl
      · cases ht
    have h3 : q = t.tdiv 1000000 := by
      unfold i128_checked_div chkI at hq
      split at hq
      · cases hq
      split at hq
      · cases hq; rfl
      · cases hq
    have := i128_checked_add_some hpu
    have := i128_checked_sub_some hpl
    subst h1 h2 h3
    simp only
    omega

/-- At the oracle price the fill books no trade PnL. -/
theorem trade_pnl_at_oracle (o : Nat) (x : Int) : (((o : Int) - o) * x).tdiv 1000000 = 0 := by
  simp

/-- The commit writes the computed PnL legs to the user and the LP and leaves every other
    account's PnL untouched. -/
theorem tradeCommit_pnl {e e' : RiskEngine} {l u o fee : Nat} {ou ol : Int} {g : TradeLegs}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (h : tradeCommit e l u o fee ou ol g = .ok e') :
    (acc e' u).pnl = g.new_user_pnl ∧ (acc e' l).pnl = g.new_lp_pnl ∧
    ∀ j, j ≠ u → j ≠ l → acc e' j = acc e j := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨oi, _, net, _, sa, _, rfl⟩ := h
  refine ⟨?_, ?_, fun j hju hjl => ?_⟩
  · show (acc (setAcc (setAcc e u _) l _) u).pnl = _
    rw [acc_setAcc_ne (Ne.symm hul), acc_setAcc_self hu]
  · show (acc (setAcc (setAcc e u _) l _) l).pnl = _
    rw [acc_setAcc_self (by simpa using hl)]
  · show acc (setAcc (setAcc e u _) l _) j = _
    rw [acc_setAcc_ne (Ne.symm hjl), acc_setAcc_ne (Ne.symm hju)]

/-- **Harness 99 (`proof_trade_pnl_zero_sum`), for every engine and every value.** In a filled
    trade, the commit step (`colada.rs:3350–3416`, between the pre-trade settlement `es` and the
    post-trade settlement) is zero-sum between the two parties up to the fee: the user's
    PnL + capital moves by `t − fee`, the LP's by `−t` with its capital untouched, the fee lands
    in insurance, the vault does not move, and no third account changes. With `t` the truncated
    trade PnL `(oracle − exec_price)·exec_size / 10^6`.
    Hypotheses `hu`, `hl`, `hul`: established by `tradeChecks` (`colada.rs:2995–3010`: both slots
    used, hence `< M = accounts.size` under `RiskEngine.WF`, and `user ≠ lp`). -/
theorem tradeFill_zero_sum {M : Nat} {e e' : RiskEngine} {l u now o p : Nat} {x : Int}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (h : tradeFill M e l u now o p x = .ok e') :
    ∃ es una lna fee ec g, tradeSettle M e l u now o = .ok (es, una, lna) ∧
      tradeFee es.params.trading_fee_bps p x = .ok fee ∧
      tradeAfter M ec l u g una lna = .ok e' ∧
      (acc ec u).pnl + (acc ec u).capital + fee =
        (acc es u).pnl + (acc es u).capital + (((o : Int) - p) * x).tdiv 1000000 ∧
      (acc ec l).pnl = (acc es l).pnl - (((o : Int) - p) * x).tdiv 1000000 ∧
      (acc ec l).capital = (acc es l).capital ∧
      ec.insurance_fund.balance = add_u128 es.insurance_fund.balance fee ∧
      ec.vault = es.vault ∧
      ∀ j, j ≠ u → j ≠ l → acc ec j = acc es j := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨es, una, lna⟩, h2, fee, hf, g, hg, _, _, ec, h3, h4⟩ := h
  have s2 := tradeSettle_samePos h2
  have hu' : u < es.accounts.size := by rw [s2.size]; exact hu
  have hl' : l < es.accounts.size := by rw [s2.size]; exact hl
  obtain ⟨hv, hb, -, hcu, hco⟩ := tradeCommit_money hul hu' h3
  obtain ⟨hpu, hpl, hfr⟩ := tradeCommit_pnl hul hu' hl' h3
  obtain ⟨gu, gl, gc⟩ := tradeLegs_pnl hg
  refine ⟨es, una, lna, fee, ec, g, h2, hf, h4, ?_, ?_, hco l (Ne.symm hul), hb, hv, hfr⟩
  · simp only at gu gc; rw [hpu, hcu, gu]; omega
  · simp only at gl; rw [hpl, gl]

/-- **Harness 99, the Kani case.** When the matcher fills at the oracle price (`NoOpMatcher`),
    the commit leaves the LP's PnL and capital exactly as settled and takes exactly the fee from
    the user's PnL + capital: the LP is never charged, and only the fee leaves the two parties. -/
theorem tradeFill_at_oracle_zero_sum {M : Nat} {e e' : RiskEngine} {l u now o : Nat} {x : Int}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (h : tradeFill M e l u now o o x = .ok e') :
    ∃ es una lna fee ec g, tradeSettle M e l u now o = .ok (es, una, lna) ∧
      tradeFee es.params.trading_fee_bps o x = .ok fee ∧
      tradeAfter M ec l u g una lna = .ok e' ∧
      (acc ec u).pnl + (acc ec u).capital + fee = (acc es u).pnl + (acc es u).capital ∧
      (acc ec l).pnl = (acc es l).pnl ∧ (acc ec l).capital = (acc es l).capital ∧
      ec.insurance_fund.balance = add_u128 es.insurance_fund.balance fee ∧
      ec.vault = es.vault := by
  obtain ⟨es, una, lna, fee, ec, g, h2, hf, h4, h5, h6, h7, h8, h9, -⟩ :=
    tradeFill_zero_sum hul hu hl h
  rw [trade_pnl_at_oracle] at h5 h6
  exact ⟨es, una, lna, fee, ec, g, h2, hf, h4, by omega, by omega, h7, h8, h9⟩

end ColadaEngine.Percolator.Kani
