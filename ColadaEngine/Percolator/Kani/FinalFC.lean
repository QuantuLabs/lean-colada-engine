/-
  Harness 75 (`withdrawal_rejects_if_below_initial_margin_at_oracle`, kani.rs:3801): the exact
  error variant of a withdrawal refused at the initial-margin check.
-/
import ColadaEngine.Percolator.Kani.Part2

namespace ColadaEngine.Percolator

/-- A withdrawal that passes every earlier check of `withdraw` (`colada.rs:2747`) but would leave
    a position below initial margin at the oracle price is refused with exactly
    `Undercollateralized`, never another error and never a payout. Hypotheses are the checks the
    Rust performs first, in order (clock, oracle range, crank freshness, sweep recency, used slot,
    settlement, capital ≥ amount); each one that failed would return its own earlier error. -/
theorem withdraw_below_im_undercollateralized {M : Nat} {e e1 e2 : RiskEngine}
    {idx amount now_slot oracle_price : Nat}
    (h1 : Local.set_current_slot_monotonic e now_slot = .ok e1)
    (hor : ¬ (oracle_price = 0 ∨ oracle_price > MAX_ORACLE_PRICE))
    (hf : Local.require_fresh_crank e1 now_slot = .ok ())
    (hs : Local.require_recent_full_sweep e1 now_slot = .ok ())
    (hu : Local.is_used M e1 idx = true)
    (h2 : Local.touch_account_full M e1 idx now_slot oracle_price = .ok e2)
    (hcap : amount ≤ (Local.acc e2 idx).capital)
    (hp : (Local.acc e2 idx).position_size ≠ 0) (him : ¬ withdrawImOk e2 idx amount oracle_price) :
    withdraw M e idx amount now_slot oracle_price = .error .Undercollateralized := by
  have him' : withdrawEquityAfter e2 (sub_u128 (Local.acc e2 idx).capital amount) (Local.acc e2 idx).pnl
      (Local.acc e2 idx).position_size (Local.acc e2 idx).entry_price
      (Local.acc e2 idx).fee_credits oracle_price <
      mul_u128 (notionalAt (Local.acc e2 idx).position_size oracle_price)
        e2.params.initial_margin_bps / 10000 := Classical.not_not.1 him
  simp only [not_or, Nat.not_lt] at hor
  have hcap' : ¬ (Local.acc e2 idx).capital < amount := by omega
  have hmx : ¬ MAX_ORACLE_PRICE < oracle_price := Nat.not_lt.2 hor.2
  simp [withdraw, h1, hor.1, hmx, hf, hs, hu, h2, withdrawCommit, bind, Except.bind, hcap', hp, him']

end ColadaEngine.Percolator
