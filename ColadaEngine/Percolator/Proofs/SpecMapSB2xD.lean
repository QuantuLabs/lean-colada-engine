/-
  Trade.8 of `percolator/spec.md` (step 6 of `execute_trade`: warmup slopes for accounts whose
  positive PnL increased) on the executable `tradeAfter` (`Percolator/Trading.lean`,
  `colada.rs:3418–3449`). The clause map is `docs/SPEC_MAP_SB.md`.
-/
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.SB2x
open ColadaEngine.Percolator
set_option autoImplicit false

/-- **Trade.8.** Every successful post-fill phase of a trade (`colada.rs:3418–3449`) is exactly,
    in this order: for the user, then the LP, a warmup restart with a fresh slope when the trade
    raised that side's unreserved positive PnL above its value after settlement; then both
    sides' losses; then both sides' profit conversions; then both slopes recomputed. So profit
    a trade has just created always has its clock restarted before any conversion can vest it.
    For every state, legs and pre-trade values; no hypothesis. -/
theorem tradeAfter_steps {M : Nat} {e e' : RiskEngine} {l u : Nat} {g : TradeLegs} {ua la : Nat}
    (h : tradeAfter M e l u g ua la = .ok e') :
    ∃ e1 e2 e3 e4 e5 e6 e7,
      Local.restartWarmupIf M e u (decide ((if g.new_user_pnl > 0 then
          u128_sat_sub g.new_user_pnl.toNat (Local.acc e u).reserved_pnl else 0) > ua)) = .ok e1 ∧
      Local.restartWarmupIf M e1 l (decide ((if g.new_lp_pnl > 0 then
          u128_sat_sub g.new_lp_pnl.toNat (Local.acc e l).reserved_pnl else 0) > la)) = .ok e2 ∧
      settle_loss_only M e2 u = .ok e3 ∧ settle_loss_only M e3 l = .ok e4 ∧
      settle_warmup_to_capital M e4 u = .ok e5 ∧ settle_warmup_to_capital M e5 l = .ok e6 ∧
      Local.update_warmup_slope M e6 u = .ok e7 ∧ Local.update_warmup_slope M e7 l = .ok e' := by
  unfold tradeAfter at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h8⟩ := h
  exact ⟨e1, e2, e3, e4, e5, e6, e7, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Trade.1.** Every successful trade (`execute_trade`, `colada.rs:2978`; gates at 3001 and
    3022–3031) was made with a fresh crank (no more than `max_crank_staleness_slots` since the
    last crank), and, when the requested size grows either side's absolute position, with a
    full sweep started no more than `max_crank_staleness_slots` ago. So no position can be grown
    against accounts the crank has not recently settled. For every state; no hypothesis. -/
theorem execute_trade_fresh {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (h : execute_trade M matcher e l u now o size = .ok e') :
    u64_sat_sub now e.last_crank_slot ≤ e.max_crank_staleness_slots ∧
    (saturating_abs_i128 (i128_sat_add (Local.acc e u).position_size size) >
        saturating_abs_i128 (Local.acc e u).position_size ∨
      saturating_abs_i128 (i128_sat_sub (Local.acc e l).position_size size) >
        saturating_abs_i128 (Local.acc e l).position_size →
      u64_sat_sub now e.last_full_sweep_start_slot ≤ e.max_crank_staleness_slots) := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, _⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  unfold tradeChecks at hc
  obtain ⟨_, hf, hc⟩ := ex_bind_ok.mp hc
  unfold Local.require_fresh_crank at hf
  split at hf
  · cases hf
  rename_i hfresh
  refine ⟨by simpa using hfresh, fun hinc => ?_⟩
  repeat (split at hc; · cases hc)
  dsimp only at hc
  split at hc
  · unfold Local.require_recent_full_sweep at hc
    split at hc
    · cases hc
    · rename_i hs; simpa using hs
  · rename_i hn
    exfalso; apply hn
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact hinc

end ColadaEngine.Percolator.SB2x
