/-
  The state after an opening trade through `NoOpMatcher` (`colada.rs:2978`, `colada.rs:633`) from
  two flat traders with no PnL: both PnL and the positive-PnL total stay 0, both entry prices are
  the oracle price, no reserve moves.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon10
import ColadaEngine.Percolator.Kani.Part2Q7

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

theorem update_warmup_slope_samePnl {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : Local.update_warmup_slope M e i = .ok e') : SamePnl e e' :=
  restartWarmupIf_samePnl (b := true) h

theorem settle_loss_only_id {M : Nat} {e e' : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hp : 0 ≤ (Local.acc e i).pnl) (h : settle_loss_only M e i = .ok e') : e' = e := by
  rw [(TradeInv.settle_loss_only_core h).2]
  exact (Q3.settleLossCore_nonneg_keeps hi).2.2.2 hp

theorem settle_warmup_zero_id {M : Nat} {e e' : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hp : (Local.acc e i).pnl = 0) (h : settle_warmup_to_capital M e i = .ok e') : e' = e := by
  rw [(TradeInv.settle_warmup_core h).2, (Q3.settleLossCore_nonneg_keeps hi).2.2.2 (by omega)]
  unfold warmupConvertCore
  dsimp only
  rw [if_neg (by omega)]

/-- With both traders' PnL at 0, the after-commit phase (`colada.rs:3428–3449`) writes no PnL:
    no loss to settle, no profit to convert. -/
theorem tradeAfter_zero {M : Nat} {e e' : RiskEngine} {l u una lna : Nat} {g : TradeLegs}
    (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (hpu : (Local.acc e u).pnl = 0) (hpl : (Local.acc e l).pnl = 0)
    (h : tradeAfter M e l u g una lna = .ok e') : SamePnl e e' := by
  unfold tradeAfter at h; simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  have s2 := (restartWarmupIf_samePnl h1).trans (restartWarmupIf_samePnl h2)
  have z2 : e2.accounts.size = e.accounts.size :=
    ((restartWarmupIf_sameRes h1).trans (restartWarmupIf_sameRes h2)).size
  have hu2 : (Local.acc e2 u).pnl = 0 := by rw [s2.pnl u, hpu]
  have hl2 : (Local.acc e2 l).pnl = 0 := by rw [s2.pnl l, hpl]
  have r3 := settle_loss_only_id (by rw [z2]; exact hu) (by omega) h3
  subst r3
  have r4 := settle_loss_only_id (by rw [z2]; exact hl) (by omega) h4
  subst r4
  have r5 := settle_warmup_zero_id (by rw [z2]; exact hu) hu2 h5
  subst r5
  have r6 := settle_warmup_zero_id (by rw [z2]; exact hl) hl2 h6
  subst r6
  exact s2.trans ((update_warmup_slope_samePnl h7).trans (update_warmup_slope_samePnl h))

/-- **The state after an opening trade at the oracle price.** From two flat traders with no PnL
    and a zero positive-PnL total, a successful `execute_trade` through `NoOpMatcher` leaves both
    PnL and the positive-PnL total at 0, both entry prices at the oracle price, every reserve and
    the occupancy bitmap as they were. Hypothesis `hM`: the slab has `M` slots (`RiskEngine.WF`). -/
theorem noop_open_state {M : Nat} {e e' : RiskEngine} {l u now o : Nat} {size : Int}
    (hM : e.accounts.size = M)
    (hu0 : (Local.acc e u).position_size = 0) (hl0 : (Local.acc e l).position_size = 0)
    (hpu : (Local.acc e u).pnl = 0) (hpl : (Local.acc e l).pnl = 0) (hp : e.pnl_pos_tot = 0)
    (h : execute_trade M NoOpMatcher e l u now o size = .ok e') :
    (Local.acc e' u).pnl = 0 ∧ (Local.acc e' l).pnl = 0 ∧ e'.pnl_pos_tot = 0 ∧
    (Local.acc e' u).entry_price = o ∧ (Local.acc e' l).entry_price = o ∧ SameRes e e' := by
  have hu0' : (Local.acc { e with current_slot := now } u).position_size = 0 := hu0
  have hl0' : (Local.acc { e with current_slot := now } l).position_size = 0 := hl0
  have hpu' : (Local.acc { e with current_slot := now } u).pnl = 0 := hpu
  have hpl' : (Local.acc { e with current_slot := now } l).pnl = 0 := hpl
  have hp' : ({ e with current_slot := now } : RiskEngine).pnl_pos_tot = 0 := hp
  have hM' : ({ e with current_slot := now } : RiskEngine).accounts.size = M := hM
  clear hu0 hl0 hpu hpl hp hM
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, hx, b, hb, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  unfold NoOpMatcher at hx
  cases hx
  obtain ⟨hlM, huM, hul, -⟩ := tradeChecks_ok hc
  have hs := Kani.Q7.tradeChecks_size_ne hc
  have hv := validateExecution_ok hb
  cases b with
  | false => exact absurd (hv.1 rfl) hs
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    have hfr := tradeFill_sameRes h
    unfold tradeFill at h
    simp only [ex_bind_ok] at h
    obtain ⟨⟨es, una, lna⟩, h2, fee, _, g, hg, _, _, ec, hc3, ha⟩ := h
    have s2 := tradeSettle_flat hu0' hl0' h2
    have r2 := tradeSettle_sameRes h2
    have hu' : u < es.accounts.size := by rw [r2.size, hM']; omega
    have hl' : l < es.accounts.size := by rw [r2.size, hM']; omega
    obtain ⟨cu, cl⟩ := TradeInv.tradeCommit_pnl hul hu' hl' hc3
    obtain ⟨gu, gl, _⟩ := Kani.tradeLegs_pnl hg
    rw [Kani.trade_pnl_at_oracle, s2.pnl u] at gu
    rw [Kani.trade_pnl_at_oracle, s2.pnl l] at gl
    have rc := tradeCommit_sameRes hc3
    have pcu : (Local.acc ec u).pnl = 0 := by rw [cu, gu, hpu']; rfl
    have pcl : (Local.acc ec l).pnl = 0 := by rw [cl, gl, hpl']; rfl
    have sa := tradeAfter_zero (by rw [rc.size]; exact hu') (by rw [rc.size]; exact hl') pcu pcl ha
    have ea := tradeAfter_sameEnt ha
    have hppt : ec.pnl_pos_tot = 0 := by
      rw [TradeInv.tradeCommit_ppt hc3, s2.ppt, hp', s2.pnl u, s2.pnl l, hpu', hpl', gu, gl, hpu', hpl']
      decide
    have ecu : (Local.acc ec u).entry_price = o ∧ (Local.acc ec l).entry_price = o := by
      unfold tradeCommit at hc3
      simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at hc3
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hc3
      refine ⟨?_, ?_⟩
      · show (Local.acc (Local.setAcc (Local.setAcc es u _) l _) u).entry_price = _
        rw [acc_setAcc_ne (Ne.symm hul), acc_setAcc_self hu']
      · show (Local.acc (Local.setAcc (Local.setAcc es u _) l _) l).entry_price = _
        rw [acc_setAcc_self (by simpa using hl')]
    refine ⟨by rw [sa.pnl u, pcu], by rw [sa.pnl l, pcl], by rw [sa.ppt, hppt],
      by rw [ea.res u, ecu.1], by rw [ea.res l, ecu.2], ⟨hfr.used, hfr.size, hfr.res⟩⟩

end ColadaEngine.Percolator.TradeCanon
