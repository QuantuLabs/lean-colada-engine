/-
  `execute_trade` keeps `CrankBounds` (`max_accounts` and the crank, GC and liquidation cursors):
  no step of a trade writes them.
-/
import ColadaEngine.Percolator.Proofs.TradeInvNoSat

namespace ColadaEngine.Percolator.TradeInv
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani

section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem cb_fundingPayStep {d : Int} (hb : CrankBounds M e)
    (h : Local.fundingPayStep e i d = .ok e') : CrankBounds M e' := by
  rcases fundingPayStep_shape h with rfl | ⟨np, _, rfl⟩
  · exact hb
  · exact hb

theorem cb_touch_account (hb : CrankBounds M e) (h : Local.touch_account M e i = .ok e') :
    CrankBounds M e' := by
  unfold Local.touch_account at h
  split at h
  · cases h
  unfold Local.settle_account_funding at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, e1, h1, rfl⟩ := h
  have h2 := cb_fundingPayStep hb h1
  exact h2

theorem cb_settle_mark {o : Nat} (hb : CrankBounds M e)
    (h : Local.settle_mark_to_oracle M e i o = .ok e') : CrankBounds M e' := by
  unfold Local.settle_mark_to_oracle at h
  split at h
  · cases h
  split at h
  · cases h; exact hb
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact hb

theorem cb_update_warmup_slope (hb : CrankBounds M e)
    (h : Local.update_warmup_slope M e i = .ok e') : CrankBounds M e' := by
  unfold Local.update_warmup_slope at h
  split at h
  · cases h
  · cases h; exact hb

theorem cb_restartWarmupIf {b : Bool} (hb : CrankBounds M e)
    (h : Local.restartWarmupIf M e i b = .ok e') : CrankBounds M e' := by
  unfold Local.restartWarmupIf at h
  split at h
  · exact cb_update_warmup_slope hb h
  · cases h; exact hb

theorem cb_maintenanceFeeCharge {now dt : Nat} (hb : CrankBounds M e) :
    CrankBounds M (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge; dsimp only
  split
  · exact hb
  · exact hb

theorem cb_settle_maintenance_fee {now o paid : Nat} (hb : CrankBounds M e)
    (h : Local.settle_maintenance_fee M e i now o = .ok (e', paid)) : CrankBounds M e' := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hb
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have : e' = (Local.maintenanceFeeCharge e i now
        (u64_sat_sub now (Local.acc e i).last_fee_slot)).1 := by rw [h]
    rw [this]; exact cb_maintenanceFeeCharge hb

theorem cb_settle_loss_only (hb : CrankBounds M e) (h : settle_loss_only M e i = .ok e') :
    CrankBounds M e' := by
  rw [(settle_loss_only_core h).2]; exact settleLossCore_bounds hb

theorem cb_settle_warmup (hb : CrankBounds M e) (h : settle_warmup_to_capital M e i = .ok e') :
    CrankBounds M e' := by
  rw [(settle_warmup_core h).2]; exact warmupConvertCore_bounds (settleLossCore_bounds hb)

end

section
variable {M : Nat} {e e' : RiskEngine} {l u : Nat}

theorem cb_tradeSettle {now o una lna : Nat} (hb : CrankBounds M e)
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) : CrankBounds M e' := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  exact cb_settle_maintenance_fee (cb_settle_maintenance_fee (cb_restartWarmupIf
    (cb_restartWarmupIf (cb_settle_mark (cb_settle_mark (cb_touch_account (cb_touch_account hb
    h1) h2) h3) h4) h5) h6) h7) h8

theorem cb_tradeCommit {o fee : Nat} {ou ol : Int} {g : TradeLegs} (hb : CrankBounds M e)
    (h : tradeCommit e l u o fee ou ol g = .ok e') : CrankBounds M e' := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  exact hb

theorem cb_tradeAfter {una lna : Nat} {g : TradeLegs} (hb : CrankBounds M e)
    (h : tradeAfter M e l u g una lna = .ok e') : CrankBounds M e' := by
  unfold tradeAfter at h; simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  exact cb_update_warmup_slope (cb_update_warmup_slope (cb_settle_warmup (cb_settle_warmup
    (cb_settle_loss_only (cb_settle_loss_only (cb_restartWarmupIf (cb_restartWarmupIf hb
    h1) h2) h3) h4) h5) h6) h7) h

theorem cb_tradeFill {now o px : Nat} {x : Int} (hb : CrankBounds M e)
    (h : tradeFill M e l u now o px x = .ok e') : CrankBounds M e' := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨es, una, lna⟩, hs, fee, _, g, hg, _, _, ec, hc, ha⟩ := h
  exact cb_tradeAfter (cb_tradeCommit (cb_tradeSettle hb hs) hc) ha

/-- **A trade never moves the crank bounds** (`colada.rs:2978`): `max_accounts` and the crank,
    GC and liquidation cursors are not written by `execute_trade`, so `CrankBounds` holds after
    a successful trade whenever it held before. No other hypothesis. -/
theorem execute_trade_crankBounds {matcher : MatchingEngine} {now o : Nat} {size : Int}
    (hb : CrankBounds M e) (h : execute_trade M matcher e l u now o size = .ok e') :
    CrankBounds M e' := by
  have hb1 : CrankBounds M { e with current_slot := now } := hb
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, _, x, _, b, _, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  cases b with
  | false =>
    simp only [Bool.not_false, ite_true] at h
    cases h
    exact hb
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    exact cb_tradeFill hb1 h

end

end ColadaEngine.Percolator.TradeInv
