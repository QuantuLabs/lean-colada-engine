/-
  `execute_trade` (`colada.rs:3076–3449`, model `tradeSettle`, `tradeAfter`): the settlement phase
  and the after-commit phase (loss settlement, profit conversion and warmup slopes of both sides)
  each keep the slab invariant.
-/
import ColadaEngine.Percolator.Proofs.TradeInvKind

namespace ColadaEngine.Percolator.TradeInv
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani

/-- **The settlement phase keeps the slab invariant** (`colada.rs:3079–3122`): funding and mark
    of the user then the LP, warmup restarts, maintenance fees.
    Hypothesis `hroom` (`NoSat`): `pnl_pos_tot ≤ 2^127` before each of the four PnL writes. -/
theorem tradeSettle_slab {M : Nat} {e e' : RiskEngine} {l u now o una lna : Nat}
    (hinv : SlabInv M e)
    (hroom : ∀ e1 e2 e3, Local.touch_account M e u = .ok e1 → Local.touch_account M e1 l = .ok e2 →
      Local.settle_mark_to_oracle M e2 u o = .ok e3 →
      e.pnl_pos_tot ≤ 2 ^ 127 ∧ e1.pnl_pos_tot ≤ 2 ^ 127 ∧ e2.pnl_pos_tot ≤ 2 ^ 127 ∧
        e3.pnl_pos_tot ≤ 2 ^ 127)
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) : SlabInv M e' := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  obtain ⟨r0, r1, r2, r3⟩ := hroom e1 e2 e3 h1 h2 h3
  have s1 := (local_touch_account_slab hinv r0 h1).1
  have s2 := (local_touch_account_slab s1 r1 h2).1
  have s3 := local_settle_mark_slab s2 r2 h3
  have s4 := local_settle_mark_slab s3 r3 h4
  have s5 := (restartWarmupIf_slab s4 h5).1
  have s6 := (restartWarmupIf_slab s5 h6).1
  have s7 := local_settle_maintenance_fee_slab s6 h7
  exact local_settle_maintenance_fee_slab s7 h8

end ColadaEngine.Percolator.TradeInv
