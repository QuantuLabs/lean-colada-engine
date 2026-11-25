/-
  The two traders after the after-commit phase of `execute_trade` (`colada.rs:3428–3449`):
  both satisfy the per-account invariant when their reserve is covered by the PnL the fill wrote.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon2

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

/-- One side of the after-commit phase, seen from account `i` (the other side `j` runs the same
    steps on its own slot, which leave `i` untouched). -/
theorem after_side {M : Nat} {e e1 e2 e3 e4 e5 e6 e7 e8 : RiskEngine} {i j : Nat} {bi bj : Bool}
    (hij : i ≠ j) (hi : i < e.accounts.size)
    (hr : (Local.acc e i).reserved_pnl ≤ clamp_pos_i128 (Local.acc e i).pnl)
    (hlo : I128_MIN ≤ (Local.acc e i).pnl) (hhi : (Local.acc e i).pnl ≤ I128_MAX)
    (hp : (Local.acc e i).position_size ≠ I128_MIN)
    (h1 : Local.restartWarmupIf M e i bi = .ok e1 ∨ Local.restartWarmupIf M e j bj = .ok e1)
    (h2 : Local.restartWarmupIf M e1 i bi = .ok e2 ∨ Local.restartWarmupIf M e1 j bj = .ok e2)
    (h3 : (settle_loss_only M e2 i = .ok e3 ∧ settle_loss_only M e3 j = .ok e4) ∨
      (settle_loss_only M e2 j = .ok e3 ∧ settle_loss_only M e3 i = .ok e4))
    (h5 : (settle_warmup_to_capital M e4 i = .ok e5 ∧ settle_warmup_to_capital M e5 j = .ok e6) ∨
      (settle_warmup_to_capital M e4 j = .ok e5 ∧ settle_warmup_to_capital M e5 i = .ok e6))
    (h7 : (Local.update_warmup_slope M e6 i = .ok e7 ∧ Local.update_warmup_slope M e7 j = .ok e8) ∨
      (Local.update_warmup_slope M e6 j = .ok e7 ∧ Local.update_warmup_slope M e7 i = .ok e8)) :
    PerAcct (Local.acc e8 i) := by
  have hji : j ≠ i := Ne.symm hij
  -- the restarts keep PnL, reserve, position and slab length
  have s1 : SameRes e e1 := by rcases h1 with h | h <;> exact restartWarmupIf_sameRes h
  have p1 : SamePos e e1 := by rcases h1 with h | h <;> exact restartWarmupIf_samePos h
  have q1 : (Local.acc e1 i).pnl = (Local.acc e i).pnl := by
    rcases h1 with h | h <;>
    · have := TradeInv.restartWarmupIf_pnl h i; rw [← Kani.tl_acc_eq] at this; exact this
  have s2 : SameRes e1 e2 := by rcases h2 with h | h <;> exact restartWarmupIf_sameRes h
  have p2 : SamePos e1 e2 := by rcases h2 with h | h <;> exact restartWarmupIf_samePos h
  have q2 : (Local.acc e2 i).pnl = (Local.acc e1 i).pnl := by
    rcases h2 with h | h <;>
    · have := TradeInv.restartWarmupIf_pnl h i; rw [← Kani.tl_acc_eq] at this; exact this
  have hi2 : i < e2.accounts.size := by rw [s2.size, s1.size]; exact hi
  have hlo2 : I128_MIN ≤ (Local.acc e2 i).pnl := by rw [q2, q1]; exact hlo
  -- the two loss settlements: `i`'s PnL becomes `max(pnl, 0)`
  have s4 : SameRes e2 e4 ∧ SamePos e2 e4 ∧
      (Local.acc e4 i).pnl = max (Local.acc e2 i).pnl 0 := by
    rcases h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hc := (TradeInv.settle_loss_only_core ha).2
      refine ⟨(settle_loss_only_sameRes ha).trans (settle_loss_only_sameRes hb),
        (settle_loss_only_samePos ha).trans (settle_loss_only_samePos hb), ?_⟩
      have hk : Local.acc e4 i = Local.acc e3 i := Kani.settle_loss_only_keeps hji hb
      rw [hk, hc]; exact settleLossCore_max hi2 hlo2
    · have hk : Local.acc e3 i = Local.acc e2 i := Kani.settle_loss_only_keeps hji ha
      have hi3 : i < e3.accounts.size := by rw [(settle_loss_only_sameRes ha).size]; exact hi2
      have hc := (TradeInv.settle_loss_only_core hb).2
      refine ⟨(settle_loss_only_sameRes ha).trans (settle_loss_only_sameRes hb),
        (settle_loss_only_samePos ha).trans (settle_loss_only_samePos hb), ?_⟩
      rw [hc, settleLossCore_max hi3 (by rw [hk]; exact hlo2), hk]
  obtain ⟨s4, p4, q4⟩ := s4
  have hi4 : i < e4.accounts.size := by rw [s4.size]; exact hi2
  have hres4 : (Local.acc e4 i).reserved_pnl = (Local.acc e i).reserved_pnl := by
    rw [s4.res, s2.res, s1.res]
  have hpnl4 : (Local.acc e4 i).pnl = max (Local.acc e i).pnl 0 := by rw [q4, q2, q1]
  have hr4 : ((Local.acc e4 i).reserved_pnl : Int) ≤ (Local.acc e4 i).pnl := by
    rw [hres4, hpnl4]; unfold clamp_pos_i128 at hr; split at hr <;> omega
  have hw4 : (Local.acc e4 i).pnl < 2 ^ 127 := by
    rw [hpnl4]; unfold I128_MAX at hhi; omega
  have h04 : 0 ≤ (Local.acc e4 i).pnl := by rw [hpnl4]; omega
  -- the profit conversions: `i`'s reserve stays covered, PnL stays in `[0, 2^127)`
  have conv : ∀ E E' : RiskEngine, i < E.accounts.size →
      ((Local.acc E i).reserved_pnl : Int) ≤ (Local.acc E i).pnl → 0 ≤ (Local.acc E i).pnl →
      (Local.acc E i).pnl < 2 ^ 127 → settle_warmup_to_capital M E i = .ok E' →
      ((Local.acc E' i).reserved_pnl : Int) ≤ (Local.acc E' i).pnl ∧
        0 ≤ (Local.acc E' i).pnl ∧ (Local.acc E' i).pnl < 2 ^ 127 := by
    intro E E' hiE hrE h0E hwE hE
    obtain ⟨_, rfl⟩ := TradeInv.settle_warmup_core hE
    rw [(Q3.settleLossCore_nonneg_keeps hiE).2.2.2 h0E]
    have hb := TradeInv.warmupConvertCore_pnl_le E i h0E hwE
    exact ⟨warmupConvertCore_res hiE hrE hwE, hb.1, by omega⟩
  have s6 : SameRes e4 e6 ∧ SamePos e4 e6 ∧
      ((Local.acc e6 i).reserved_pnl : Int) ≤ (Local.acc e6 i).pnl ∧
        0 ≤ (Local.acc e6 i).pnl ∧ (Local.acc e6 i).pnl < 2 ^ 127 := by
    rcases h5 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · refine ⟨(settle_warmup_sameRes ha).trans (settle_warmup_sameRes hb),
        (settle_warmup_to_capital_samePos ha).trans (settle_warmup_to_capital_samePos hb), ?_⟩
      have hk : Local.acc e6 i = Local.acc e5 i := Kani.settle_warmup_to_capital_keeps hji hb
      rw [hk]; exact conv e4 e5 hi4 hr4 h04 hw4 ha
    · have hk : Local.acc e5 i = Local.acc e4 i := Kani.settle_warmup_to_capital_keeps hji ha
      have hi5 : i < e5.accounts.size := by rw [(settle_warmup_sameRes ha).size]; exact hi4
      refine ⟨(settle_warmup_sameRes ha).trans (settle_warmup_sameRes hb),
        (settle_warmup_to_capital_samePos ha).trans (settle_warmup_to_capital_samePos hb), ?_⟩
      exact conv e5 e6 hi5 (by rw [hk]; exact hr4) (by rw [hk]; exact h04)
        (by rw [hk]; exact hw4) hb
  obtain ⟨s6, p6, hr6, h06, hw6⟩ := s6
  have hi6 : i < e6.accounts.size := by rw [s6.size]; exact hi4
  have hpos6 : (Local.acc e6 i).position_size ≠ I128_MIN := by
    rw [p6.pos, p4.pos, p2.pos, p1.pos]; exact hp
  have hcl6 : (Local.acc e6 i).reserved_pnl ≤ clamp_pos_i128 (Local.acc e6 i).pnl := by
    unfold clamp_pos_i128; split <;> omega
  have hn6 : (Local.acc e6 i).pnl ≠ I128_MIN := by unfold I128_MIN; omega
  -- the slope updates
  rcases h7 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have hk : Local.acc e8 i = Local.acc e7 i := Kani.update_warmup_slope_keeps hji hb
    rw [hk]; exact update_warmup_slope_pa hi6 hcl6 hn6 hw6 hpos6 ha
  · have hk : Local.acc e7 i = Local.acc e6 i := Kani.update_warmup_slope_keeps hji ha
    have hi7 : i < e7.accounts.size := by rw [(update_warmup_slope_sameRes ha).size]; exact hi6
    exact update_warmup_slope_pa hi7 (by rw [hk]; exact hcl6) (by rw [hk]; exact hn6)
      (by rw [hk]; exact hw6) (by rw [hk]; exact hpos6) hb

end ColadaEngine.Percolator.TradeCanon
