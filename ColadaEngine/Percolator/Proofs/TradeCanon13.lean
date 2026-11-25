/-
  The after-commit phase of `execute_trade` (`colada.rs:3428–3449`) never credits a trader: its
  PnL afterwards is at most `max(pnl, 0)` of the PnL the commit wrote.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon11

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

/-- **The settlement after a fill never credits PnL to a trader**: through the warmup restarts,
    the loss settlement, the profit conversion and the slope update of both sides, trader `i`'s
    PnL ends at most `max(pnl, 0)` of the PnL the fill wrote — a loss is moved to 0 (paid from
    capital or written off), and profit only leaves PnL (into capital). So a reserve the written
    PnL does not cover stays uncovered after the trade.
    Hypotheses: `hij` the two traders differ (`colada.rs:2995`); `hi` `i` is in the slab;
    `hlo`, `hhi` the written PnL is an `i128` (the commit writes it with checked arithmetic,
    `colada.rs:3350`). -/
theorem after_side_pnl_le {M : Nat} {e e1 e2 e3 e4 e5 e6 e7 e8 : RiskEngine} {i j : Nat}
    {bi bj : Bool} (hij : i ≠ j) (hi : i < e.accounts.size)
    (hlo : I128_MIN ≤ (Local.acc e i).pnl) (hhi : (Local.acc e i).pnl ≤ I128_MAX)
    (h1 : Local.restartWarmupIf M e i bi = .ok e1 ∨ Local.restartWarmupIf M e j bj = .ok e1)
    (h2 : Local.restartWarmupIf M e1 i bi = .ok e2 ∨ Local.restartWarmupIf M e1 j bj = .ok e2)
    (h3 : (settle_loss_only M e2 i = .ok e3 ∧ settle_loss_only M e3 j = .ok e4) ∨
      (settle_loss_only M e2 j = .ok e3 ∧ settle_loss_only M e3 i = .ok e4))
    (h5 : (settle_warmup_to_capital M e4 i = .ok e5 ∧ settle_warmup_to_capital M e5 j = .ok e6) ∨
      (settle_warmup_to_capital M e4 j = .ok e5 ∧ settle_warmup_to_capital M e5 i = .ok e6))
    (h7 : (Local.update_warmup_slope M e6 i = .ok e7 ∧ Local.update_warmup_slope M e7 j = .ok e8) ∨
      (Local.update_warmup_slope M e6 j = .ok e7 ∧ Local.update_warmup_slope M e7 i = .ok e8)) :
    (Local.acc e8 i).pnl ≤ max (Local.acc e i).pnl 0 := by
  have hji : j ≠ i := Ne.symm hij
  have s1 : SameRes e e1 := by rcases h1 with h | h <;> exact restartWarmupIf_sameRes h
  have q1 : (Local.acc e1 i).pnl = (Local.acc e i).pnl := by
    rcases h1 with h | h <;>
    · have := TradeInv.restartWarmupIf_pnl h i; rw [← Kani.tl_acc_eq] at this; exact this
  have s2 : SameRes e1 e2 := by rcases h2 with h | h <;> exact restartWarmupIf_sameRes h
  have q2 : (Local.acc e2 i).pnl = (Local.acc e1 i).pnl := by
    rcases h2 with h | h <;>
    · have := TradeInv.restartWarmupIf_pnl h i; rw [← Kani.tl_acc_eq] at this; exact this
  have hi2 : i < e2.accounts.size := by rw [s2.size, s1.size]; exact hi
  have hlo2 : I128_MIN ≤ (Local.acc e2 i).pnl := by rw [q2, q1]; exact hlo
  have s4 : SameRes e2 e4 ∧ (Local.acc e4 i).pnl = max (Local.acc e2 i).pnl 0 := by
    rcases h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hc := (TradeInv.settle_loss_only_core ha).2
      refine ⟨(settle_loss_only_sameRes ha).trans (settle_loss_only_sameRes hb), ?_⟩
      have hk : Local.acc e4 i = Local.acc e3 i := Kani.settle_loss_only_keeps hji hb
      rw [hk, hc]; exact settleLossCore_max hi2 hlo2
    · have hk : Local.acc e3 i = Local.acc e2 i := Kani.settle_loss_only_keeps hji ha
      have hi3 : i < e3.accounts.size := by rw [(settle_loss_only_sameRes ha).size]; exact hi2
      have hc := (TradeInv.settle_loss_only_core hb).2
      refine ⟨(settle_loss_only_sameRes ha).trans (settle_loss_only_sameRes hb), ?_⟩
      rw [hc, settleLossCore_max hi3 (by rw [hk]; exact hlo2), hk]
  obtain ⟨s4, q4⟩ := s4
  have hi4 : i < e4.accounts.size := by rw [s4.size]; exact hi2
  have hpnl4 : (Local.acc e4 i).pnl = max (Local.acc e i).pnl 0 := by rw [q4, q2, q1]
  have hw4 : (Local.acc e4 i).pnl < 2 ^ 127 := by
    rw [hpnl4]; unfold I128_MAX at hhi; omega
  have h04 : 0 ≤ (Local.acc e4 i).pnl := by rw [hpnl4]; omega
  have conv : ∀ E E' : RiskEngine, i < E.accounts.size → 0 ≤ (Local.acc E i).pnl →
      (Local.acc E i).pnl < 2 ^ 127 → settle_warmup_to_capital M E i = .ok E' →
      (Local.acc E' i).pnl ≤ (Local.acc E i).pnl := by
    intro E E' hiE h0E hwE hE
    obtain ⟨_, rfl⟩ := TradeInv.settle_warmup_core hE
    rw [(Q3.settleLossCore_nonneg_keeps hiE).2.2.2 h0E]
    exact (TradeInv.warmupConvertCore_pnl_le E i h0E hwE).2
  have q6 : (Local.acc e6 i).pnl ≤ (Local.acc e4 i).pnl := by
    rcases h5 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hk : Local.acc e6 i = Local.acc e5 i := Kani.settle_warmup_to_capital_keeps hji hb
      rw [hk]; exact conv e4 e5 hi4 h04 hw4 ha
    · have hk : Local.acc e5 i = Local.acc e4 i := Kani.settle_warmup_to_capital_keeps hji ha
      have hi5 : i < e5.accounts.size := by rw [(settle_warmup_sameRes ha).size]; exact hi4
      have := conv e5 e6 hi5 (by rw [hk]; exact h04) (by rw [hk]; exact hw4) hb
      rw [hk] at this; exact this
  have q8 : (Local.acc e8 i).pnl = (Local.acc e6 i).pnl := by
    rcases h7 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [(update_warmup_slope_samePnl hb).pnl, (update_warmup_slope_samePnl ha).pnl]
    · rw [(update_warmup_slope_samePnl hb).pnl, (update_warmup_slope_samePnl ha).pnl]
  rw [q8, ← hpnl4]; exact q6

/-- **The after-commit phase never credits either trader** (`colada.rs:3428–3449`): each trader's
    PnL afterwards is at most `max(pnl, 0)` of the PnL the commit wrote.
    Hypotheses: `hul` the traders differ (`colada.rs:2995`); `hu`, `hl` both in the slab;
    `hbu`, `hbl` the written PnL are `i128` values (checked arithmetic, `colada.rs:3350`). -/
theorem tradeAfter_pnl_le {M : Nat} {e e' : RiskEngine} {l u una lna : Nat} {g : TradeLegs}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (hbu : I128_MIN ≤ (Local.acc e u).pnl ∧ (Local.acc e u).pnl ≤ I128_MAX)
    (hbl : I128_MIN ≤ (Local.acc e l).pnl ∧ (Local.acc e l).pnl ≤ I128_MAX)
    (h : tradeAfter M e l u g una lna = .ok e') :
    (Local.acc e' u).pnl ≤ max (Local.acc e u).pnl 0 ∧
      (Local.acc e' l).pnl ≤ max (Local.acc e l).pnl 0 := by
  unfold tradeAfter at h; simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  exact ⟨after_side_pnl_le hul hu hbu.1 hbu.2 (Or.inl h1) (Or.inr h2) (Or.inl ⟨h3, h4⟩)
      (Or.inl ⟨h5, h6⟩) (Or.inl ⟨h7, h⟩),
    after_side_pnl_le (Ne.symm hul) hl hbl.1 hbl.2 (Or.inr h1) (Or.inl h2) (Or.inr ⟨h3, h4⟩)
      (Or.inr ⟨h5, h6⟩) (Or.inr ⟨h7, h⟩)⟩

/-- **A reserve the commit's PnL does not cover stays uncovered after the trade**: if the user's
    `reserved_pnl` exceeds the positive part of the PnL the commit wrote, the per-account invariant
    (Kani's PA1, `kani.rs:388`) fails for the user once the after-commit phase completes. This is
    why `TradeReserveOk` cannot be weakened: it is necessary as well as sufficient for PA1 of the
    user after the trade (the LP is symmetric). Hypotheses: as `tradeAfter_pnl_le`; `hgap` the
    reserve exceeds the positive part of the written PnL. -/
theorem tradeAfter_reserve_uncovered {M : Nat} {e e' : RiskEngine} {l u una lna : Nat}
    {g : TradeLegs} (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (hbu : I128_MIN ≤ (Local.acc e u).pnl ∧ (Local.acc e u).pnl ≤ I128_MAX)
    (hbl : I128_MIN ≤ (Local.acc e l).pnl ∧ (Local.acc e l).pnl ≤ I128_MAX)
    (hgap : clamp_pos_i128 (Local.acc e u).pnl < (Local.acc e u).reserved_pnl)
    (h : tradeAfter M e l u g una lna = .ok e') :
    (Local.acc e' u).reserved_pnl > clamp_pos_i128 (Local.acc e' u).pnl := by
  have hp := (tradeAfter_pnl_le hul hu hl hbu hbl h).1
  rw [(tradeAfter_sameRes h).res u]
  unfold clamp_pos_i128 at hgap ⊢
  split at hgap <;> split <;> omega

end ColadaEngine.Percolator.TradeCanon
