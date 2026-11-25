/-
  `liquidate_at_oracle` (colada.rs:2242) keeps Kani's `canonical_inv` (`CanonInv`) for every
  state: the keeper's warmup settlement, the full and partial oracle closes, and the whole
  liquidation.
-/
import ColadaEngine.Percolator.Proofs.CrankInv2
import ColadaEngine.Percolator.Proofs.Copies
import ColadaEngine.Percolator.Proofs.TradeInvAfter

namespace ColadaEngine.Percolator.FR
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.FS

/-! ## The keeper's warmup settlement is the trading model's -/

/-- The loss half of the keeper's `settle_warmup_to_capital` (colada.rs:3496–3511) is the trading
    model's `settleLossCore`: the same capital pays the same loss, the same rest is written off. -/
theorem warmLoss_eq (e : RiskEngine) (i : Nat) : warmLoss e i = settleLossCore e i := by
  unfold warmLoss settleLossCore lossPayStep
  simp only [local_acc_eq_acct, local_set_pnl_copy_eq, local_set_capital_copy_eq, keeper_acct_copy_eq,
    keeper_set_pnl_copy_eq, keeper_set_capital_copy_eq]
  by_cases h : (acct e i).pnl < 0
  · simp only [h, ite_true]
    congr 1
  · simp only [h, ite_false]

/-- The profit half of the keeper's `settle_warmup_to_capital` (colada.rs:3515–3562) is the
    trading model's `warmupConvertCore` for a PnL below `2^127` (an `i128`): the same matured
    profit leaves PnL and the same haircut amount enters capital. -/
theorem warmProfit_eq (e : RiskEngine) (i : Nat) (hw : (acct e i).pnl < 2 ^ 127) :
    warmProfit e i = .ok (warmupConvertCore e i) := by
  unfold warmProfit warmupConvertCore
  simp only [local_acc_eq_acct, local_set_pnl_copy_eq, local_set_capital_copy_eq, keeper_acct_copy_eq,
    keeper_set_pnl_copy_eq, keeper_set_capital_copy_eq, local_modAcc_eq, local_haircut_ratio_copy_eq,
    local_pay_fee_debt_from_capital_copy_eq, local_warmup_cap_for_copy_eq, Local.availGross]
  by_cases hp : (acct e i).pnl > 0
  · simp only [hp, ite_true]
    have hx : ∀ c, min (u128_sat_sub (acct e i).pnl.toNat (acct e i).reserved_pnl) c < 2 ^ 127 := by
      intro c
      have h2 : (acct e i).pnl.toNat < 2 ^ 127 := by omega
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.min_le_left _ _) (u128_sat_sub_le _ _)) h2
    simp only [u128_as_i128_small (hx _)]
    rfl
  · simp only [hp, ite_false]

/-- The loss settlement leaves a PnL below `2^127` when it starts from an `i128` PnL. -/
theorem settleLossCore_pnl_lt {e : RiskEngine} {i : Nat} (hsz : i < e.accounts.size)
    (hmin : I128_MIN ≤ (acct e i).pnl) (hw : (acct e i).pnl < 2 ^ 127) :
    (acct (settleLossCore e i) i).pnl < 2 ^ 127 := by
  by_cases hn : (acct e i).pnl < 0
  · have := (settleLossCore_negative e i hsz (by rw [local_acc_eq_acct]; exact hmin)
      (by rw [local_acc_eq_acct]; exact hn)).1
    rw [local_acc_eq_acct] at this
    rw [this]; decide
  · have : settleLossCore e i = e := by
      unfold settleLossCore; rw [local_acc_eq_acct]; simp [hn]
    rw [this]; exact hw

/-- **The keeper's warmup settlement equals the trading model's** for an account whose PnL is an
    `i128` (`RiskEngine.WF`; every `CanonInv` state whose PnL went through a saturating or
    checked `i128` write): every theorem about `settle_warmup_to_capital` (Trading.lean) applies to
    the copy that `oracle_close_position_core` and `_slice_core` call. -/
theorem keeper_warmup_eq (M : Nat) (e : RiskEngine) (i : Nat) (hsz : i < e.accounts.size)
    (hmin : I128_MIN ≤ (acct e i).pnl) (hw : (acct e i).pnl < 2 ^ 127) :
    KeeperLocal.settle_warmup_to_capital M e i = settle_warmup_to_capital M e i := by
  rw [settle_warmup_split]
  unfold settle_warmup_to_capital
  simp only [keeper_is_used_copy_eq, local_is_used_copy_eq]
  by_cases hu : (!is_used M e i) = true
  · simp only [hu, ite_true]
  · simp only [hu, ite_false]
    rw [warmLoss_eq, warmProfit_eq _ _ (settleLossCore_pnl_lt hsz hmin hw)]

/-! ## The writes of an oracle close -/

/-- The position writes of an oracle close (colada.rs:2104–2131 and 2190–2213): account `idx`'s
    position goes from `pos` to `q` (`|q| + k = |pos|`), open interest drops by `k`, and for an
    LP `net_lp_pos` moves by `q − pos` and `lp_sum_abs` drops by `k`. Every aggregate stays exact and
    the invariant (with `idx`'s PnL clauses open) is kept. -/
theorem pos_writes_canonBut {M : Nat} {E1 E : RiskEngine} {idx : Nat} {q : Int} {en k : Nat}
    (h1 : CanonBut M E1 idx) (hu : is_used M E1 idx = true) (hq : q ≠ I128_MIN)
    (hk : q.natAbs + k = (acct E1 idx).position_size.natAbs)
    (hA : E.accounts = (setAcct E1 idx { acct E1 idx with position_size := q, entry_price := en }).accounts)
    (hU : E.used = E1.used) (hc : E.c_tot = E1.c_tot) (hp : E.pnl_pos_tot = E1.pnl_pos_tot)
    (hins : E.insurance_fund = E1.insurance_fund) (hv : E.vault = E1.vault)
    (hoi : E.total_open_interest + k = E1.total_open_interest)
    (hlp : E.net_lp_pos + (if (acct E1 idx).is_lp then (acct E1 idx).position_size else 0) =
      E1.net_lp_pos + (if (acct E1 idx).is_lp then q else 0))
    (hla : E.lp_sum_abs + (if (acct E1 idx).is_lp then k else 0) = E1.lp_sum_abs)
    (hmax : E.lp_max_abs = E1.lp_max_abs) (hn : E.num_used_accounts = E1.num_used_accounts)
    (hnf : E.next_free = E1.next_free) (hfh : E.free_head = E1.free_head)
    (hpar : E.params = E1.params) (hcc : E.crank_cursor = E1.crank_cursor)
    (hgc : E.gc_cursor = E1.gc_cursor) (hlc : E.liq_cursor = E1.liq_cursor) :
    CanonBut M E idx ∧ acct E idx = { acct E1 idx with position_size := q, entry_price := en } ∧
      (∀ j, j ≠ idx → acct E j = acct E1 j) := by
  obtain ⟨hs1, hcb, hoth, -, hsl⟩ := h1
  have hsz : idx < E1.accounts.size := hs1.2.2.2.1 ▸ is_used_lt hu
  have hacc : ∀ j, acct E j = acct (setAcct E1 idx { acct E1 idx with position_size := q, entry_price := en }) j := by
    intro j; simp only [acct, hA]
  have hself : acct E idx = { acct E1 idx with position_size := q, entry_price := en } := by
    rw [hacc, acct_setAcct_same hsz]
  have hagg : AggregatesExact M E := by
    apply aggregates_of_setAcct hsz hu hs1.1 hU hA
    · rw [hc]
    · rw [hp]
    · simp only; omega
    · simp only [Account.is_lp] at hlp ⊢; exact hlp
    · show E.lp_sum_abs + (if (acct E1 idx).is_lp then (acct E1 idx).position_size.natAbs else 0) =
        E1.lp_sum_abs + (if (acct E1 idx).is_lp then q.natAbs else 0)
      by_cases hl : (acct E1 idx).is_lp = true
      · simp only [hl, ite_true] at hla ⊢; omega
      · simp only [hl] at hla ⊢; simp at hla ⊢; omega
    · intro hl
      have := lp_max_of_used hs1.1 hu hl
      show q.natAbs ≤ E.lp_max_abs
      rw [hmax]; omega
    · rw [hmax]; exact Nat.le_refl _
    · exact hn
  refine ⟨⟨SlabInv_frame hs1 hagg ?_ hU hnf hfh (by rw [hA, size_setAcct]) hv, ?_, ?_, ?_, ?_⟩, hself,
    fun j hj => by rw [hacc, acct_setAcct_ne _ _ _ _ hj]⟩
  · unfold Conservation at *; rw [hc, hins, hv]; exact hs1.2.1
  · obtain ⟨h1, h2, h3, h4⟩ := hcb; exact ⟨hpar ▸ h1, hcc ▸ h2, hgc ▸ h3, hlc ▸ h4⟩
  · intro j hj hji
    have hj1 : is_used M E1 j = true := by rw [← is_used_congr hU]; exact hj
    rw [hacc, acct_setAcct_ne _ _ _ _ hji]; exact hoth j hj1 hji
  · rw [hself]; exact hq
  · rw [hself]; exact hsl


/-- The warmup settlement at the end of an oracle close (colada.rs:2135 / 2218), reached with the
    account's PnL clauses open: with no reserved PnL it settles any loss down to `i128::MIN` or
    converts profit, and leaves the canonical invariant, a nonnegative PnL, the same reserve and
    position, and every other account untouched. -/
theorem warm_tail {M : Nat} {E E6 : RiskEngine} {idx : Nat} (hc : CanonBut M E idx)
    (hu : is_used M E idx = true) (hres : (acct E idx).reserved_pnl = 0) (hP : PnlPosRoom E)
    (hmin : I128_MIN ≤ (acct E idx).pnl) (hw : (acct E idx).pnl < 2 ^ 127)
    (h : KeeperLocal.settle_warmup_to_capital M E idx = .ok E6) :
    CanonInv M E6 ∧ E6.used = E.used ∧ (acct E6 idx).reserved_pnl = 0 ∧
      (acct E6 idx).position_size = (acct E idx).position_size ∧ 0 ≤ (acct E6 idx).pnl ∧
      (acct E6 idx).pnl < 2 ^ 127 ∧ (∀ j, j ≠ idx → acct E6 j = acct E j) := by
  have hsz : idx < E.accounts.size := hc.1.2.2.2.1 ▸ is_used_lt hu
  rw [keeper_warmup_eq M E idx hsz hmin hw] at h
  have he6 := settle_warmup_to_capital_eq h
  obtain ⟨hnn, hk1, hsl1, -⟩ := Q3.settleLossCore_nonneg_keeps (e := E) (i := idx) hsz
  rw [local_acc_eq_acct] at hnn hsl1
  have hk1' := hk1
  obtain ⟨hU1, hS1, hO1, hR1, hp1⟩ := hk1'
  rw [local_acc_eq_acct] at hR1 hp1 hO1
  have hi1 : idx < (settleLossCore E idx).accounts.size := by rw [hS1]; exact hsz
  have hpa1 : PerAcct (Local.acc (settleLossCore E idx) idx) := by
    rw [local_acc_eq_acct]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hR1, hres]; exact Nat.zero_le _
    · unfold I128_MIN; omega
    · rw [hp1]; exact hc.2.2.2.1
    · rw [hsl1]; exact hc.2.2.2.2
  have hw1 : (Local.acc (settleLossCore E idx) idx).pnl < 2 ^ 127 := by
    rw [local_acc_eq_acct]; exact settleLossCore_pnl_lt hsz hmin hw
  obtain ⟨⟨hU2, hS2, hO2, hR2, hp2⟩, hpa2⟩ := Q3.warmupConvertCore_pa hi1 hpa1 hw1
  rw [local_acc_eq_acct] at hR2 hp2 hO2
  obtain ⟨hnn2, hle2⟩ := TradeInv.warmupConvertCore_pnl_le (settleLossCore E idx) idx
    (by rw [local_acc_eq_acct]; exact hnn) hw1
  rw [local_acc_eq_acct] at hnn2 hle2 hw1
  have hcanon : CanonInv M E6 := by
    by_cases hp0 : 0 ≤ (acct E idx).pnl
    · have hinv : CanonInv M E :=
        canon_of_canonBut hc (by rw [hres]; exact Nat.zero_le _) (by unfold I128_MIN; omega)
      have hpp : E.pnl_pos_tot + clamp_pos_i128 (acct E idx).pnl ≤ U128_MAX := by
        unfold PnlPosRoom at hP; unfold clamp_pos_i128 U128_MAX; split <;> omega
      exact Q6.settle_warmup_positive_canon hinv hu hc.1.2.2.2.1 hpp hp0 hw h
    · have hP' : E.pnl_pos_tot ≤ U128_MAX := by unfold PnlPosRoom at hP; unfold U128_MAX; omega
      exact (settle_warmup_loss_canon hc hu hP' hmin (by omega)
        (by unfold ReserveOk; rw [hres]; exact Nat.zero_le _) h).1
  subst he6
  have hpa2' : PerAcct (acct (warmupConvertCore (settleLossCore E idx) idx) idx) := by
    rw [← local_acc_eq_acct]; exact hpa2
  refine ⟨hcanon, hU2.trans hU1, by rw [hR2, hR1, hres], by rw [hp2, hp1], hnn2, ?_, ?_⟩
  · omega
  · intro j hj; rw [hO2 j hj, hO1 j hj]


end ColadaEngine.Percolator.FR
