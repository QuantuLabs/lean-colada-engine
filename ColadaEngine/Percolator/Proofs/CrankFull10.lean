/-
  LEAN-FQ2: the liquidation touch of the crank (`touch_account_for_liquidation`, `colada.rs:1362`)
  keeps `CanonInv ∧ CrankBudget` on every exit that is not a panic, which leaves two calls in the
  crank's hypothesis about the visit.
-/
import ColadaEngine.Percolator.Proofs.CrankFull9

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ2
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.FQ

/-- **The saturating mark settlement keeps the budget** (`settle_mark_to_oracle_best_effort`,
    `colada.rs:2574`): the saturated sum is at most the exact one in absolute value. -/
theorem budget_mark_be {M B o idx : Nat} {E1 E2 : RiskEngine} (hinv : CanonInv M E1)
    (h : CrankBudget M B o E1) (ho : o ≤ MAX_ORACLE_PRICE)
    (hfl : settle_mark_to_oracle_best_effort M E1 idx o = .ok E2) :
    CrankBudget M B o E2 ∧
      (acct E2 idx).pnl.natAbs ≤ (acct E1 idx).pnl.natAbs + markGain o (acct E1 idx) := by
  have hu : is_used M E1 idx = true := (FS.settle_mark_best_effort_shape hfl).1
  have hsz : idx < E1.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  unfold settle_mark_to_oracle_best_effort at hfl
  simp only [show KeeperLocal.acct = acct from rfl, show KeeperLocal.set_pnl = Percolator.set_pnl from rfl,
    show KeeperLocal.setAcct = setAcct from rfl, show KeeperLocal.is_used = is_used from rfl] at hfl
  split at hfl
  · cases hfl
  split at hfl
  · cases hfl
    have hE0 : setAcct E1 idx { acct E1 idx with entry_price := o } =
        Local.modAcc E1 idx (fun a => { a with entry_price := o }) := by
      rw [Q6.local_modAcc_eq]
    rw [hE0]
    have hb : (acct (Local.modAcc E1 idx fun a => { a with entry_price := o }) idx).pnl.natAbs ≤
        (acct E1 idx).pnl.natAbs + markGain o (acct E1 idx) := by
      rw [acct_modAcc_self' _ _ _ hsz]; exact Nat.le_add_right _ _
    exact ⟨budget_of_mark (idx := idx) h ho rfl rfl (fun j hj => acct_modAcc_ne' _ _ _ _ hj)
      (by rw [acct_modAcc_self' _ _ _ hsz]) (by rw [acct_modAcc_self' _ _ _ hsz])
      (by rw [acct_modAcc_self' _ _ _ hsz]) (by rw [acct_modAcc_self' _ _ _ hsz]) hb, hb⟩
  · split at hfl
    · cases hfl
    rename_i mark hmark
    cases hfl
    have hE : setAcct (set_pnl E1 idx (i128_sat_add (acct E1 idx).pnl mark)) idx
        { acct (set_pnl E1 idx (i128_sat_add (acct E1 idx).pnl mark)) idx with entry_price := o } =
        Local.modAcc (Local.set_pnl E1 idx (i128_sat_add (acct E1 idx).pnl mark)) idx
          (fun a => { a with entry_price := o }) := by
      rw [Q6.local_modAcc_eq, Q6.local_set_pnl_eq]
    rw [hE]
    have hsz1 : idx < (Local.set_pnl E1 idx (i128_sat_add (acct E1 idx).pnl mark)).accounts.size := by
      unfold Local.set_pnl; simp only [modAcc_accounts_size]; exact hsz
    have hA := acct_local_set_pnl E1 idx (i128_sat_add (acct E1 idx).pnl mark) hsz
    have hO : ∀ j, j ≠ idx →
        acct (Local.set_pnl E1 idx (i128_sat_add (acct E1 idx).pnl mark)) j = acct E1 j :=
      fun j hj => acct_local_set_pnl_ne E1 idx j _ hj
    have hmb := mark_bound (by rw [← FS.mark_pnl_eq]; exact hmark)
    have hb : (acct (Local.modAcc (Local.set_pnl E1 idx (i128_sat_add (acct E1 idx).pnl mark)) idx
        fun a => { a with entry_price := o }) idx).pnl.natAbs ≤
        (acct E1 idx).pnl.natAbs + markGain o (acct E1 idx) := by
      rw [acct_modAcc_self' _ _ _ hsz1, hA]
      show (i128_sat_add (acct E1 idx).pnl mark).natAbs ≤ _
      have h1 := satI_abs_le ((acct E1 idx).pnl + mark)
      have h2 := Int.natAbs_add_le (acct E1 idx).pnl mark
      unfold i128_sat_add markGain; omega
    exact ⟨budget_of_mark (idx := idx) h ho rfl rfl
      (fun j hj => by rw [acct_modAcc_ne' _ _ _ _ hj, hO j hj])
      (by rw [acct_modAcc_self' _ _ _ hsz1, hA]) (by rw [acct_modAcc_self' _ _ _ hsz1, hA])
      (by rw [acct_modAcc_self' _ _ _ hsz1, hA]) (by rw [acct_modAcc_self' _ _ _ hsz1, hA]) hb, hb⟩

/-- **The saturating mark settlement keeps `CanonInv ∧ CrankBudget`** (`colada.rs:2574`). -/
theorem markbe_cb {M B o idx : Nat} {E1 E2 : RiskEngine} (h : CB M B o E1) (ho : o ≤ MAX_ORACLE_PRICE)
    (hm : settle_mark_to_oracle_best_effort M E1 idx o = .ok E2) : CB M B o E2 := by
  have hu : is_used M E1 idx = true := (FS.settle_mark_best_effort_shape hm).1
  obtain ⟨hb2, hp2⟩ := budget_mark_be h.1 h.2 ho hm
  obtain ⟨-, -, -, hb1⟩ := h.2.2 idx hu
  have hB := lt_of_budget h.2.1 (is_used_lt hu)
  have hok : FS.PnlOk E1 idx (acct E2 idx).pnl :=
    ⟨by unfold FS.ReserveOk; rw [(h.2.2 idx hu).1]; exact Nat.zero_le _, by unfold I128_MIN; omega⟩
  exact ⟨(FS.settle_mark_best_effort_canon h.1 (room_of_budget h.1 h.2).1 hm hok).1, hb2⟩

/-- **The warmup restart keeps `CanonInv ∧ CrankBudget`** (`update_warmup_slope`,
    `colada.rs:2354`): it writes only the account's warmup slope and start slot. -/
theorem upd_cb {M B o idx : Nat} {E1 E2 : RiskEngine} (h : CB M B o E1)
    (hupd : Percolator.update_warmup_slope M E1 idx = .ok E2) : CB M B o E2 := by
  have hl : Local.update_warmup_slope M E1 idx = .ok E2 := by
    rw [← FS.keeper_update_warmup_slope_eq]; exact hupd
  have hu : is_used M E1 idx = true := by
    have h2 := hl
    unfold Local.update_warmup_slope at h2
    cases hh : is_used M E1 idx
    · simp [hh, ColadaEngine.Percolator.local_is_used_eq] at h2
    · rfl
  have hsz : idx < E1.accounts.size := h.1.1.2.2.2.1 ▸ is_used_lt hu
  obtain ⟨-, -, -, hb⟩ := h.2.2 idx hu
  have hB := lt_of_budget h.2.1 (is_used_lt hu)
  have hw : (acct E1 idx).pnl < 2 ^ 127 := by omega
  have hc := FS.restartWarmupIf_canon (b := true) h.1 hu hw (by unfold Local.restartWarmupIf; exact hl)
  refine ⟨hc.1, ?_⟩
  unfold Local.update_warmup_slope at hl
  split at hl
  · cases hl
  simp only [Except.ok.injEq] at hl
  subst hl
  exact budget_frame (idx := idx) h.2 (bfr_modAcc _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩))
    (fun j hj => by rw [acct_modAcc_ne' _ _ _ _ hj])
    (by rw [acct_modAcc_self' _ _ _ hsz]; try exact Nat.le_refl _)

theorem NPS_get_bind {β : Type} {f : RiskEngine → EngM β} {E : RiskEngine} {Q : RiskEngine → Prop}
    (h : NPS (f E) E Q) : NPS (get >>= f) E Q := by
  intro r E' hx hnp
  rw [exec_bind, exec_get] at hx
  exact h r E' hx hnp

/-- **The crank's liquidation touch keeps `CanonInv ∧ CrankBudget` on every exit that is not a
    panic** (`touch_account_for_liquidation`, `colada.rs:1362`, called at 1813 and inside
    `liquidate_at_oracle`): funding, the saturating mark settlement, the warmup restart when the
    available profit grew, and the best-effort fee. Hypothesis `ho`: `colada.rs:1712`. -/
theorem liq_touch_cb {M B now o idx : Nat} {E : RiskEngine} (ho : o ≤ MAX_ORACLE_PRICE)
    (h : CB M B o E) :
    NPS (KeeperLocal.touch_account_for_liquidation M idx now o) E (CB M B o) := by
  have hfee : ∀ E3, CB M B o E3 → NPS (fee_best_effortM M idx now) E3 (CB M B o) :=
    fun _ h3 => NPS_fee_R (CrankBudget M B o) (fun _ _ _ _ hc hr hu hf => budget_fee hc hr hu hf) h3
  unfold KeeperLocal.touch_account_for_liquidation
  refine NPS_bind_Q (NPS_lift_Q h (fun E2 ht => touch_cb h ht)) (fun _ E1 h1 => ?_)
  refine NPS_get_bind ?_
  refine NPS_bind_Q (NPS_lift_Q h1 (fun E2 hm => markbe_cb h1 ho hm)) (fun _ E2 h2 => ?_)
  refine NPS_get_bind ?_
  split
  · exact NPS_bind_Q (NPS_lift_Q h2 (fun E3 hu => upd_cb h2 hu)) (fun _ E3 h3 => hfee E3 h3)
  · exact hfee E2 h2

/-- The liquidation and the oracle close of the crank's visit (`liquidate_at_oracle`,
    `colada.rs:2242`; `oracle_close_position_core`, 2162) keep `CanonInv ∧ CrankBudget` on every
    exit that is not a panic. -/
def CloseSteps2 (M B now o : Nat) : Prop :=
  ∀ idx E, CB M B o E →
    NPS (liquidate_at_oracle M idx now o) E (CB M B o) ∧
    NPS (oracle_close_position_core M idx o) E (CB M B o)

theorem closeSteps_of2 {M B now o : Nat} (ho : o ≤ MAX_ORACLE_PRICE) (h2 : CloseSteps2 M B now o) :
    CloseSteps M B now o :=
  fun idx E hE => ⟨(h2 idx E hE).1, liq_touch_cb ho hE, force_realize_cb ho hE, (h2 idx E hE).2⟩

/-- **`keeper_crank` from a budget on the starting engine, both outcomes of the sweep**, with both
    touches of the visit proven: the hypothesis about the visit is `CloseSteps2` (the liquidation
    and the oracle close). Hypothesis `ho`: `keeper_crank` returns `Overflow` for an oracle above
    `MAX_ORACLE_PRICE` (`colada.rs:1712`). -/
theorem keeper_crank_budget_post2 {M B caller now o : Nat} {rate : Int} {ap : Bool}
    (hpow : ∃ k, M = 2 ^ k) (hM16 : M ≤ U16_MAX) (ho : o ≤ MAX_ORACLE_PRICE)
    (hcs : CloseSteps2 M B now o) {E : RiskEngine} (hinv : CanonInv M E)
    (hst : StartBudget M B o now E) :
    OkR (keeper_crank M caller now o rate ap) E (CrankPost M) :=
  keeper_crank_budget_post hpow hM16 (closeSteps_of2 ho hcs) hinv hst

end ColadaEngine.Percolator.FQ2
