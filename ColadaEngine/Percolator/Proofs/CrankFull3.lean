/-
  LEAN-FQ2: the funding settlement and the warmup settlement keep the crank's budget, and the
  visit's settlement prefix (funding, then warmup) keeps `CanonInv ∧ CrankBudget` from every
  state satisfying it.
-/
import ColadaEngine.Percolator.Proofs.CrankFull2

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ2
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.FQ
open ColadaEngine.Percolator.Q3

theorem acct_local_set_pnl (e : RiskEngine) (i : Nat) (p : Int) (h : i < e.accounts.size) :
    acct (Local.set_pnl e i p) i = { acct e i with pnl := p } := by
  unfold Local.set_pnl; exact acct_modAcc_self' _ _ _ h

theorem acct_local_set_pnl_ne (e : RiskEngine) (i j : Nat) (p : Int) (h : j ≠ i) :
    acct (Local.set_pnl e i p) j = acct e j := by
  unfold Local.set_pnl; exact acct_modAcc_ne' _ _ _ _ h

theorem okOr_div {r p : Int} {err : RiskError}
    (h : Local.okOr (i128_checked_div r 1000000) err = .ok p) : p = r.tdiv 1000000 := by
  unfold i128_checked_div at h
  rw [if_neg (by decide)] at h
  exact (FS.okOr_chkI h).1

/-- The funding payment (`colada.rs:2492–2506`) is at most `ceil(|position| × |ΔF| / 10^6)` in
    absolute value: the PnL it writes moves by no more than that. -/
theorem fundingPayStep_bound {e e1 : RiskEngine} {i : Nat} {dF : Int}
    (h : Local.fundingPayStep e i dF = .ok e1) :
    e1 = e ∨ ∃ p, e1 = Local.set_pnl e i p ∧
      (p - (Local.acc e i).pnl).natAbs ≤
        ((Local.acc e i).position_size.natAbs * dF.natAbs + 999999) / 1000000 := by
  unfold Local.fundingPayStep at h
  split at h
  · simp only [ex_bind_ok] at h
    obtain ⟨raw, hraw, h⟩ := h
    unfold i128_checked_mul at hraw
    obtain ⟨rfl, -⟩ := FS.okOr_chkI hraw
    have hm : ((Local.acc e i).position_size * dF).natAbs =
        (Local.acc e i).position_size.natAbs * dF.natAbs := Int.natAbs_mul _ _
    have hfin : ∀ {pay : Int}, pay.natAbs ≤
        ((Local.acc e i).position_size.natAbs * dF.natAbs + 999999) / 1000000 →
        (∃ a, Local.okOr (i128_checked_sub (Local.acc e i).pnl pay) .Overflow = .ok a ∧
          (pure (Local.set_pnl e i a) : Result RiskEngine) = .ok e1) →
        ∃ p, e1 = Local.set_pnl e i p ∧ (p - (Local.acc e i).pnl).natAbs ≤
          ((Local.acc e i).position_size.natAbs * dF.natAbs + 999999) / 1000000 := by
      intro pay hpay hq
      obtain ⟨p, hp, hq⟩ := hq
      unfold i128_checked_sub at hp
      obtain ⟨rfl, -⟩ := FS.okOr_chkI hp
      rw [ex_pure_ok] at hq
      refine ⟨_, hq.symm, ?_⟩
      have : (Local.acc e i).pnl - pay - (Local.acc e i).pnl = -pay := by omega
      rw [this, Int.natAbs_neg]; exact hpay
    split at h
    · rename_i hpos
      simp only [ex_bind_ok] at h
      obtain ⟨r, hr, pay, hpay, h⟩ := h
      unfold i128_checked_add at hr
      obtain ⟨rfl, -⟩ := FS.okOr_chkI hr
      rw [okOr_div hpay] at h
      refine Or.inr (hfin ?_ h)
      rw [Int.natAbs_tdiv]
      show ((Local.acc e i).position_size * dF + 999999).natAbs / 1000000 ≤ _
      have : ((Local.acc e i).position_size * dF + 999999).natAbs =
          ((Local.acc e i).position_size * dF).natAbs + 999999 := by omega
      rw [this, hm]; exact Nat.le_refl _
    · simp only [ex_bind_ok] at h
      obtain ⟨pay, hpay, h⟩ := h
      rw [okOr_div hpay] at h
      refine Or.inr (hfin ?_ h)
      rw [Int.natAbs_tdiv]
      show ((Local.acc e i).position_size * dF).natAbs / 1000000 ≤ _
      rw [hm]; exact Nat.div_le_div_right (by omega)
  · rw [ex_pure_ok] at h; exact Or.inl h.symm

/-- A write to account `idx` that keeps its position, entry price and reserve, keeps every other
    account, the bitmap and the global index, and does not raise `|PnL| + fundGain` keeps the
    budget. -/
theorem budget_of_write {M B o idx : Nat} {E1 E2 : RiskEngine} (h : CrankBudget M B o E1)
    (hU : E2.used = E1.used) (hF : E2.funding_index_qpb_e6 = E1.funding_index_qpb_e6)
    (hoth : ∀ j, j ≠ idx → acct E2 j = acct E1 j)
    (hp : (acct E2 idx).position_size = (acct E1 idx).position_size)
    (he : (acct E2 idx).entry_price = (acct E1 idx).entry_price)
    (hr : (acct E2 idx).reserved_pnl = (acct E1 idx).reserved_pnl)
    (hb : (acct E2 idx).pnl.natAbs + fundGain E2.funding_index_qpb_e6 (acct E2 idx) ≤
      (acct E1 idx).pnl.natAbs + fundGain E1.funding_index_qpb_e6 (acct E1 idx)) :
    CrankBudget M B o E2 := by
  refine ⟨h.1, fun i hi => ?_⟩
  have hi' : is_used M E1 i = true := by rw [is_used_congr hU] at hi; exact hi
  obtain ⟨r1, p1, e1, b1⟩ := h.2 i hi'
  by_cases hj : i = idx
  · subst hj
    have hg : markGain o (acct E2 i) = markGain o (acct E1 i) := by unfold markGain; rw [hp, he]
    exact ⟨by rw [hr]; exact r1, by rw [hp]; exact p1, by rw [he]; exact e1, by omega⟩
  · rw [hoth i hj, hF]; exact ⟨r1, p1, e1, b1⟩

/-- **The funding settlement keeps the budget** (`touch_account`, `colada.rs:2523`): the PnL
    moves by at most the account's pending funding, which drops to zero with the new snapshot. -/
theorem budget_touch {M B o idx : Nat} {E1 E2 : RiskEngine} (hinv : CanonInv M E1)
    (h : CrankBudget M B o E1) (ht : Percolator.touch_account M E1 idx = .ok E2) :
    CrankBudget M B o E2 := by
  have hfl : Local.touch_account M E1 idx = .ok E2 := by
    rw [← FS.keeper_touch_account_eq]; exact ht
  have hu : is_used M E1 idx = true := (FS.touch_account_shape hfl).1
  have hsz : idx < E1.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  unfold Local.touch_account at hfl
  split at hfl
  · cases hfl
  unfold Local.settle_account_funding at hfl
  simp only [ex_bind_ok] at hfl
  obtain ⟨dF, hdF, e1, h1, hfl⟩ := hfl
  rw [ex_pure_ok] at hfl
  unfold i128_checked_sub at hdF
  obtain ⟨rfl, -⟩ := FS.okOr_chkI hdF
  subst hfl
  have hg0 : ∀ a : Account, fundGain E1.funding_index_qpb_e6
      { a with funding_index := E1.funding_index_qpb_e6 } = 0 := by
    intro a; unfold fundGain; simp
  rcases fundingPayStep_bound h1 with he1 | ⟨p, he1, hp⟩
  · rw [he1]
    refine budget_of_write (idx := idx) h rfl rfl (fun j hj => acct_modAcc_ne' _ _ _ _ hj)
      (by rw [acct_modAcc_self' _ _ _ hsz]) (by rw [acct_modAcc_self' _ _ _ hsz])
      (by rw [acct_modAcc_self' _ _ _ hsz]) ?_
    rw [acct_modAcc_self' _ _ _ hsz]
    show (acct E1 idx).pnl.natAbs + fundGain E1.funding_index_qpb_e6
      { acct E1 idx with funding_index := E1.funding_index_qpb_e6 } ≤ _
    rw [hg0]; omega
  · rw [he1]
    have hsz1 : idx < (Local.set_pnl E1 idx p).accounts.size := by
      unfold Local.set_pnl; simp only [modAcc_accounts_size]; exact hsz
    have hA := acct_local_set_pnl E1 idx p hsz
    have hO : ∀ j, j ≠ idx → acct (Local.set_pnl E1 idx p) j = acct E1 j :=
      fun j hj => acct_local_set_pnl_ne E1 idx j p hj
    refine budget_of_write (idx := idx) h rfl rfl
      (fun j hj => by rw [acct_modAcc_ne' _ _ _ _ hj, hO j hj])
      (by rw [acct_modAcc_self' _ _ _ hsz1, hA]) (by rw [acct_modAcc_self' _ _ _ hsz1, hA])
      (by rw [acct_modAcc_self' _ _ _ hsz1, hA]) ?_
    rw [acct_modAcc_self' _ _ _ hsz1, hA]
    show p.natAbs + fundGain E1.funding_index_qpb_e6
      { acct E1 idx with pnl := p, funding_index := E1.funding_index_qpb_e6 } ≤ _
    have h0 : fundGain E1.funding_index_qpb_e6
        { acct E1 idx with pnl := p, funding_index := E1.funding_index_qpb_e6 } = 0 := by
      unfold fundGain; simp
    rw [h0]
    rw [local_acc_eq_acct] at hp
    have hfg : fundGain E1.funding_index_qpb_e6 (acct E1 idx) =
        ((acct E1 idx).position_size.natAbs *
          (E1.funding_index_qpb_e6 - (acct E1 idx).funding_index).natAbs + 999999) / 1000000 := rfl
    rw [hfg]
    have := Int.natAbs_add_le (p - (acct E1 idx).pnl) (acct E1 idx).pnl
    have heq : p - (acct E1 idx).pnl + (acct E1 idx).pnl = p := by omega
    rw [heq] at this
    omega

/-- **The crank's warmup settlement keeps the budget** (`settle_warmup_to_capital_for_crank`,
    `colada.rs:1310`): it pays a loss from capital (writing off the rest) or converts matured
    profit, so the PnL only moves toward zero, and no position, snapshot, entry or reserve moves. -/
theorem budget_warmup {M B o idx : Nat} {E : RiskEngine} (hinv : CanonInv M E)
    (h : CrankBudget M B o E) :
    CrankBudget M B o (KeeperLocal.settle_warmup_to_capital_for_crank M E idx) := by
  unfold KeeperLocal.settle_warmup_to_capital_for_crank
  cases hu : is_used M E idx with
  | false =>
    have he : KeeperLocal.settle_warmup_to_capital M E idx = .error .AccountNotFound := by
      rw [settle_warmup_split]; simp [keeper_is_used_copy_eq, hu]
    rw [he]; exact h
  | true =>
    obtain ⟨-, -, -, hb⟩ := h.2 idx hu
    have hB := lt_of_budget h.1 (is_used_lt hu)
    have hmin : I128_MIN ≤ (acct E idx).pnl := by unfold I128_MIN; omega
    have hw : (acct E idx).pnl < 2 ^ 127 := by omega
    have hs : E.accounts.size = M := hinv.1.2.2.2.1
    have hsz : idx < E.accounts.size := hs ▸ is_used_lt hu
    rw [keeper_settle_warmup_eq M hsz hmin hw]
    cases hst : Percolator.settle_warmup_to_capital M E idx with
    | error err => exact h
    | ok E3 =>
      have hpa : PerAcct (Local.acc E idx) := by
        have := hinv.2.2 idx hu; rw [← acc_eq_acct] at this; exact this
      obtain ⟨hk, -⟩ := settle_warmup_pa hsz hpa (by rw [acc_eq_acct]; exact hw) hst
      have he3 := settle_warmup_to_capital_eq hst
      have hfr : BFr E E3 := by
        rw [he3]; exact (bfr_settleLoss E idx).trans (bfr_warmupConvert _ idx)
      have habs : (acct E3 idx).pnl.natAbs ≤ (acct E idx).pnl.natAbs := by
        by_cases hneg : (acct E idx).pnl < 0
        · have h0 := (settleLossCore_negative E idx hsz (by rw [acc_eq_acct]; exact hmin)
            (by rw [acc_eq_acct]; exact hneg)).1
          have hid : warmupConvertCore (settleLossCore E idx) idx = settleLossCore E idx := by
            unfold warmupConvertCore; dsimp only; rw [if_neg (by omega)]
          rw [he3, hid, ← acc_eq_acct, h0]
          simp
        · have hid := (settleLossCore_nonneg_keeps hsz).2.2.2 (by rw [acc_eq_acct]; omega)
          have hle := TradeInv.warmupConvertCore_pnl_le E idx (by rw [acc_eq_acct]; omega)
            (by rw [acc_eq_acct]; exact hw)
          rw [he3, hid]
          rw [acc_eq_acct, acc_eq_acct] at hle
          omega
      exact budget_frame (idx := idx) h hfr
        (fun j hj => by
          have := hk.2.2.1 j hj
          rw [acc_eq_acct, acc_eq_acct] at this
          rw [this])
        habs

/-- `CanonInv` and the budget give the crank's room predicate `CrankRoom`. -/
theorem room_of_budget {M B o : Nat} {e : RiskEngine} (hinv : CanonInv M e)
    (h : CrankBudget M B o e) : CrankRoom M e :=
  ⟨by have := budget_room hinv h; unfold FS.PnlPosRoom; omega, fun i hi => (h.2 i hi).1⟩

/-- **The visit's settlement prefix keeps `CanonInv ∧ CrankBudget` from every state satisfying
    it**: funding (`touch_account`, its `Err` ignored, `colada.rs:1785`) followed by the crank's
    warmup settlement (`colada.rs:1786`). No room is assumed: the budget gives it. -/
theorem prefix_budget {M B o idx : Nat} {E1 E2 : RiskEngine} (hinv : CanonInv M E1)
    (h : CrankBudget M B o E1) (h2 : E2 = E1 ∨ Percolator.touch_account M E1 idx = .ok E2) :
    CanonInv M (KeeperLocal.settle_warmup_to_capital_for_crank M E2 idx) ∧
      CrankBudget M B o (KeeperLocal.settle_warmup_to_capital_for_crank M E2 idx) := by
  have hvi : VI M E1 := ⟨hinv, room_of_budget hinv h⟩
  have hroom : is_used M E1 idx = true → VisitRoom M idx E1 := by
    intro hu
    obtain ⟨-, -, -, hb⟩ := h.2 idx hu
    have hB := lt_of_budget h.1 (is_used_lt hu)
    refine ⟨⟨by unfold I128_MIN; omega, by omega⟩, fun E2 ht => ?_⟩
    have hb2 := budget_touch hinv h ht
    have hu2 : is_used M E2 idx = true := by
      have hfl : Local.touch_account M E1 idx = .ok E2 := by
        rw [← FS.keeper_touch_account_eq]; exact ht
      obtain ⟨-, e1, hw, rfl⟩ := FS.touch_account_shape hfl
      rcases hw with rfl | ⟨p, -, rfl⟩
      · exact hu
      · exact hu
    obtain ⟨-, -, -, hb2'⟩ := hb2.2 idx hu2
    have hok : FS.PnlOk E1 idx (acct E2 idx).pnl :=
      ⟨by unfold FS.ReserveOk; rw [(h.2 idx hu).1]; exact Nat.zero_le _,
       by unfold I128_MIN; omega⟩
    have hc2 := (FS.keeper_touch_account_canon hinv (room_of_budget hinv h).1 ht hok).1
    exact ⟨by have := budget_room hc2 hb2; unfold FS.PnlPosRoom; omega, by unfold I128_MIN; omega⟩
  have hv := prefix_VI hvi hroom h2
  refine ⟨hv.1, ?_⟩
  rcases h2 with rfl | ht
  · exact budget_warmup hinv h
  · have hb2 := budget_touch hinv h ht
    have hok : ∀ hu : is_used M E1 idx = true, FS.PnlOk E1 idx (acct E2 idx).pnl := by
      intro hu
      obtain ⟨-, hT⟩ := hroom hu
      exact ⟨by unfold FS.ReserveOk; rw [(h.2 idx hu).1]; exact Nat.zero_le _, (hT E2 ht).2⟩
    have hu : is_used M E1 idx = true := by
      have hfl : Local.touch_account M E1 idx = .ok E2 := by
        rw [← FS.keeper_touch_account_eq]; exact ht
      exact (FS.touch_account_shape hfl).1
    have hc2 := (FS.keeper_touch_account_canon hinv (room_of_budget hinv h).1 ht (hok hu)).1
    exact budget_warmup hc2 hb2

end ColadaEngine.Percolator.FQ2
