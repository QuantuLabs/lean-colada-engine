/-
  Harness 56 (`proof_keeper_crank_charges_elapsed_slots_without_forgiveness`, kani.rs:2699),
  frame step: a crank visit of a flat account already charged up to the current slot, with no
  fee debt, moves no insurance.
-/
import ColadaEngine.Percolator.Kani.FinalFKb
import ColadaEngine.Percolator.Proofs.Accounts

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFK

set_option autoImplicit false

/-- The position and the fee-credit balance of slot `i`. -/
def PF (e : RiskEngine) (i : Nat) : Int × Int :=
  ((KeeperLocal.acct e i).position_size, (KeeperLocal.acct e i).fee_credits)

theorem acct_setAcct_eq (e : RiskEngine) (i : Nat) (a : Account) :
    KeeperLocal.acct (KeeperLocal.setAcct e i a) i = if i < e.accounts.size then a else KeeperLocal.acct e i := by
  unfold KeeperLocal.acct KeeperLocal.setAcct
  split
  · rename_i hi; simp [Array.setIfInBounds, hi]
  · rename_i hi; simp [Array.setIfInBounds, hi]

theorem PF_setAcct (e : RiskEngine) (i : Nat) (a : Account)
    (h : (a.position_size, a.fee_credits) = PF e i) : PF (KeeperLocal.setAcct e i a) i = PF e i := by
  unfold PF; rw [acct_setAcct_eq]
  split
  · exact h
  · rfl

theorem PF_set_pnl (e : RiskEngine) (i : Nat) (p : Int) : PF (KeeperLocal.set_pnl e i p) i = PF e i := by
  unfold KeeperLocal.set_pnl; exact PF_setAcct _ _ _ rfl

theorem PF_set_capital (e : RiskEngine) (i c : Nat) : PF (KeeperLocal.set_capital e i c) i = PF e i := by
  unfold KeeperLocal.set_capital; exact PF_setAcct _ _ _ rfl

theorem PF_warmLoss (e : RiskEngine) (i : Nat) :
    PF (warmLoss e i) i = PF e i ∧
      (warmLoss e i).insurance_fund.balance = e.insurance_fund.balance := by
  unfold warmLoss; dsimp only
  repeat' split
  all_goals refine ⟨?_, rfl⟩
  all_goals (try simp only [PF_set_pnl, PF_set_capital])

theorem ins_setAcct (e : RiskEngine) (i : Nat) (a : Account) :
    (KeeperLocal.setAcct e i a).insurance_fund.balance = e.insurance_fund.balance := rfl
theorem ins_set_pnl (e : RiskEngine) (i : Nat) (p : Int) :
    (KeeperLocal.set_pnl e i p).insurance_fund.balance = e.insurance_fund.balance := rfl
theorem ins_set_capital (e : RiskEngine) (i c : Nat) :
    (KeeperLocal.set_capital e i c).insurance_fund.balance = e.insurance_fund.balance := rfl

theorem pay_fee_noop (e : RiskEngine) (i : Nat) (h : 0 ≤ (PF e i).2) :
    KeeperLocal.pay_fee_debt_from_capital e i = e := by
  unfold KeeperLocal.pay_fee_debt_from_capital
  rw [if_neg (by unfold PF at h; dsimp only at h; omega)]

theorem PF_warmProfit (e e' : RiskEngine) (i : Nat) (hfc : 0 ≤ (PF e i).2)
    (h : warmProfit e i = .ok e') :
    PF e' i = PF e i ∧ e'.insurance_fund.balance = e.insurance_fund.balance := by
  unfold warmProfit at h; dsimp only at h
  split at h
  · injection h with h; subst h
    refine ⟨?_, ?_⟩
    · refine (PF_setAcct _ _ _ ?_).trans ?_
      · rfl
      refine (PF_setAcct _ _ _ ?_).trans ?_
      · rfl
      split
      · split <;>
        rw [pay_fee_noop _ _ (by rw [PF_set_capital, PF_set_pnl]; exact hfc), PF_set_capital, PF_set_pnl]
      · rfl
    · rw [ins_setAcct, ins_setAcct]
      split
      · split <;>
        rw [pay_fee_noop _ _ (by rw [PF_set_capital, PF_set_pnl]; exact hfc), ins_set_capital, ins_set_pnl]
      · rfl
  · injection h with h; subst h; exact ⟨rfl, rfl⟩

/-- The visited account is flat, owes no fee, and insurance is `I`. -/
def Q56 (idx I : Nat) (e : RiskEngine) : Prop :=
  e.insurance_fund.balance = I ∧ (PF e idx).1 = 0 ∧ 0 ≤ (PF e idx).2

theorem Q56_warm (M idx I : Nat) (e : RiskEngine) (h : Q56 idx I e) :
    Q56 idx I (KeeperLocal.settle_warmup_to_capital_for_crank M e idx) := by
  unfold KeeperLocal.settle_warmup_to_capital_for_crank
  split
  · rename_i e' heq
    rw [settle_warmup_split] at heq
    split at heq
    · cases heq
    · have h1 := PF_warmLoss e idx
      have h2 := PF_warmProfit _ _ idx (by rw [h1.1]; exact h.2.2) heq
      refine ⟨by rw [h2.2, h1.2]; exact h.1, by rw [h2.1, h1.1]; exact h.2.1, by rw [h2.1, h1.1]; exact h.2.2⟩
  · exact h

theorem Q56_touch (M idx I : Nat) (e e1 : RiskEngine) (h : Q56 idx I e)
    (ht : touch_account M e idx = .ok e1) : Q56 idx I e1 := by
  have key : PF e1 idx = PF e idx ∧ e1.insurance_fund.balance = e.insurance_fund.balance := by
    unfold touch_account at ht
    split at ht
    · cases ht
    · unfold settle_account_funding at ht
      simp only at ht
      cases hs : i128_checked_sub e.funding_index_qpb_e6 (KeeperLocal.acct e idx).funding_index with
      | none => simp only [hs] at ht; cases ht
      | some delta_f =>
        simp only [hs] at ht
        by_cases hc : delta_f ≠ 0 ∧ (KeeperLocal.acct e idx).position_size ≠ 0
        · rw [if_pos hc] at ht
          cases hp : funding_payment (KeeperLocal.acct e idx).position_size delta_f with
          | none => simp only [hp] at ht; cases ht
          | some payment =>
            cases hq : i128_checked_sub (KeeperLocal.acct e idx).pnl payment with
            | none => simp only [hp, hq] at ht; cases ht
            | some new_pnl =>
              simp only [hp, hq] at ht; cases ht
              refine ⟨(PF_setAcct _ _ _ ?_).trans (PF_set_pnl _ _ _), rfl⟩; rfl
        · rw [if_neg hc] at ht
          simp only at ht; cases ht
          refine ⟨PF_setAcct _ _ _ ?_, rfl⟩; rfl
  exact ⟨by rw [key.2]; exact h.1, by rw [key.1]; exact h.2.1, by rw [key.1]; exact h.2.2⟩

/-- With the account charged up to `now`, the crank's best-effort fee step is a no-op. -/
theorem fee_noop56 (M idx now : Nat) (E : RiskEngine) (hl : (KeeperLocal.acct E idx).last_fee_slot = now) :
    AllPost (fee_best_effortM M idx now) E (fun e' => e' = E) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i r e' q heq
    unfold KeeperLocal.settle_maintenance_fee_best_effort_for_crank at heq
    split at heq
    · cases heq
    · dsimp only at heq
      rw [hl, if_pos (by unfold u64_sat_sub satU; simp)] at heq
      cases heq
      intro r2 e2 hx; rw [exec_set] at hx; cases hx; rfl
  · intro r2 e2 hx; cases hx; rfl

theorem AllPost_accountAt_acct {β : Type} (idx : Nat) (f : Account → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (he : Q E) (h : AllPost (f (KeeperLocal.acct E idx)) E Q) :
    AllPost (accountAt idx >>= f) E Q := by
  intro r e' hx
  unfold accountAt at hx
  rw [exec_bind, exec_bind, exec_get] at hx
  dsimp only at hx
  cases hg : E.accounts[idx]? with
  | none => rw [hg] at hx; cases hx; exact he
  | some a =>
    rw [hg] at hx
    have ha : a = KeeperLocal.acct E idx := by
      unfold KeeperLocal.acct; rw [Array.getD_eq_getD_getElem?, hg]; rfl
    rw [ha] at hx
    exact h r e' hx

theorem AllPost_of_eq {α : Type} (m : EngM α) (E : RiskEngine) (Q : RiskEngine → Prop)
    (h : AllPost m E (fun e' => e' = E)) (hQ : Q E) : AllPost m E Q :=
  fun r e' hx => by rw [h r e' hx]; exact hQ

theorem fee56 (M idx now : Nat) (E : RiskEngine) (Q : RiskEngine → Prop)
    (hl : (KeeperLocal.acct E idx).last_fee_slot = now) (hQ : Q E) :
    AllPost (fee_best_effortM M idx now) E Q :=
  AllPost_of_eq _ _ _ (fee_noop56 _ _ _ _ hl) hQ

theorem touch56 (M idx I : Nat) (E : RiskEngine) (hQ : Q56 idx I E) :
    AllPost (liftStep (fun e => touch_account M e idx)) E (Q56 idx I) :=
  AllPost_liftStep _ _ _ hQ (fun e1 h1 => Q56_touch _ _ _ _ _ hQ h1)

theorem flat_contra (idx I : Nat) (X : RiskEngine)
    (h : (KeeperLocal.acct X idx).position_size ≠ 0) (hQ : Q56 idx I X) : False := h hQ.2.1

set_option hygiene false in
macro "k56_step" : tactic => `(tactic| first
  | (exfalso; apply flat_contra <;> assumption)
  | (with_reducible refine AllPost_pure _ _ _ (by assumption))
  | (with_reducible refine AllPost_tryR_bind _ _ _ _ (fee56 _ _ _ _ _ hl (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_tryR_bind _ _ _ _ (touch56 _ _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_modify_bind_Q _ _ _ _ (Q56_warm _ _ _ _ (by assumption)) (fun _ => ?_))
  | (with_reducible refine AllPost_accountAt_acct _ _ _ _ (by assumption) ?_)
  | (with_reducible refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine AllPost_modify_bind_Q _ _ _ _ (by assumption) (fun _ => ?_))
  | (with_reducible refine AllPost_modify _ _ _ (by assumption))
  | split)

set_option maxHeartbeats 2000000 in
/-- **Harness 56, frame step.** A crank visit (`colada.rs:1773–1858`) of an account that is flat,
    owes no maintenance fee (fee credits ≥ 0) and was charged up to the current slot moves no
    insurance, whatever the oracle, the force-realize mode and the loop budgets: the fee step
    charges `0` slots, funding and warmup only move the account's PnL and capital, and no
    liquidation or close runs on a flat account. This is the step the harness's crank takes on
    its single account after charging it. -/
theorem crank_visit_ins (M idx now o : Nat) (fra : Bool) (s : CrankLoop) (I : Nat) (E : RiskEngine)
    (hQ : Q56 idx I E) (hl : (KeeperLocal.acct E idx).last_fee_slot = now) :
    AllPost (crank_visit M idx now o fra s) E (fun e' => e'.insurance_fund.balance = I) := by
  suffices h : AllPost (crank_visit M idx now o fra s) E (Q56 idx I) from
    fun r e' hx => (h r e' hx).1
  simp only [crank_visit]
  repeat' k56_step

end KaniFK

end ColadaEngine.Percolator
