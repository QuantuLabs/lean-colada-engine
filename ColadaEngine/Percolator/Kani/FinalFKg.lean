/-
  Harness 56 (`proof_keeper_crank_charges_elapsed_slots_without_forgiveness`, kani.rs:2699),
  loop step: a crank visit of a charged flat account keeps the occupancy bitmap, the clock and
  the account's fee slot, so the visit can repeat.
-/
import ColadaEngine.Percolator.Kani.FinalFKf

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFK

set_option autoImplicit false

/-- What a visit of the charged flat account keeps: no insurance moved, the account flat with no
    fee debt and charged up to `now`, the bitmap `U`, the clock at `now`. -/
def H56 (idx I now : Nat) (U : Array Nat) (e : RiskEngine) : Prop :=
  Q56 idx I e ∧ (KeeperLocal.acct e idx).last_fee_slot = now ∧ e.used = U ∧ e.current_slot = now

theorem LF_setAcct (e : RiskEngine) (i : Nat) (a : Account) (h : a.last_fee_slot = (KeeperLocal.acct e i).last_fee_slot) :
    (KeeperLocal.acct (KeeperLocal.setAcct e i a) i).last_fee_slot = (KeeperLocal.acct e i).last_fee_slot := by
  rw [acct_setAcct_eq]; split
  · exact h
  · rfl

theorem LF_set_pnl (e : RiskEngine) (i : Nat) (p : Int) :
    (KeeperLocal.acct (KeeperLocal.set_pnl e i p) i).last_fee_slot = (KeeperLocal.acct e i).last_fee_slot := by
  unfold KeeperLocal.set_pnl; exact LF_setAcct _ _ _ rfl

theorem LF_set_capital (e : RiskEngine) (i c : Nat) :
    (KeeperLocal.acct (KeeperLocal.set_capital e i c) i).last_fee_slot = (KeeperLocal.acct e i).last_fee_slot := by
  unfold KeeperLocal.set_capital; exact LF_setAcct _ _ _ rfl

/-- The bitmap, the clock and the account's fee slot: what the warmup halves never write. -/
def G (e : RiskEngine) (i : Nat) : Nat × Array Nat × Nat :=
  ((KeeperLocal.acct e i).last_fee_slot, e.used, e.current_slot)

theorem G_set_pnl (e : RiskEngine) (i : Nat) (p : Int) : G (KeeperLocal.set_pnl e i p) i = G e i := by
  unfold G; rw [LF_set_pnl]; rfl

theorem G_set_capital (e : RiskEngine) (i c : Nat) : G (KeeperLocal.set_capital e i c) i = G e i := by
  unfold G; rw [LF_set_capital]; rfl

theorem G_setAcct (e : RiskEngine) (i : Nat) (a : Account) (h : a.last_fee_slot = (KeeperLocal.acct e i).last_fee_slot) :
    G (KeeperLocal.setAcct e i a) i = G e i := by
  unfold G; rw [LF_setAcct _ _ _ h]; rfl

theorem G_warmLoss (e : RiskEngine) (i : Nat) : G (warmLoss e i) i = G e i := by
  unfold warmLoss; dsimp only
  repeat' split
  all_goals (try simp only [G_set_pnl, G_set_capital])

theorem G_warmProfit (e e' : RiskEngine) (i : Nat) (hfc : 0 ≤ (PF e i).2)
    (h : warmProfit e i = .ok e') : G e' i = G e i := by
  unfold warmProfit at h; dsimp only at h
  split at h
  · injection h with h; subst h
    refine (G_setAcct _ _ _ ?_).trans ?_
    · rfl
    refine (G_setAcct _ _ _ ?_).trans ?_
    · rfl
    split
    · split <;>
      rw [pay_fee_noop _ _ (by rw [PF_set_capital, PF_set_pnl]; exact hfc), G_set_capital, G_set_pnl]
    · rfl
  · injection h with h; subst h; rfl

theorem H56_warm (M idx I now : Nat) (U : Array Nat) (e : RiskEngine) (h : H56 idx I now U e) :
    H56 idx I now U (KeeperLocal.settle_warmup_to_capital_for_crank M e idx) := by
  refine ⟨Q56_warm M idx I e h.1, ?_⟩
  have hg : G (KeeperLocal.settle_warmup_to_capital_for_crank M e idx) idx = G e idx := by
    unfold KeeperLocal.settle_warmup_to_capital_for_crank
    split
    · rename_i e' heq
      rw [settle_warmup_split] at heq
      split at heq
      · cases heq
      · rw [G_warmProfit _ _ idx (by rw [(PF_warmLoss e idx).1]; exact h.1.2.2) heq, G_warmLoss]
    · rfl
  unfold G at hg
  simp only [Prod.mk.injEq] at hg
  exact ⟨hg.1.trans h.2.1, hg.2.1.trans h.2.2.1, hg.2.2.trans h.2.2.2⟩

theorem H56_touch (M idx I now : Nat) (U : Array Nat) (e e1 : RiskEngine) (h : H56 idx I now U e)
    (ht : touch_account M e idx = .ok e1) : H56 idx I now U e1 := by
  refine ⟨Q56_touch M idx I e e1 h.1 ht, ?_⟩
  have key : G e1 idx = G e idx := by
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
              refine (G_setAcct _ _ _ ?_).trans (G_set_pnl _ _ _); rfl
        · rw [if_neg hc] at ht
          simp only at ht; cases ht
          refine G_setAcct _ _ _ ?_; rfl
  unfold G at key
  simp only [Prod.mk.injEq] at key
  exact ⟨key.1.trans h.2.1, key.2.1.trans h.2.2.1, key.2.2.trans h.2.2.2⟩

theorem fee56H (M idx now I : Nat) (U : Array Nat) (E : RiskEngine) (hE : H56 idx I now U E) :
    AllPost (fee_best_effortM M idx now) E (H56 idx I now U) :=
  AllPost_of_eq _ _ _ (fee_noop56 _ _ _ _ hE.2.1) hE

theorem touch56H (M idx I now : Nat) (U : Array Nat) (E : RiskEngine) (hE : H56 idx I now U E) :
    AllPost (liftStep (fun e => touch_account M e idx)) E (H56 idx I now U) :=
  AllPost_liftStep _ _ _ hE (fun e1 h1 => H56_touch _ _ _ _ _ _ _ hE h1)

theorem flat_contraH (idx I now : Nat) (U : Array Nat) (X : RiskEngine)
    (h : (KeeperLocal.acct X idx).position_size ≠ 0) (hQ : H56 idx I now U X) : False := h hQ.1.2.1

theorem AllPost_accountAt_accH {β : Type} (idx : Nat) (f : Account → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (he : Q E) (h : AllPost (f (KeeperLocal.acct E idx)) E Q) :
    AllPost (accountAt idx >>= f) E Q := AllPost_accountAt_acct idx f E Q he h

set_option hygiene false in
macro "k56h_step" : tactic => `(tactic| first
  | (exfalso; apply flat_contraH <;> assumption)
  | (with_reducible refine AllPost_pure _ _ _ (by assumption))
  | (with_reducible refine AllPost_tryR_bind _ _ _ _ (fee56H _ _ _ _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_tryR_bind _ _ _ _ (touch56H _ _ _ _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_modify_bind_Q _ _ _ _ (H56_warm _ _ _ _ _ _ (by assumption)) (fun _ => ?_))
  | (with_reducible refine AllPost_accountAt_accH _ _ _ _ (by assumption) ?_)
  | (with_reducible refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine AllPost_modify_bind_Q _ _ _ _ (by assumption) (fun _ => ?_))
  | (with_reducible refine AllPost_modify _ _ _ (by assumption))
  | split)

set_option maxHeartbeats 2000000 in
/-- A crank visit of the charged flat account (`colada.rs:1773–1858`) keeps everything `H56`
    tracks: no insurance moved, the account still flat, debt-free and charged up to `now`, the
    occupancy bitmap and the clock unchanged. -/
theorem crank_visit_H56 (M idx now o : Nat) (fra : Bool) (s : CrankLoop) (I : Nat) (U : Array Nat)
    (E : RiskEngine) (hE : H56 idx I now U E) :
    AllPost (crank_visit M idx now o fra s) E (H56 idx I now U) := by
  simp only [crank_visit]
  repeat' k56h_step

end KaniFK

end ColadaEngine.Percolator
