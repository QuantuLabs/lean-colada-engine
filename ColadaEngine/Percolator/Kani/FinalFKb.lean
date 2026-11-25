/-
  Harness 72 (`crank_bounds_respected`, kani.rs:3614), frame step: a visit of the keeper-crank
  loop never writes `sweep_start_idx`, in any outcome.
-/
import ColadaEngine.Percolator.Proofs.CrankNP3

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFK

set_option autoImplicit false

theorem s_set_slot (e e' : RiskEngine) (now : Nat) (h : set_current_slot_monotonic e now = .ok e') :
    e'.sweep_start_idx = e.sweep_start_idx := by
  unfold set_current_slot_monotonic at h; vpure

theorem s_accrue (e e' : RiskEngine) (now o : Nat) (h : accrue_funding e now o = .ok e') :
    e'.sweep_start_idx = e.sweep_start_idx := by
  unfold accrue_funding at h; dsimp only at h; vpure

theorem s_rate (e e' : RiskEngine) (r : Int) (h : set_funding_rate_for_next_interval e r = .ok e') :
    e'.sweep_start_idx = e.sweep_start_idx := by
  unfold set_funding_rate_for_next_interval at h; vpure

theorem s_touch (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : touch_account M e idx = .ok e') :
    e'.sweep_start_idx = e.sweep_start_idx := by
  unfold touch_account at h
  split at h
  · cases h
  · unfold settle_account_funding at h
    simp only at h
    cases hs : i128_checked_sub e.funding_index_qpb_e6 (acct e idx).funding_index with
    | none => simp only [hs] at h; cases h
    | some delta_f =>
      simp only [hs] at h
      by_cases hc : delta_f ≠ 0 ∧ (acct e idx).position_size ≠ 0
      · rw [if_pos hc] at h
        cases hp : funding_payment (acct e idx).position_size delta_f with
        | none => simp only [hp] at h; cases h
        | some payment =>
          cases hq : i128_checked_sub (acct e idx).pnl payment with
          | none => simp only [hp, hq] at h; cases h
          | some new_pnl => simp only [hp, hq] at h; cases h; rfl
      · rw [if_neg hc] at h
        simp only at h; cases h; rfl

theorem s_mark (M : Nat) (e e' : RiskEngine) (idx o : Nat) (h : settle_mark_to_oracle M e idx o = .ok e') :
    e'.sweep_start_idx = e.sweep_start_idx := by
  unfold settle_mark_to_oracle at h; (try dsimp only at h); vpure

theorem s_mark_be (M : Nat) (e e' : RiskEngine) (idx o : Nat)
    (h : settle_mark_to_oracle_best_effort M e idx o = .ok e') : e'.sweep_start_idx = e.sweep_start_idx := by
  unfold settle_mark_to_oracle_best_effort at h; (try dsimp only at h); vpure

theorem s_slope (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : update_warmup_slope M e idx = .ok e') :
    e'.sweep_start_idx = e.sweep_start_idx := by
  unfold update_warmup_slope at h; (try dsimp only at h); vpure

theorem s_setAcct (e : RiskEngine) (i : Nat) (a : Account) : (setAcct e i a).sweep_start_idx = e.sweep_start_idx := rfl
theorem s_set_capital (e : RiskEngine) (i c : Nat) : (set_capital e i c).sweep_start_idx = e.sweep_start_idx := rfl
theorem s_set_pnl (e : RiskEngine) (i : Nat) (x : Int) : (set_pnl e i x).sweep_start_idx = e.sweep_start_idx := rfl

theorem s_charge_maint (e : RiskEngine) (idx now dt : Nat) :
    (charge_maintenance e idx now dt).1.sweep_start_idx = e.sweep_start_idx := by
  unfold charge_maintenance; dsimp only; split <;> rfl

theorem s_best_effort (M : Nat) (e e' : RiskEngine) (idx now p : Nat)
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', p)) :
    e'.sweep_start_idx = e.sweep_start_idx := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with h; cases h; rfl
    · injection h with h
      have h1 := congrArg Prod.fst h
      simp only at h1
      rw [← h1]; exact s_charge_maint e idx now _

theorem s_pay_fee (e : RiskEngine) (idx : Nat) :
    (pay_fee_debt_from_capital e idx).sweep_start_idx = e.sweep_start_idx := by
  unfold pay_fee_debt_from_capital; dsimp only; split
  · split <;> rfl
  · rfl

theorem s_warmLoss (e : RiskEngine) (idx : Nat) : (warmLoss e idx).sweep_start_idx = e.sweep_start_idx := by
  unfold warmLoss; dsimp only; split
  · split <;> (try split) <;> rfl
  · rfl

theorem s_warmup (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : settle_warmup_to_capital M e idx = .ok e') :
    e'.sweep_start_idx = e.sweep_start_idx := by
  rw [settle_warmup_split] at h
  split at h
  · cases h
  · rw [← s_warmLoss e idx]
    generalize warmLoss e idx = E at h
    unfold warmProfit at h
    by_cases hpos : (acct E idx).pnl > 0
    · rw [if_pos hpos] at h
      injection h with h; subst h
      dsimp only
      split
      · split <;> (rw [s_setAcct, s_setAcct, s_pay_fee, s_set_capital, s_set_pnl])
      · rfl
    · rw [if_neg hpos] at h
      injection h with h; subst h; rfl

theorem s_warmup_crank (M : Nat) (e : RiskEngine) (idx : Nat) :
    (settle_warmup_to_capital_for_crank M e idx).sweep_start_idx = e.sweep_start_idx := by
  unfold settle_warmup_to_capital_for_crank
  split
  · rename_i e' heq; exact s_warmup M e e' idx heq
  · rfl

set_option hygiene false in
/-- Walk an engine method: `sweep_start_idx` keeps its value in every outcome. -/
macro "ks_step" : tactic => `(tactic| first
  | (with_reducible refine AllPost_throw_bind _ _ _ _ (by assumption))
  | (with_reducible refine AllPost_pure _ _ _ (by assumption))
  | (with_reducible show AllPost (throwR _) _ _
     intro r e' hx; cases hx; assumption)
  | (with_reducible refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine AllPost_get_bind _ _ _ ?_)
  | (with_reducible refine AllPost_set_bind_Q _ _ _ _ ?_ (fun _ => ?_)
     assumption)
  | (with_reducible refine AllPost_set _ _ _ ?_
     assumption)
  | (with_reducible refine AllPost_modify_bind_Q _ _ _ _ ?_ (fun _ => ?_)
     first
      | assumption
      | (rw [s_warmup_crank]; assumption)
      | (rw [s_pay_fee]; assumption))
  | (with_reducible refine AllPost_modify _ _ _ ?_
     assumption)
  | (with_reducible refine AllPost_liftStep_bind _ _ _ _ (by assumption) (fun e1 h1 => ?_)
     first
      | have := (s_set_slot _ _ _ h1).trans (by assumption)
      | have := (s_accrue _ _ _ _ h1).trans (by assumption)
      | have := (s_rate _ _ _ h1).trans (by assumption)
      | have := (s_touch _ _ _ _ h1).trans (by assumption)
      | have := (s_mark _ _ _ _ _ h1).trans (by assumption)
      | have := (s_mark_be _ _ _ _ _ h1).trans (by assumption)
      | have := (s_slope _ _ _ _ h1).trans (by assumption)
      | have := (s_warmup _ _ _ _ h1).trans (by assumption))
  | (with_reducible refine AllPost_someOr_bind _ _ _ _ _ (by assumption) (fun _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_strict _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_usedWord _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_tryR_bind _ _ _ _ ?_ (fun _ _ _ => ?_)
     first
      | with_reducible exact fee_S _ _ _ _ _ (by assumption)
      | with_reducible exact touch_liq_S _ _ _ _ _ _ (by assumption)
      | with_reducible exact touch_force_S _ _ _ _ _ _ (by assumption)
      | with_reducible exact close_core_S _ _ _ _ _ (by assumption)
      | with_reducible exact slice_core_S _ _ _ _ _ _ (by assumption)
      | with_reducible exact liquidate_S _ _ _ _ _ _ (by assumption)
      | with_reducible exact AllPost_liftStep _ _ _ (by assumption) (fun e1 h1 => (s_touch _ _ _ _ h1).trans (by assumption)))
  | (with_reducible refine AllPost_bind_post _ _ _ _ ?_ (fun _ _ _ => ?_)
     first
      | with_reducible exact fee_S _ _ _ _ _ (by assumption)
      | with_reducible exact touch_liq_S _ _ _ _ _ _ (by assumption)
      | with_reducible exact touch_force_S _ _ _ _ _ _ (by assumption)
      | with_reducible exact close_core_S _ _ _ _ _ (by assumption)
      | with_reducible exact slice_core_S _ _ _ _ _ _ (by assumption)
      | with_reducible exact charge_fee_S _ _ _ _ _ _ (by assumption)
      | with_reducible exact liquidate_S _ _ _ _ _ _ (by assumption)
      | with_reducible exact AllPost_pure _ _ _ (by assumption))
  | with_reducible exact fee_S _ _ _ _ _ (by assumption)
  | with_reducible exact close_core_S _ _ _ _ _ (by assumption)
  | split)

theorem fee_S (M idx now S : Nat) (E : RiskEngine) (h : E.sweep_start_idx = S) :
    AllPost (fee_best_effortM M idx now) E (fun e' => e'.sweep_start_idx = S) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i r e' paid heq
    exact AllPost_set _ _ _ ((s_best_effort M E e' idx now paid heq).trans h)
  · intro r e' hx; cases hx; exact h

theorem touch_liq_S (M idx now o S : Nat) (E : RiskEngine) (h : E.sweep_start_idx = S) :
    AllPost (touch_account_for_liquidation M idx now o) E (fun e' => e'.sweep_start_idx = S) := by
  unfold touch_account_for_liquidation
  simp only
  repeat' ks_step

theorem touch_force_S (M idx now o S : Nat) (E : RiskEngine) (h : E.sweep_start_idx = S) :
    AllPost (touch_account_for_force_realize M idx now o) E (fun e' => e'.sweep_start_idx = S) := by
  unfold touch_account_for_force_realize
  repeat' ks_step

theorem close_core_S (M idx o S : Nat) (E : RiskEngine) (h : E.sweep_start_idx = S) :
    AllPost (oracle_close_position_core M idx o) E (fun e' => e'.sweep_start_idx = S) := by
  unfold oracle_close_position_core
  simp only
  repeat' ks_step

theorem slice_core_S (M idx o c S : Nat) (E : RiskEngine) (h : E.sweep_start_idx = S) :
    AllPost (oracle_close_position_slice_core M idx o c) E (fun e' => e'.sweep_start_idx = S) := by
  unfold oracle_close_position_slice_core
  simp only
  repeat' ks_step

theorem charge_fee_S (idx t o paid S : Nat) (E : RiskEngine) (h : E.sweep_start_idx = S) :
    AllPost (charge_liquidation_fee_delta idx t o paid) E (fun e' => e'.sweep_start_idx = S) := by
  unfold charge_liquidation_fee_delta
  simp only
  repeat' ks_step

/-- `liquidate_at_oracle` (`colada.rs:2242`) never writes `sweep_start_idx`, in any outcome. -/
theorem liquidate_S (M idx now o S : Nat) (E : RiskEngine) (h : E.sweep_start_idx = S) :
    AllPost (liquidate_at_oracle M idx now o) E (fun e' => e'.sweep_start_idx = S) := by
  unfold liquidate_at_oracle
  simp only
  repeat' ks_step

set_option maxHeartbeats 2000000 in
/-- **Harness 72, frame step.** One visit of an occupied slot (`colada.rs:1773–1858`: fee,
    funding, warmup, liquidation or dust/force-realize close, LP maximum) never writes the
    sweep's starting slot, whatever its outcome: only `keeper_crank` itself moves the point at
    which a full sweep is declared complete, so no account can make the crank skip or repeat a
    sweep. No precondition. -/
theorem crank_visit_S (M idx now o : Nat) (fra : Bool) (s : CrankLoop) (S : Nat) (E : RiskEngine)
    (h : E.sweep_start_idx = S) :
    AllPost (crank_visit M idx now o fra s) E (fun e' => e'.sweep_start_idx = S) := by
  simp only [crank_visit]
  repeat' ks_step

end KaniFK

end ColadaEngine.Percolator
