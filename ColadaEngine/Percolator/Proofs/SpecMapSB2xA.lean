/-
  §7 of `percolator/spec.md` (funding rate changes, Fund.9, Fund.10, Crank.3) on the executable
  `keeper_crank` (`Percolator/Crank.lean`, `colada.rs:1703`): the crank charges the interval
  that just ended at the rate stored before the call, then stores the caller's rate; nothing
  else in the crank reads the stored rate or moves the global funding index. The clause map is
  `docs/SPEC_MAP_SB.md`.
-/
import ColadaEngine.Percolator.Proofs.Keeper

namespace ColadaEngine.Percolator.SB2x
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal
set_option autoImplicit false

/-- The global funding state: the stored rate for the next interval, the global funding index
    and the slot of the last accrual. -/
abbrev FR (e : RiskEngine) : Int × Int × Nat :=
  (e.funding_rate_bps_per_slot_last, e.funding_index_qpb_e6, e.last_funding_slot)

theorem f_set_slot (e e' : RiskEngine) (now : Nat) (h : set_current_slot_monotonic e now = .ok e') :
    FR e' = FR e := by unfold set_current_slot_monotonic at h; vpure

theorem f_touch (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : touch_account M e idx = .ok e') :
    FR e' = FR e := by
  unfold touch_account settle_account_funding at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i e2 heq
        injection h with h; subst h
        show FR e2 = FR e
        split at heq
        · split at heq
          · cases heq
          · split at heq
            · cases heq
            · injection heq with heq; subst heq; rfl
        · injection heq with heq; subst heq; rfl

theorem f_mark (M : Nat) (e e' : RiskEngine) (idx o : Nat) (h : settle_mark_to_oracle M e idx o = .ok e') :
    FR e' = FR e := by unfold settle_mark_to_oracle at h; vpure

theorem f_slope (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : update_warmup_slope M e idx = .ok e') :
    FR e' = FR e := by unfold update_warmup_slope at h; vpure

theorem f_mark_be (M : Nat) (e e' : RiskEngine) (idx o : Nat)
    (h : settle_mark_to_oracle_best_effort M e idx o = .ok e') : FR e' = FR e := by
  unfold settle_mark_to_oracle_best_effort at h; vpure

theorem f_pay_fee (e : RiskEngine) (idx : Nat) : FR (pay_fee_debt_from_capital e idx) = FR e := by
  unfold pay_fee_debt_from_capital; dsimp only; split
  · split <;> rfl
  · rfl

theorem f_warmLoss (e : RiskEngine) (idx : Nat) : FR (warmLoss e idx) = FR e := by
  unfold warmLoss; dsimp only; split
  · split <;> (try split) <;> rfl
  · rfl

theorem FR_setAcct (e : RiskEngine) (i : Nat) (a : Account) : FR (setAcct e i a) = FR e := rfl

theorem f_warmup (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : settle_warmup_to_capital M e idx = .ok e') :
    FR e' = FR e := by
  rw [settle_warmup_split] at h
  split at h
  · cases h
  · rw [← f_warmLoss e idx]
    generalize warmLoss e idx = E at h
    unfold warmProfit at h
    by_cases hpos : (acct E idx).pnl > 0
    · rw [if_pos hpos] at h
      injection h with h; subst h
      dsimp only
      rw [FR_setAcct, FR_setAcct]
      split
      · split <;> (rw [f_pay_fee]; rfl)
      · rfl
    · rw [if_neg hpos] at h
      injection h with h; subst h; rfl

theorem f_charge_maint (e : RiskEngine) (idx now dt : Nat) :
    FR (charge_maintenance e idx now dt).1 = FR e := by
  unfold charge_maintenance; dsimp only; split <;> rfl

theorem f_best_effort (M : Nat) (e e' : RiskEngine) (idx now p : Nat)
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', p)) : FR e' = FR e := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with h; cases h; rfl
    · injection h with h
      have h1 := congrArg Prod.fst h
      simp only at h1
      rw [← h1]; exact f_charge_maint e idx now _

theorem f_warmup_crank (M : Nat) (e : RiskEngine) (idx : Nat) :
    FR (settle_warmup_to_capital_for_crank M e idx) = FR e := by
  unfold settle_warmup_to_capital_for_crank
  split
  · rename_i e' heq; exact f_warmup M e e' idx heq
  · rfl

theorem f_foldl_free (l : List Nat) : ∀ e : RiskEngine, FR (l.foldl free_slot e) = FR e := by
  induction l with
  | nil => intro e; rfl
  | cons i rest ih => intro e; rw [List.foldl_cons, ih]; rfl

theorem f_fee (M idx now : Nat) (V : Int × Int × Nat) (E : RiskEngine) (h : FR E = V) :
    AllPost (fee_best_effortM M idx now) E (fun e' => FR e' = V) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i r e' paid heq
    exact AllPost_set _ _ _ ((f_best_effort M E e' idx now paid heq).trans h)
  · intro r e' hx; cases hx; exact h

set_option hygiene false in
macro "kf_step" : tactic => `(tactic| first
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
      | (rw [f_warmup_crank]; assumption)
      | (rw [f_pay_fee]; assumption)
      | (rw [f_foldl_free]; assumption))
  | (with_reducible refine AllPost_liftStep_bind _ _ _ _ (by assumption) (fun e1 h1 => ?_)
     first
      | have := (f_set_slot _ _ _ h1).trans (by assumption)
      | have := (f_touch _ _ _ _ h1).trans (by assumption)
      | have := (f_mark _ _ _ _ _ h1).trans (by assumption)
      | have := (f_mark_be _ _ _ _ _ h1).trans (by assumption)
      | have := (f_slope _ _ _ _ h1).trans (by assumption)
      | have := (f_warmup _ _ _ _ h1).trans (by assumption))
  | (with_reducible refine AllPost_someOr_bind _ _ _ _ _ (by assumption) (fun _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_strict _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_usedWord _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_tryR_bind _ _ _ _ ?_ (fun _ _ _ => ?_)
     first
      | with_reducible exact f_fee _ _ _ _ _ (by assumption)
      | with_reducible exact f_touch_liq _ _ _ _ _ _ (by assumption)
      | with_reducible exact f_touch_force _ _ _ _ _ _ (by assumption)
      | with_reducible exact f_close_core _ _ _ _ _ (by assumption)
      | with_reducible exact f_slice_core _ _ _ _ _ _ (by assumption)
      | with_reducible exact f_liquidate _ _ _ _ _ _ (by assumption)
      | with_reducible exact AllPost_liftStep _ _ _ (by assumption) (fun e1 h1 => (f_touch _ _ _ _ h1).trans (by assumption)))
  | (with_reducible refine AllPost_bind_post _ _ _ _ ?_ (fun _ _ _ => ?_)
     first
      | with_reducible exact f_fee _ _ _ _ _ (by assumption)
      | with_reducible exact f_touch_liq _ _ _ _ _ _ (by assumption)
      | with_reducible exact f_touch_force _ _ _ _ _ _ (by assumption)
      | with_reducible exact f_close_core _ _ _ _ _ (by assumption)
      | with_reducible exact f_slice_core _ _ _ _ _ _ (by assumption)
      | with_reducible exact f_charge_fee _ _ _ _ _ _ (by assumption)
      | with_reducible exact f_liquidate _ _ _ _ _ _ (by assumption)
      | with_reducible exact f_crank_visit _ _ _ _ _ _ _ _ (by assumption)
      | with_reducible exact f_crank_loop _ _ _ _ _ _ _ _ (by assumption)
      | with_reducible exact f_gc _ _ _ (by assumption)
      | with_reducible exact f_gc_scan _ _ _ _ _ _ (by assumption)
      | with_reducible exact AllPost_pure _ _ _ (by assumption))
  | with_reducible exact f_fee _ _ _ _ _ (by assumption)
  | with_reducible exact f_close_core _ _ _ _ _ (by assumption)
  | with_reducible exact f_crank_loop _ _ _ _ _ _ _ _ (by assumption)
  | with_reducible exact f_gc_scan _ _ _ _ _ _ (by assumption)
  | split)

theorem f_touch_liq (M idx now o : Nat) (V : Int × Int × Nat) (E : RiskEngine) (h : FR E = V) :
    AllPost (touch_account_for_liquidation M idx now o) E (fun e' => FR e' = V) := by
  unfold touch_account_for_liquidation
  simp only
  repeat' kf_step

theorem f_touch_force (M idx now o : Nat) (V : Int × Int × Nat) (E : RiskEngine) (h : FR E = V) :
    AllPost (touch_account_for_force_realize M idx now o) E (fun e' => FR e' = V) := by
  unfold touch_account_for_force_realize
  repeat' kf_step

theorem f_close_core (M idx o : Nat) (V : Int × Int × Nat) (E : RiskEngine) (h : FR E = V) :
    AllPost (oracle_close_position_core M idx o) E (fun e' => FR e' = V) := by
  unfold oracle_close_position_core
  simp only
  repeat' kf_step

theorem f_slice_core (M idx o c : Nat) (V : Int × Int × Nat) (E : RiskEngine) (h : FR E = V) :
    AllPost (oracle_close_position_slice_core M idx o c) E (fun e' => FR e' = V) := by
  unfold oracle_close_position_slice_core
  simp only
  repeat' kf_step

theorem f_charge_fee (idx t o paid : Nat) (V : Int × Int × Nat) (E : RiskEngine) (h : FR E = V) :
    AllPost (charge_liquidation_fee_delta idx t o paid) E (fun e' => FR e' = V) := by
  unfold charge_liquidation_fee_delta
  simp only
  repeat' kf_step

theorem f_liquidate (M idx now o : Nat) (V : Int × Int × Nat) (E : RiskEngine) (h : FR E = V) :
    AllPost (liquidate_at_oracle M idx now o) E (fun e' => FR e' = V) := by
  unfold liquidate_at_oracle
  simp only
  repeat' kf_step

theorem f_crank_visit (M idx now o : Nat) (fra : Bool) (s : CrankLoop) (V : Int × Int × Nat) (e : RiskEngine)
    (h : FR e = V) : AllPost (crank_visit M idx now o fra s) e (fun e' => FR e' = V) := by
  unfold crank_visit
  lift_lets
  intro j1 j2 j3
  have hj2 : ∀ u s E, FR E = V → AllPost (j2 u s) E (fun e' => FR e' = V) := by
    intro u s E sE
    simp only [j2]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E' sE'
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => AllPost_pure _ _ _ sE')
    refine AllPost_modify_bind _ _ _ _ ?_
    exact AllPost_pure _ _ _ sE'
  clear_value j2
  have hj3 : ∀ u s E, FR E = V → AllPost (j3 u s) E (fun e' => FR e' = V) := by
    intro u s E sE
    simp only [j3]
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ sE)
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E1 s1
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ s1)
    refine AllPost_tryR_bind _ _ _ _ (f_touch_force M idx now o V E1 s1) ?_
    intro r E2 s2
    split
    · refine AllPost_tryR_bind _ _ _ _ (f_close_core M idx o V E2 s2) ?_
      intro r3 E3 s3
      split
      · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E3 _ s3) ?_
        intro n E4 s4
        refine AllPost_modify_bind _ _ _ _ ?_
        exact hj2 _ _ _ s4
      · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E3 _ s3) ?_
        intro n E4 s4
        exact hj2 _ _ _ s4
    · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E2 _ s2) ?_
      intro n E4 s4
      exact hj2 _ _ _ s4
  clear_value j3
  lift_lets
  intro j4
  have hj4 : ∀ u s E, FR E = V → AllPost (j4 u s) E (fun e' => FR e' = V) := by
    intro u s E sE
    simp only [j4]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E1 s1
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s1)
    refine AllPost_get_bind _ _ _ ?_
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s1)
    refine AllPost_tryR_bind _ _ _ _ (f_touch_liq M idx now o V E1 s1) ?_
    intro r E2 s2
    refine AllPost_tryR_bind _ _ _ _ (f_close_core M idx o V E2 s2) ?_
    intro r3 E3 s3
    refine AllPost_modify_bind _ _ _ _ ?_
    exact hj3 _ _ _ s3
  clear_value j4
  refine AllPost_tryR_bind _ _ _ _ (f_fee M idx now V e h) ?_
  intro r E1 s1
  refine AllPost_tryR_bind _ _ _ _
    (AllPost_liftStep _ E1 _ s1 (fun e2 h2 => (f_touch M E1 e2 idx h2).trans s1)) ?_
  intro r2 E2 s2
  refine AllPost_modify_bind _ _ _ _ ?_
  have s3 : FR (settle_warmup_to_capital_for_crank M E2 idx) = V := (f_warmup_crank M E2 idx).trans s2
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s3)
  refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx _ _ s3) ?_
  intro a E4 s4
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj4 _ _ _ s4)
  refine AllPost_tryR_bind _ _ _ _ (f_liquidate M idx now o V E4 s4) ?_
  intro r5 E5 s5
  split
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6
  · exact hj4 _ _ _ s5
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6

theorem f_crank_loop (M now o : Nat) (fra : Bool) (fuel : Nat) :
    ∀ (s : CrankLoop) (V : Int × Int × Nat) (E : RiskEngine), FR E = V →
      AllPost (crank_loop M now o fra fuel s) E (fun e' => FR e' = V) := by
  induction fuel with
  | zero => intro s V E h; exact AllPost_pure _ _ _ h
  | succ fuel ih =>
    intro s V E h
    simp only [crank_loop]
    repeat' (first | exact ih _ _ _ (by assumption) | kf_step)

theorem f_gc_scan (M start : Nat) (l : List Nat) :
    ∀ (acc : List Nat) (V : Int × Int × Nat) (E : RiskEngine), FR E = V →
      AllPost (gc_scan M start l acc) E (fun e' => FR e' = V) := by
  induction l with
  | nil => intro acc V E h; exact AllPost_pure _ _ _ h
  | cons offset rest ih =>
    intro acc V E h
    simp only [gc_scan]
    repeat' (first
      | exact ih _ _ _ (by assumption)
      | (with_reducible refine AllPost_get_bind _ _ _ ?_
         split
         · rename_i e' p heq
           exact AllPost_set_bind_Q _ _ _ _ ((f_best_effort _ _ _ _ _ _ heq).trans (by assumption)) (fun _ => by
             repeat' (first | exact ih _ _ _ (by assumption) | kf_step))
         · repeat' (first | exact ih _ _ _ (by assumption) | kf_step))
      | kf_step)

theorem f_gc (M : Nat) (V : Int × Int × Nat) (E : RiskEngine) (h : FR E = V) :
    AllPost (garbage_collect_dust M) E (fun e' => FR e' = V) := by
  unfold garbage_collect_dust
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_bind_post _ _ _ _ (f_gc_scan M _ _ _ V E h) ?_
  intro l E1 h1
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_pure _ _ _ ?_
  rw [f_foldl_free]; exact h1


theorem accrue_FR (e e' : RiskEngine) (h : FR e = FR e') (hp : e.params = e'.params) (now o : Nat) :
    (accrue_funding e now o).map FR = (accrue_funding e' now o).map FR := by
  simp only [FR, Prod.mk.injEq] at h
  obtain ⟨h2, h3, h1⟩ := h
  have hv : ∀ r, validate_funding_rate e r = validate_funding_rate e' r := by
    intro r; unfold validate_funding_rate effective_max_funding_rate_bps_per_slot; rw [hp]
  unfold accrue_funding
  simp only [h1, h2, h3, hv]
  by_cases c1 : now < e'.last_funding_slot
  · simp only [c1, ite_true]
  · simp only [c1, ite_false]
    by_cases c2 : u64_sat_sub now e'.last_funding_slot = 0
    · simp only [c2, ite_true, Except.map, FR, h1, h2, h3]
    · simp only [c2, ite_false]
      by_cases c3 : o = 0 ∨ o > MAX_ORACLE_PRICE
      · simp only [c3, ite_true]
      · simp only [c3, ite_false]
        cases validate_funding_rate e' e'.funding_rate_bps_per_slot_last with
        | error err => rfl
        | ok u =>
          simp only
          by_cases c4 : u64_sat_sub now e'.last_funding_slot > FUNDING_MAX_DT
          · simp only [c4, ite_true]
            by_cases c5 : e'.funding_rate_bps_per_slot_last = 0
            · simp only [c5, ite_true, Except.map, FR]
            · simp only [c5, ite_false]
          · simp only [c4, ite_false]
            cases funding_delta o e'.funding_rate_bps_per_slot_last (u64_sat_sub now e'.last_funding_slot) with
            | none => rfl
            | some d =>
              simp only
              cases i128_checked_add e'.funding_index_qpb_e6 d with
              | none => rfl
              | some fi => simp only [Except.map, FR]

end ColadaEngine.Percolator.SB2x
