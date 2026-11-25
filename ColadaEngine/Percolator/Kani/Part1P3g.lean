/-
  Kani harnesses 1–49, lane P3: harness 44 `proof_keeper_crank_advances_slot_monotonically`
  (`kani.rs:2285`), `current_slot` clause. The frame of `current_slot` through the crank loop and
  garbage collection follows wt/h's vault frame (`Proofs/Keeper.lean`) step for step.
-/
import ColadaEngine.Percolator.Kani.Part1P3f

namespace ColadaEngine.Percolator.Kani.Part1P3
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal
set_option autoImplicit false

/-- Helper. -/
theorem cs_setAcct (e : RiskEngine) (i : Nat) (a : Account) : (setAcct e i a).current_slot = e.current_slot := rfl

/-- Helper: this step never writes `current_slot`. -/
theorem touch_account_cs (M : Nat) (e e' : RiskEngine) (idx : Nat)
    (h : touch_account M e idx = .ok e') : e'.current_slot = e.current_slot := by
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

/-- Helper: this step never writes `current_slot`. -/
theorem accrue_funding_cs (e e' : RiskEngine) (now o : Nat)
    (h : accrue_funding e now o = .ok e') : e'.current_slot = e.current_slot := by
  unfold accrue_funding at h
  simp only at h
  repeat' (first | (split at h) | (cases h; rfl) | (cases h))

/-- Helper: this step never writes `current_slot`. -/
theorem settle_mark_to_oracle_cs (M : Nat) (e e' : RiskEngine) (idx o : Nat)
    (h : settle_mark_to_oracle M e idx o = .ok e') : e'.current_slot = e.current_slot := by
  unfold settle_mark_to_oracle at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl

/-- Helper: this step never writes `current_slot`. -/
theorem update_warmup_slope_cs (M : Nat) (e e' : RiskEngine) (idx : Nat)
    (h : update_warmup_slope M e idx = .ok e') : e'.current_slot = e.current_slot := by
  unfold update_warmup_slope at h
  split at h
  · cases h
  · cases h; rfl




macro "p3_cpure" : tactic => `(tactic| (repeat' (first | (split at *) | (cases ‹Except.ok _ = Except.ok _›; rfl) | (injection ‹Except.ok _ = Except.ok _› with hh; subst hh; rfl) | (cases ‹Except.error _ = Except.ok _›) | rfl)))

/-- Helper: the clock write sets `current_slot` to the requested slot. -/
theorem c_set_slot (e e' : RiskEngine) (now : Nat) (h : set_current_slot_monotonic e now = .ok e') :
    e'.current_slot = now := by unfold set_current_slot_monotonic at h; p3_cpure

/-- Helper: this step never writes `current_slot`. -/
theorem c_accrue (e e' : RiskEngine) (now o : Nat) (h : accrue_funding e now o = .ok e') :
    e'.current_slot = e.current_slot := accrue_funding_cs e e' now o h

/-- Helper: this step never writes `current_slot`. -/
theorem c_rate (e e' : RiskEngine) (r : Int) (h : set_funding_rate_for_next_interval e r = .ok e') :
    e'.current_slot = e.current_slot := by unfold set_funding_rate_for_next_interval at h; p3_cpure

/-- Helper: this step never writes `current_slot`. -/
theorem c_touch (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : touch_account M e idx = .ok e') :
    e'.current_slot = e.current_slot := touch_account_cs M e e' idx h

/-- Helper: this step never writes `current_slot`. -/
theorem c_mark (M : Nat) (e e' : RiskEngine) (idx o : Nat) (h : settle_mark_to_oracle M e idx o = .ok e') :
    e'.current_slot = e.current_slot := settle_mark_to_oracle_cs M e e' idx o h

/-- Helper: this step never writes `current_slot`. -/
theorem c_slope (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : update_warmup_slope M e idx = .ok e') :
    e'.current_slot = e.current_slot := update_warmup_slope_cs M e e' idx h

/-- Helper: this step never writes `current_slot`. -/
theorem c_mark_be (M : Nat) (e e' : RiskEngine) (idx o : Nat)
    (h : settle_mark_to_oracle_best_effort M e idx o = .ok e') : e'.current_slot = e.current_slot := by
  unfold settle_mark_to_oracle_best_effort at h; p3_cpure

/-- Helper: this step never writes `current_slot`. -/
theorem c_pay_fee (e : RiskEngine) (idx : Nat) : (pay_fee_debt_from_capital e idx).current_slot = e.current_slot := by
  unfold pay_fee_debt_from_capital; dsimp only; split
  · split <;> rfl
  · rfl

/-- Helper: this step never writes `current_slot`. -/
theorem c_warmLoss (e : RiskEngine) (idx : Nat) : (warmLoss e idx).current_slot = e.current_slot := by
  unfold warmLoss; dsimp only; split
  · split <;> (try split) <;> rfl
  · rfl

/-- Helper: this step never writes `current_slot`. -/
theorem c_warmup (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : settle_warmup_to_capital M e idx = .ok e') :
    e'.current_slot = e.current_slot := by
  rw [settle_warmup_split] at h
  split at h
  · cases h
  · rw [← c_warmLoss e idx]
    generalize warmLoss e idx = E at h
    unfold warmProfit at h
    by_cases hpos : (acct E idx).pnl > 0
    · rw [if_pos hpos] at h
      injection h with h; subst h
      dsimp only
      rw [cs_setAcct, cs_setAcct]
      split
      · split <;> (rw [c_pay_fee]; rfl)
      · rfl
    · rw [if_neg hpos] at h
      injection h with h; subst h; rfl

/-- Helper: this step never writes `current_slot`. -/
theorem c_charge_maint (e : RiskEngine) (idx now dt : Nat) :
    (charge_maintenance e idx now dt).1.current_slot = e.current_slot := by
  unfold charge_maintenance; dsimp only; split <;> rfl

/-- Helper: this step never writes `current_slot`. -/
theorem c_best_effort (M : Nat) (e e' : RiskEngine) (idx now p : Nat)
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', p)) : e'.current_slot = e.current_slot := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with h; cases h; rfl
    · injection h with h
      have h1 := congrArg Prod.fst h
      simp only at h1
      rw [← h1]; exact c_charge_maint e idx now _

/-- Helper: this step never writes `current_slot`. -/
theorem c_warmup_crank (M : Nat) (e : RiskEngine) (idx : Nat) :
    (settle_warmup_to_capital_for_crank M e idx).current_slot = e.current_slot := by
  unfold settle_warmup_to_capital_for_crank
  split
  · rename_i e' heq; exact c_warmup M e e' idx heq
  · rfl

/-- Helper: this step never writes `current_slot`. -/
theorem c_foldl_free (l : List Nat) : ∀ e : RiskEngine, (l.foldl free_slot e).current_slot = e.current_slot := by
  induction l with
  | nil => intro e; rfl
  | cons i rest ih => intro e; rw [List.foldl_cons, ih]; rfl

set_option hygiene false in
macro "p3_kc_step" : tactic => `(tactic| first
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
      | (rw [c_warmup_crank]; assumption)
      | (rw [c_pay_fee]; assumption)
      | (rw [c_foldl_free]; assumption))
  | (with_reducible refine AllPost_liftStep_bind _ _ _ _ (by assumption) (fun e1 h1 => ?_)
     first
      | have := (c_set_slot _ _ _ h1).trans (by assumption)
      | have := (c_accrue _ _ _ _ h1).trans (by assumption)
      | have := (c_rate _ _ _ h1).trans (by assumption)
      | have := (c_touch _ _ _ _ h1).trans (by assumption)
      | have := (c_mark _ _ _ _ _ h1).trans (by assumption)
      | have := (c_mark_be _ _ _ _ _ h1).trans (by assumption)
      | have := (c_slope _ _ _ _ h1).trans (by assumption)
      | have := (c_warmup _ _ _ _ h1).trans (by assumption))
  | (with_reducible refine AllPost_someOr_bind _ _ _ _ _ (by assumption) (fun _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_strict _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_usedWord _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_tryR_bind _ _ _ _ ?_ (fun _ _ _ => ?_)
     first
      | with_reducible exact fee_C _ _ _ _ _ (by assumption)
      | with_reducible exact touch_liq_C _ _ _ _ _ _ (by assumption)
      | with_reducible exact touch_force_C _ _ _ _ _ _ (by assumption)
      | with_reducible exact close_core_C _ _ _ _ _ (by assumption)
      | with_reducible exact slice_core_C _ _ _ _ _ _ (by assumption)
      | with_reducible exact liquidate_C _ _ _ _ _ _ (by assumption) (by assumption)
      | with_reducible exact AllPost_liftStep _ _ _ (by assumption) (fun e1 h1 => (c_touch _ _ _ _ h1).trans (by assumption)))
  | (with_reducible refine AllPost_bind_post _ _ _ _ ?_ (fun _ _ _ => ?_)
     first
      | with_reducible exact fee_C _ _ _ _ _ (by assumption)
      | with_reducible exact touch_liq_C _ _ _ _ _ _ (by assumption)
      | with_reducible exact touch_force_C _ _ _ _ _ _ (by assumption)
      | with_reducible exact close_core_C _ _ _ _ _ (by assumption)
      | with_reducible exact slice_core_C _ _ _ _ _ _ (by assumption)
      | with_reducible exact charge_fee_C _ _ _ _ _ _ (by assumption)
      | with_reducible exact liquidate_C _ _ _ _ _ _ (by assumption) (by assumption)
      | with_reducible exact crank_visit_C _ _ _ _ _ _ _ _ (by assumption) (by assumption)
      | with_reducible exact crank_loop_C _ _ _ _ _ _ _ _ (by assumption) (by assumption)
      | with_reducible exact gc_C _ _ _ (by assumption)
      | with_reducible exact gc_scan_C _ _ _ _ _ _ (by assumption)
      | with_reducible exact AllPost_pure _ _ _ (by assumption))
  | with_reducible exact fee_C _ _ _ _ _ (by assumption)
  | with_reducible exact close_core_C _ _ _ _ _ (by assumption)
  | with_reducible exact crank_loop_C _ _ _ _ _ _ _ _ (by assumption) (by assumption)
  | with_reducible exact gc_scan_C _ _ _ _ _ _ (by assumption)
  | split)

/-- Helper: this step never writes `current_slot`. -/
theorem fee_C (M idx now V : Nat) (E : RiskEngine) (h : E.current_slot = V) :
    AllPost (fee_best_effortM M idx now) E (fun e' => e'.current_slot = V) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i r e' paid heq
    exact AllPost_set _ _ _ ((c_best_effort M E e' idx now paid heq).trans h)
  · intro r e' hx; cases hx; exact h

/-- Helper: this step never writes `current_slot`. -/
theorem touch_liq_C (M idx now o V : Nat) (E : RiskEngine) (h : E.current_slot = V) :
    AllPost (touch_account_for_liquidation M idx now o) E (fun e' => e'.current_slot = V) := by
  unfold touch_account_for_liquidation
  simp only
  repeat' p3_kc_step

/-- Helper: this step never writes `current_slot`. -/
theorem touch_force_C (M idx now o V : Nat) (E : RiskEngine) (h : E.current_slot = V) :
    AllPost (touch_account_for_force_realize M idx now o) E (fun e' => e'.current_slot = V) := by
  unfold touch_account_for_force_realize
  repeat' p3_kc_step

/-- Helper: this step never writes `current_slot`. -/
theorem close_core_C (M idx o V : Nat) (E : RiskEngine) (h : E.current_slot = V) :
    AllPost (oracle_close_position_core M idx o) E (fun e' => e'.current_slot = V) := by
  unfold oracle_close_position_core
  simp only
  repeat' p3_kc_step

/-- Helper: this step never writes `current_slot`. -/
theorem slice_core_C (M idx o c V : Nat) (E : RiskEngine) (h : E.current_slot = V) :
    AllPost (oracle_close_position_slice_core M idx o c) E (fun e' => e'.current_slot = V) := by
  unfold oracle_close_position_slice_core
  simp only
  repeat' p3_kc_step

/-- Helper: this step never writes `current_slot`. -/
theorem charge_fee_C (idx t o paid V : Nat) (E : RiskEngine) (h : E.current_slot = V) :
    AllPost (charge_liquidation_fee_delta idx t o paid) E (fun e' => e'.current_slot = V) := by
  unfold charge_liquidation_fee_delta
  simp only
  repeat' p3_kc_step

/-- Helper: this step never writes `current_slot`. -/
theorem liquidate_C (M idx now o V : Nat) (E : RiskEngine) (h : E.current_slot = V) (hV : now = V) :
    AllPost (liquidate_at_oracle M idx now o) E (fun e' => e'.current_slot = V) := by
  unfold liquidate_at_oracle
  simp only
  repeat' p3_kc_step

/-- Helper: this step never writes `current_slot`. -/
theorem crank_visit_C (M idx now o : Nat) (fra : Bool) (s : CrankLoop) (V : Nat) (e : RiskEngine)
    (h : e.current_slot = V) (hV : now = V) : AllPost (crank_visit M idx now o fra s) e (fun e' => e'.current_slot = V) := by
  unfold crank_visit
  lift_lets
  intro j1 j2 j3
  have hj2 : ∀ u s E, E.current_slot = V → AllPost (j2 u s) E (fun e' => e'.current_slot = V) := by
    intro u s E sE
    simp only [j2]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E' sE'
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => AllPost_pure _ _ _ sE')
    refine AllPost_modify_bind _ _ _ _ ?_
    exact AllPost_pure _ _ _ sE'
  clear_value j2
  have hj3 : ∀ u s E, E.current_slot = V → AllPost (j3 u s) E (fun e' => e'.current_slot = V) := by
    intro u s E sE
    simp only [j3]
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ sE)
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E1 s1
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ s1)
    refine AllPost_tryR_bind _ _ _ _ (touch_force_C M idx now o V E1 s1) ?_
    intro r E2 s2
    split
    · refine AllPost_tryR_bind _ _ _ _ (close_core_C M idx o V E2 s2) ?_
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
  have hj4 : ∀ u s E, E.current_slot = V → AllPost (j4 u s) E (fun e' => e'.current_slot = V) := by
    intro u s E sE
    simp only [j4]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E1 s1
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s1)
    refine AllPost_get_bind _ _ _ ?_
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s1)
    refine AllPost_tryR_bind _ _ _ _ (touch_liq_C M idx now o V E1 s1) ?_
    intro r E2 s2
    refine AllPost_tryR_bind _ _ _ _ (close_core_C M idx o V E2 s2) ?_
    intro r3 E3 s3
    refine AllPost_modify_bind _ _ _ _ ?_
    exact hj3 _ _ _ s3
  clear_value j4
  refine AllPost_tryR_bind _ _ _ _ (fee_C M idx now V e h) ?_
  intro r E1 s1
  refine AllPost_tryR_bind _ _ _ _
    (AllPost_liftStep _ E1 _ s1 (fun e2 h2 => (c_touch M E1 e2 idx h2).trans s1)) ?_
  intro r2 E2 s2
  refine AllPost_modify_bind _ _ _ _ ?_
  have s3 : (settle_warmup_to_capital_for_crank M E2 idx).current_slot = V := (c_warmup_crank M E2 idx).trans s2
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s3)
  refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx _ _ s3) ?_
  intro a E4 s4
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj4 _ _ _ s4)
  refine AllPost_tryR_bind _ _ _ _ (liquidate_C M idx now o V E4 s4 hV) ?_
  intro r5 E5 s5
  split
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6
  · exact hj4 _ _ _ s5
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6

/-- Helper: this step never writes `current_slot`. -/
theorem crank_loop_C (M now o : Nat) (fra : Bool) (fuel : Nat) :
    ∀ (s : CrankLoop) (V : Nat) (E : RiskEngine), E.current_slot = V → now = V →
      AllPost (crank_loop M now o fra fuel s) E (fun e' => e'.current_slot = V) := by
  induction fuel with
  | zero => intro s V E h hV; exact AllPost_pure _ _ _ h
  | succ fuel ih =>
    intro s V E h hV
    simp only [crank_loop]
    repeat' (first | exact ih _ _ _ (by assumption) (by assumption) | p3_kc_step)

/-- Helper: this step never writes `current_slot`. -/
theorem gc_scan_C (M start : Nat) (l : List Nat) :
    ∀ (acc : List Nat) (V : Nat) (E : RiskEngine), E.current_slot = V →
      AllPost (gc_scan M start l acc) E (fun e' => e'.current_slot = V) := by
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
           exact AllPost_set_bind_Q _ _ _ _ ((c_best_effort _ _ _ _ _ _ heq).trans (by assumption)) (fun _ => by
             repeat' (first | exact ih _ _ _ (by assumption) | p3_kc_step))
         · repeat' (first | exact ih _ _ _ (by assumption) | p3_kc_step))
      | p3_kc_step)

/-- Helper: this step never writes `current_slot`. -/
theorem gc_C (M V : Nat) (E : RiskEngine) (h : E.current_slot = V) :
    AllPost (garbage_collect_dust M) E (fun e' => e'.current_slot = V) := by
  unfold garbage_collect_dust
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_bind_post _ _ _ _ (gc_scan_C M _ _ _ V E h) ?_
  intro l E1 h1
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_pure _ _ _ ?_
  rw [c_foldl_free]; exact h1


/-- Harness 44, `current_slot` clause (`kani.rs:2327`), for every engine, slab size, caller, oracle
    and rate: after a successful `keeper_crank` (`colada.rs:1703`) the engine clock is exactly the
    crank's slot. The only other clock write in the crank, in `liquidate_at_oracle`, re-sets it to
    the same slot; nothing else in the loop or in garbage collection touches it. No hypothesis. -/
theorem keeper_crank_current_slot (M caller now o : Nat) (rate : Int) (ap : Bool) (e : RiskEngine) :
    OkSt (keeper_crank M caller now o rate ap) e (fun _ e' => e'.current_slot = now) := by
  unfold keeper_crank
  dsimp only
  refine OkSt_ite _ _ _ _ _ (fun _ => OkSt_throw_bind _ _ _ _) (fun _ => ?_)
  refine OkSt_bind _ _ _ _ ?_
  intro _ E1 h1
  have k1 := lc_slot _ _ _ (liftStep_exec_ok _ _ _ _ h1)
  refine OkSt_get_bind _ _ _ ?_
  have hV : now = now := rfl
  refine OkSt_ite _ _ _ _ _ (fun _ => OkSt_set_bind _ _ _ _ ?_) (fun _ => ?_)
  all_goals
    refine OkSt_bind _ _ _ _ ?_
    intro _ E2 h2
    have k2 := lc_accrue _ _ _ _ (liftStep_exec_ok _ _ _ _ h2)
    refine OkSt_bind _ _ _ _ ?_
    intro _ E3 h3
    have k3 := lc_rate _ _ _ (liftStep_exec_ok _ _ _ _ h3)
    have hC : E3.current_slot = now := by rw [k3.2, k2.2]; exact k1.2
    refine OkSt_get_bind _ _ _ ?_
    refine OkSt_of_AllPost _ _ _ ?_
    repeat' p3_kc_step

end ColadaEngine.Percolator.Kani.Part1P3
