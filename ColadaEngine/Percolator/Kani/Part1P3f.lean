/-
  Kani harnesses 1–49, lane P3: harness 44 `proof_keeper_crank_advances_slot_monotonically`
  (`kani.rs:2285`), `last_crank_slot` clause. The frame of `last_crank_slot` through the crank loop
  and garbage collection follows wt/h's vault frame (`Proofs/Keeper.lean`, `crank_loop_V`, `gc_V`)
  step for step, over the same model (`Crank.lean`, `Liquidation.lean`).
-/
import ColadaEngine.Percolator.Kani.Part1P3b

namespace ColadaEngine.Percolator.Kani.Part1P3
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal
set_option autoImplicit false

/-- Helper. -/
theorem lcs_setAcct (e : RiskEngine) (i : Nat) (a : Account) : (setAcct e i a).last_crank_slot = e.last_crank_slot := rfl

/-- Helper: this step never writes `last_crank_slot`. -/
theorem touch_account_lcs (M : Nat) (e e' : RiskEngine) (idx : Nat)
    (h : touch_account M e idx = .ok e') : e'.last_crank_slot = e.last_crank_slot := by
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

/-- Helper: this step never writes `last_crank_slot`. -/
theorem accrue_funding_lcs (e e' : RiskEngine) (now o : Nat)
    (h : accrue_funding e now o = .ok e') : e'.last_crank_slot = e.last_crank_slot := by
  unfold accrue_funding at h
  simp only at h
  repeat' (first | (split at h) | (cases h; rfl) | (cases h))

/-- Helper: this step never writes `last_crank_slot`. -/
theorem settle_mark_to_oracle_lcs (M : Nat) (e e' : RiskEngine) (idx o : Nat)
    (h : settle_mark_to_oracle M e idx o = .ok e') : e'.last_crank_slot = e.last_crank_slot := by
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

/-- Helper: this step never writes `last_crank_slot`. -/
theorem update_warmup_slope_lcs (M : Nat) (e e' : RiskEngine) (idx : Nat)
    (h : update_warmup_slope M e idx = .ok e') : e'.last_crank_slot = e.last_crank_slot := by
  unfold update_warmup_slope at h
  split at h
  · cases h
  · cases h; rfl



macro "p3_lpure" : tactic => `(tactic| (repeat' (first | (split at *) | (cases ‹Except.ok _ = Except.ok _›; rfl) | (injection ‹Except.ok _ = Except.ok _› with hh; subst hh; rfl) | (cases ‹Except.error _ = Except.ok _›) | rfl)))

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_set_slot (e e' : RiskEngine) (now : Nat) (h : set_current_slot_monotonic e now = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := by unfold set_current_slot_monotonic at h; p3_lpure

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_accrue (e e' : RiskEngine) (now o : Nat) (h : accrue_funding e now o = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := accrue_funding_lcs e e' now o h

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_rate (e e' : RiskEngine) (r : Int) (h : set_funding_rate_for_next_interval e r = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := by unfold set_funding_rate_for_next_interval at h; p3_lpure

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_touch (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : touch_account M e idx = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := touch_account_lcs M e e' idx h

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_mark (M : Nat) (e e' : RiskEngine) (idx o : Nat) (h : settle_mark_to_oracle M e idx o = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := settle_mark_to_oracle_lcs M e e' idx o h

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_slope (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : update_warmup_slope M e idx = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := update_warmup_slope_lcs M e e' idx h

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_mark_be (M : Nat) (e e' : RiskEngine) (idx o : Nat)
    (h : settle_mark_to_oracle_best_effort M e idx o = .ok e') : e'.last_crank_slot = e.last_crank_slot := by
  unfold settle_mark_to_oracle_best_effort at h; p3_lpure

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_pay_fee (e : RiskEngine) (idx : Nat) : (pay_fee_debt_from_capital e idx).last_crank_slot = e.last_crank_slot := by
  unfold pay_fee_debt_from_capital; dsimp only; split
  · split <;> rfl
  · rfl

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_warmLoss (e : RiskEngine) (idx : Nat) : (warmLoss e idx).last_crank_slot = e.last_crank_slot := by
  unfold warmLoss; dsimp only; split
  · split <;> (try split) <;> rfl
  · rfl

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_warmup (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : settle_warmup_to_capital M e idx = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := by
  rw [settle_warmup_split] at h
  split at h
  · cases h
  · rw [← l_warmLoss e idx]
    generalize warmLoss e idx = E at h
    unfold warmProfit at h
    by_cases hpos : (acct E idx).pnl > 0
    · rw [if_pos hpos] at h
      injection h with h; subst h
      dsimp only
      rw [lcs_setAcct, lcs_setAcct]
      split
      · split <;> (rw [l_pay_fee]; rfl)
      · rfl
    · rw [if_neg hpos] at h
      injection h with h; subst h; rfl

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_charge_maint (e : RiskEngine) (idx now dt : Nat) :
    (charge_maintenance e idx now dt).1.last_crank_slot = e.last_crank_slot := by
  unfold charge_maintenance; dsimp only; split <;> rfl

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_best_effort (M : Nat) (e e' : RiskEngine) (idx now p : Nat)
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', p)) : e'.last_crank_slot = e.last_crank_slot := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with h; cases h; rfl
    · injection h with h
      have h1 := congrArg Prod.fst h
      simp only at h1
      rw [← h1]; exact l_charge_maint e idx now _

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_warmup_crank (M : Nat) (e : RiskEngine) (idx : Nat) :
    (settle_warmup_to_capital_for_crank M e idx).last_crank_slot = e.last_crank_slot := by
  unfold settle_warmup_to_capital_for_crank
  split
  · rename_i e' heq; exact l_warmup M e e' idx heq
  · rfl

/-- Helper: this step never writes `last_crank_slot`. -/
theorem l_foldl_free (l : List Nat) : ∀ e : RiskEngine, (l.foldl free_slot e).last_crank_slot = e.last_crank_slot := by
  induction l with
  | nil => intro e; rfl
  | cons i rest ih => intro e; rw [List.foldl_cons, ih]; rfl

set_option hygiene false in
macro "p3_kl_step" : tactic => `(tactic| first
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
      | (rw [l_warmup_crank]; assumption)
      | (rw [l_pay_fee]; assumption)
      | (rw [l_foldl_free]; assumption))
  | (with_reducible refine AllPost_liftStep_bind _ _ _ _ (by assumption) (fun e1 h1 => ?_)
     first
      | have := (l_set_slot _ _ _ h1).trans (by assumption)
      | have := (l_accrue _ _ _ _ h1).trans (by assumption)
      | have := (l_rate _ _ _ h1).trans (by assumption)
      | have := (l_touch _ _ _ _ h1).trans (by assumption)
      | have := (l_mark _ _ _ _ _ h1).trans (by assumption)
      | have := (l_mark_be _ _ _ _ _ h1).trans (by assumption)
      | have := (l_slope _ _ _ _ h1).trans (by assumption)
      | have := (l_warmup _ _ _ _ h1).trans (by assumption))
  | (with_reducible refine AllPost_someOr_bind _ _ _ _ _ (by assumption) (fun _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_strict _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_usedWord _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_tryR_bind _ _ _ _ ?_ (fun _ _ _ => ?_)
     first
      | with_reducible exact fee_L _ _ _ _ _ (by assumption)
      | with_reducible exact touch_liq_L _ _ _ _ _ _ (by assumption)
      | with_reducible exact touch_force_L _ _ _ _ _ _ (by assumption)
      | with_reducible exact close_core_L _ _ _ _ _ (by assumption)
      | with_reducible exact slice_core_L _ _ _ _ _ _ (by assumption)
      | with_reducible exact liquidate_L _ _ _ _ _ _ (by assumption)
      | with_reducible exact AllPost_liftStep _ _ _ (by assumption) (fun e1 h1 => (l_touch _ _ _ _ h1).trans (by assumption)))
  | (with_reducible refine AllPost_bind_post _ _ _ _ ?_ (fun _ _ _ => ?_)
     first
      | with_reducible exact fee_L _ _ _ _ _ (by assumption)
      | with_reducible exact touch_liq_L _ _ _ _ _ _ (by assumption)
      | with_reducible exact touch_force_L _ _ _ _ _ _ (by assumption)
      | with_reducible exact close_core_L _ _ _ _ _ (by assumption)
      | with_reducible exact slice_core_L _ _ _ _ _ _ (by assumption)
      | with_reducible exact charge_fee_L _ _ _ _ _ _ (by assumption)
      | with_reducible exact liquidate_L _ _ _ _ _ _ (by assumption)
      | with_reducible exact crank_visit_L _ _ _ _ _ _ _ _ (by assumption)
      | with_reducible exact crank_loop_L _ _ _ _ _ _ _ _ (by assumption)
      | with_reducible exact gc_L _ _ _ (by assumption)
      | with_reducible exact gc_scan_L _ _ _ _ _ _ (by assumption)
      | with_reducible exact AllPost_pure _ _ _ (by assumption))
  | with_reducible exact fee_L _ _ _ _ _ (by assumption)
  | with_reducible exact close_core_L _ _ _ _ _ (by assumption)
  | with_reducible exact crank_loop_L _ _ _ _ _ _ _ _ (by assumption)
  | with_reducible exact gc_scan_L _ _ _ _ _ _ (by assumption)
  | split)

/-- Helper: this step never writes `last_crank_slot`. -/
theorem fee_L (M idx now V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (fee_best_effortM M idx now) E (fun e' => e'.last_crank_slot = V) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i r e' paid heq
    exact AllPost_set _ _ _ ((l_best_effort M E e' idx now paid heq).trans h)
  · intro r e' hx; cases hx; exact h

/-- Helper: this step never writes `last_crank_slot`. -/
theorem touch_liq_L (M idx now o V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (touch_account_for_liquidation M idx now o) E (fun e' => e'.last_crank_slot = V) := by
  unfold touch_account_for_liquidation
  simp only
  repeat' p3_kl_step

/-- Helper: this step never writes `last_crank_slot`. -/
theorem touch_force_L (M idx now o V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (touch_account_for_force_realize M idx now o) E (fun e' => e'.last_crank_slot = V) := by
  unfold touch_account_for_force_realize
  repeat' p3_kl_step

/-- Helper: this step never writes `last_crank_slot`. -/
theorem close_core_L (M idx o V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (oracle_close_position_core M idx o) E (fun e' => e'.last_crank_slot = V) := by
  unfold oracle_close_position_core
  simp only
  repeat' p3_kl_step

/-- Helper: this step never writes `last_crank_slot`. -/
theorem slice_core_L (M idx o c V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (oracle_close_position_slice_core M idx o c) E (fun e' => e'.last_crank_slot = V) := by
  unfold oracle_close_position_slice_core
  simp only
  repeat' p3_kl_step

/-- Helper: this step never writes `last_crank_slot`. -/
theorem charge_fee_L (idx t o paid V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (charge_liquidation_fee_delta idx t o paid) E (fun e' => e'.last_crank_slot = V) := by
  unfold charge_liquidation_fee_delta
  simp only
  repeat' p3_kl_step

/-- Helper: this step never writes `last_crank_slot`. -/
theorem liquidate_L (M idx now o V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (liquidate_at_oracle M idx now o) E (fun e' => e'.last_crank_slot = V) := by
  unfold liquidate_at_oracle
  simp only
  repeat' p3_kl_step

/-- Helper: this step never writes `last_crank_slot`. -/
theorem crank_visit_L (M idx now o : Nat) (fra : Bool) (s : CrankLoop) (V : Nat) (e : RiskEngine)
    (h : e.last_crank_slot = V) : AllPost (crank_visit M idx now o fra s) e (fun e' => e'.last_crank_slot = V) := by
  unfold crank_visit
  lift_lets
  intro j1 j2 j3
  have hj2 : ∀ u s E, E.last_crank_slot = V → AllPost (j2 u s) E (fun e' => e'.last_crank_slot = V) := by
    intro u s E sE
    simp only [j2]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E' sE'
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => AllPost_pure _ _ _ sE')
    refine AllPost_modify_bind _ _ _ _ ?_
    exact AllPost_pure _ _ _ sE'
  clear_value j2
  have hj3 : ∀ u s E, E.last_crank_slot = V → AllPost (j3 u s) E (fun e' => e'.last_crank_slot = V) := by
    intro u s E sE
    simp only [j3]
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ sE)
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E1 s1
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ s1)
    refine AllPost_tryR_bind _ _ _ _ (touch_force_L M idx now o V E1 s1) ?_
    intro r E2 s2
    split
    · refine AllPost_tryR_bind _ _ _ _ (close_core_L M idx o V E2 s2) ?_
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
  have hj4 : ∀ u s E, E.last_crank_slot = V → AllPost (j4 u s) E (fun e' => e'.last_crank_slot = V) := by
    intro u s E sE
    simp only [j4]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E1 s1
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s1)
    refine AllPost_get_bind _ _ _ ?_
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s1)
    refine AllPost_tryR_bind _ _ _ _ (touch_liq_L M idx now o V E1 s1) ?_
    intro r E2 s2
    refine AllPost_tryR_bind _ _ _ _ (close_core_L M idx o V E2 s2) ?_
    intro r3 E3 s3
    refine AllPost_modify_bind _ _ _ _ ?_
    exact hj3 _ _ _ s3
  clear_value j4
  refine AllPost_tryR_bind _ _ _ _ (fee_L M idx now V e h) ?_
  intro r E1 s1
  refine AllPost_tryR_bind _ _ _ _
    (AllPost_liftStep _ E1 _ s1 (fun e2 h2 => (l_touch M E1 e2 idx h2).trans s1)) ?_
  intro r2 E2 s2
  refine AllPost_modify_bind _ _ _ _ ?_
  have s3 : (settle_warmup_to_capital_for_crank M E2 idx).last_crank_slot = V := (l_warmup_crank M E2 idx).trans s2
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s3)
  refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx _ _ s3) ?_
  intro a E4 s4
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj4 _ _ _ s4)
  refine AllPost_tryR_bind _ _ _ _ (liquidate_L M idx now o V E4 s4) ?_
  intro r5 E5 s5
  split
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6
  · exact hj4 _ _ _ s5
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6

/-- Helper: this step never writes `last_crank_slot`. -/
theorem crank_loop_L (M now o : Nat) (fra : Bool) (fuel : Nat) :
    ∀ (s : CrankLoop) (V : Nat) (E : RiskEngine), E.last_crank_slot = V →
      AllPost (crank_loop M now o fra fuel s) E (fun e' => e'.last_crank_slot = V) := by
  induction fuel with
  | zero => intro s V E h; exact AllPost_pure _ _ _ h
  | succ fuel ih =>
    intro s V E h
    simp only [crank_loop]
    repeat' (first | exact ih _ _ _ (by assumption) | p3_kl_step)

/-- Helper: this step never writes `last_crank_slot`. -/
theorem gc_scan_L (M start : Nat) (l : List Nat) :
    ∀ (acc : List Nat) (V : Nat) (E : RiskEngine), E.last_crank_slot = V →
      AllPost (gc_scan M start l acc) E (fun e' => e'.last_crank_slot = V) := by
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
           exact AllPost_set_bind_Q _ _ _ _ ((l_best_effort _ _ _ _ _ _ heq).trans (by assumption)) (fun _ => by
             repeat' (first | exact ih _ _ _ (by assumption) | p3_kl_step))
         · repeat' (first | exact ih _ _ _ (by assumption) | p3_kl_step))
      | p3_kl_step)

/-- Helper: this step never writes `last_crank_slot`. -/
theorem gc_L (M V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (garbage_collect_dust M) E (fun e' => e'.last_crank_slot = V) := by
  unfold garbage_collect_dust
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_bind_post _ _ _ _ (gc_scan_L M _ _ _ V E h) ?_
  intro l E1 h1
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_pure _ _ _ ?_
  rw [l_foldl_free]; exact h1


/-- Helper. -/
theorem OkSt_of_AllPost {α : Type} (m : EngM α) (e : RiskEngine) (Q : RiskEngine → Prop) (h : AllPost m e Q) :
    OkSt m e (fun _ e' => Q e') := fun _ e' hx => h _ _ hx

/-- Harness 44, slot clause (`kani.rs:2316`), for every engine, slab size, caller, oracle and rate:
    after a successful `keeper_crank` (`colada.rs:1703`, write at :1739) `last_crank_slot` is
    `max(previous, now)`: it equals `now` exactly when the crank advanced and never moves back.
    Nothing in the crank loop (fees, funding, warmup, liquidation, force-realize, LP tracking)
    or in garbage collection writes it, so the staleness gate `require_fresh_crank` measures the
    real last crank. No hypothesis (Kani fixed 100 → 200). -/
theorem keeper_crank_last_slot (M caller now o : Nat) (rate : Int) (ap : Bool) (e : RiskEngine) :
    OkSt (keeper_crank M caller now o rate ap) e
      (fun _ e' => e'.last_crank_slot = if now > e.last_crank_slot then now else e.last_crank_slot) := by
  unfold keeper_crank
  dsimp only
  refine OkSt_ite _ _ _ _ _ (fun _ => OkSt_throw_bind _ _ _ _) (fun _ => ?_)
  refine OkSt_bind _ _ _ _ ?_
  intro _ E1 h1
  have k1 := lc_slot _ _ _ (liftStep_exec_ok _ _ _ _ h1)
  refine OkSt_get_bind _ _ _ ?_
  refine OkSt_ite _ _ _ _ _ (fun _ => OkSt_set_bind _ _ _ _ ?_) (fun _ => ?_)
  all_goals
    refine OkSt_bind _ _ _ _ ?_
    intro _ E2 h2
    have k2 := lc_accrue _ _ _ _ (liftStep_exec_ok _ _ _ _ h2)
    refine OkSt_bind _ _ _ _ ?_
    intro _ E3 h3
    have k3 := lc_rate _ _ _ (liftStep_exec_ok _ _ _ _ h3)
    have hL : E3.last_crank_slot = e.last_crank_slot := by rw [k3.1, k2.1]; exact k1.1
    refine OkSt_get_bind _ _ _ ?_
    refine OkSt_ite _ _ _ _ _ (fun hadv => OkSt_set_bind _ _ _ _ ?_) (fun hadv => ?_)
    · simp only [decide_eq_true_eq] at hadv
      rw [hL] at hadv
      rw [if_pos hadv]
      refine OkSt_of_AllPost _ _ _ ?_
      have h : ({ E3 with last_crank_slot := now } : RiskEngine).last_crank_slot = now := rfl
      generalize ({ E3 with last_crank_slot := now } : RiskEngine) = X at h ⊢
      repeat' p3_kl_step
    · simp only [decide_eq_true_eq] at hadv
      rw [hL] at hadv
      rw [if_neg hadv]
      refine OkSt_of_AllPost _ _ _ ?_
      repeat' p3_kl_step

end ColadaEngine.Percolator.Kani.Part1P3
