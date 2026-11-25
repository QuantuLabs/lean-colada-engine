/-
  Kani harness 97 (`tests/kani.rs:4752` `proof_crank_with_funding_preserves_inv`), "the crank advances
  `last_crank_slot`", on the crank model (`Percolator/Crank.lean`, wt/h). The frame lemmas below are
  wt/h's vault frame (`Proofs/Keeper.lean`, `keeper_crank_V`) restated for `last_crank_slot`.
-/
import ColadaEngine.Percolator.Proofs.Keeper

namespace ColadaEngine.Percolator.Kani.Q7c
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal

theorem lcs_setAcct (e : RiskEngine) (i : Nat) (a : Account) :
    (setAcct e i a).last_crank_slot = e.last_crank_slot := rfl

macro "lcpure" : tactic => `(tactic| (repeat' (first | (split at *) | (cases ‹Except.ok _ = Except.ok _›; rfl) | (injection ‹Except.ok _ = Except.ok _› with hh; subst hh; rfl) | (cases ‹Except.error _ = Except.ok _›) | rfl)))

/-- Helper: the clock write never touches the last_crank_slot. -/
theorem lc_set_slot (e e' : RiskEngine) (now : Nat) (h : set_current_slot_monotonic e now = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := by unfold set_current_slot_monotonic at h; lcpure

/-- Helper: funding accrual never touches the last_crank_slot. -/
theorem lc_accrue (e e' : RiskEngine) (now o : Nat) (h : accrue_funding e now o = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := by
  unfold accrue_funding at h
  simp only at h
  repeat' (first | (split at h) | (cases h; rfl) | (cases h))

/-- Helper: storing the funding rate never touches the last_crank_slot. -/
theorem lc_rate (e e' : RiskEngine) (r : Int) (h : set_funding_rate_for_next_interval e r = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := by unfold set_funding_rate_for_next_interval at h; lcpure

/-- Helper: funding settlement never touches the last_crank_slot. -/
theorem lc_touch (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : touch_account M e idx = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := by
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

/-- Helper: mark settlement never touches the last_crank_slot. -/
theorem lc_mark (M : Nat) (e e' : RiskEngine) (idx o : Nat) (h : settle_mark_to_oracle M e idx o = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := by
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

/-- Helper: the warmup slope update never touches the last_crank_slot. -/
theorem lc_slope (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : update_warmup_slope M e idx = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := by
  unfold update_warmup_slope at h
  split at h
  · cases h
  · cases h; rfl

/-- Helper: best-effort mark settlement never touches the last_crank_slot. -/
theorem lc_mark_be (M : Nat) (e e' : RiskEngine) (idx o : Nat)
    (h : settle_mark_to_oracle_best_effort M e idx o = .ok e') : e'.last_crank_slot = e.last_crank_slot := by
  unfold settle_mark_to_oracle_best_effort at h; lcpure

/-- Helper: paying fee debt from capital never touches the last_crank_slot. -/
theorem lc_pay_fee (e : RiskEngine) (idx : Nat) : (pay_fee_debt_from_capital e idx).last_crank_slot = e.last_crank_slot := by
  unfold pay_fee_debt_from_capital; dsimp only; split
  · split <;> rfl
  · rfl

/-- Helper: the loss half of warmup settlement never touches the last_crank_slot. -/
theorem lc_warmLoss (e : RiskEngine) (idx : Nat) : (warmLoss e idx).last_crank_slot = e.last_crank_slot := by
  unfold warmLoss; dsimp only; split
  · split <;> (try split) <;> rfl
  · rfl

/-- `settle_warmup_to_capital` (`colada.rs:3490`) never touches the last_crank_slot. -/
theorem lc_warmup (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : settle_warmup_to_capital M e idx = .ok e') :
    e'.last_crank_slot = e.last_crank_slot := by
  rw [settle_warmup_split] at h
  split at h
  · cases h
  · rw [← lc_warmLoss e idx]
    generalize warmLoss e idx = E at h
    unfold warmProfit at h
    by_cases hpos : (acct E idx).pnl > 0
    · rw [if_pos hpos] at h
      injection h with h; subst h
      dsimp only
      rw [lcs_setAcct, lcs_setAcct]
      split
      · split <;> (rw [lc_pay_fee]; rfl)
      · rfl
    · rw [if_neg hpos] at h
      injection h with h; subst h; rfl

/-- Helper: the maintenance-fee charge never touches the last_crank_slot. -/
theorem lc_charge_maint (e : RiskEngine) (idx now dt : Nat) :
    (charge_maintenance e idx now dt).1.last_crank_slot = e.last_crank_slot := by
  unfold charge_maintenance; dsimp only; split <;> rfl

/-- Helper: the crank maintenance charge never touches the last_crank_slot. -/
theorem lc_best_effort (M : Nat) (e e' : RiskEngine) (idx now p : Nat)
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
      rw [← h1]; exact lc_charge_maint e idx now _

/-- Helper: the crank warmup conversion never touches the last_crank_slot. -/
theorem lc_warmup_crank (M : Nat) (e : RiskEngine) (idx : Nat) :
    (settle_warmup_to_capital_for_crank M e idx).last_crank_slot = e.last_crank_slot := by
  unfold settle_warmup_to_capital_for_crank
  split
  · rename_i e' heq; exact lc_warmup M e e' idx heq
  · rfl

/-- Helper: freeing dust slots never touches the last_crank_slot. -/
theorem lc_foldl_free (l : List Nat) : ∀ e : RiskEngine, (l.foldl free_slot e).last_crank_slot = e.last_crank_slot := by
  induction l with
  | nil => intro e; rfl
  | cons i rest ih => intro e; rw [List.foldl_cons, ih]; rfl

set_option hygiene false in
macro "klc_step" : tactic => `(tactic| first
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
      | (rw [lc_warmup_crank]; assumption)
      | (rw [lc_pay_fee]; assumption)
      | (rw [lc_foldl_free]; assumption))
  | (with_reducible refine AllPost_liftStep_bind _ _ _ _ (by assumption) (fun e1 h1 => ?_)
     first
      | have := (lc_set_slot _ _ _ h1).trans (by assumption)
      | have := (lc_accrue _ _ _ _ h1).trans (by assumption)
      | have := (lc_rate _ _ _ h1).trans (by assumption)
      | have := (lc_touch _ _ _ _ h1).trans (by assumption)
      | have := (lc_mark _ _ _ _ _ h1).trans (by assumption)
      | have := (lc_mark_be _ _ _ _ _ h1).trans (by assumption)
      | have := (lc_slope _ _ _ _ h1).trans (by assumption)
      | have := (lc_warmup _ _ _ _ h1).trans (by assumption))
  | (with_reducible refine AllPost_someOr_bind _ _ _ _ _ (by assumption) (fun _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_strict _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_usedWord _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine AllPost_tryR_bind _ _ _ _ ?_ (fun _ _ _ => ?_)
     first
      | with_reducible exact fee_LC _ _ _ _ _ (by assumption)
      | with_reducible exact touch_liq_LC _ _ _ _ _ _ (by assumption)
      | with_reducible exact touch_force_LC _ _ _ _ _ _ (by assumption)
      | with_reducible exact close_core_LC _ _ _ _ _ (by assumption)
      | with_reducible exact slice_core_LC _ _ _ _ _ _ (by assumption)
      | with_reducible exact liquidate_LC _ _ _ _ _ _ (by assumption)
      | with_reducible exact AllPost_liftStep _ _ _ (by assumption) (fun e1 h1 => (lc_touch _ _ _ _ h1).trans (by assumption)))
  | (with_reducible refine AllPost_bind_post _ _ _ _ ?_ (fun _ _ _ => ?_)
     first
      | with_reducible exact fee_LC _ _ _ _ _ (by assumption)
      | with_reducible exact touch_liq_LC _ _ _ _ _ _ (by assumption)
      | with_reducible exact touch_force_LC _ _ _ _ _ _ (by assumption)
      | with_reducible exact close_core_LC _ _ _ _ _ (by assumption)
      | with_reducible exact slice_core_LC _ _ _ _ _ _ (by assumption)
      | with_reducible exact charge_fee_LC _ _ _ _ _ _ (by assumption)
      | with_reducible exact liquidate_LC _ _ _ _ _ _ (by assumption)
      | with_reducible exact crank_visit_LC _ _ _ _ _ _ _ _ (by assumption)
      | with_reducible exact crank_loop_LC _ _ _ _ _ _ _ _ (by assumption)
      | with_reducible exact gc_LC _ _ _ (by assumption)
      | with_reducible exact gc_scan_LC _ _ _ _ _ _ (by assumption)
      | with_reducible exact AllPost_pure _ _ _ (by assumption))
  | with_reducible exact fee_LC _ _ _ _ _ (by assumption)
  | with_reducible exact close_core_LC _ _ _ _ _ (by assumption)
  | with_reducible exact crank_loop_LC _ _ _ _ _ _ _ _ (by assumption)
  | with_reducible exact gc_scan_LC _ _ _ _ _ _ (by assumption)
  | split)

/-- The crank best-effort fee leaves the last_crank_slot unchanged in every outcome. -/
theorem fee_LC (M idx now V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (fee_best_effortM M idx now) E (fun e' => e'.last_crank_slot = V) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i r e' paid heq
    exact AllPost_set _ _ _ ((lc_best_effort M E e' idx now paid heq).trans h)
  · intro r e' hx; cases hx; exact h

/-- `touch_account_for_liquidation` leaves the last_crank_slot unchanged in every outcome. -/
theorem touch_liq_LC (M idx now o V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (touch_account_for_liquidation M idx now o) E (fun e' => e'.last_crank_slot = V) := by
  unfold touch_account_for_liquidation
  simp only
  repeat' klc_step

/-- `touch_account_for_force_realize` leaves the last_crank_slot unchanged in every outcome. -/
theorem touch_force_LC (M idx now o V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (touch_account_for_force_realize M idx now o) E (fun e' => e'.last_crank_slot = V) := by
  unfold touch_account_for_force_realize
  repeat' klc_step

/-- `oracle_close_position_core` leaves the last_crank_slot unchanged in every outcome. No precondition. -/
theorem close_core_LC (M idx o V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (oracle_close_position_core M idx o) E (fun e' => e'.last_crank_slot = V) := by
  unfold oracle_close_position_core
  simp only
  repeat' klc_step

/-- `oracle_close_position_slice_core` leaves the last_crank_slot unchanged in every outcome. -/
theorem slice_core_LC (M idx o c V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (oracle_close_position_slice_core M idx o c) E (fun e' => e'.last_crank_slot = V) := by
  unfold oracle_close_position_slice_core
  simp only
  repeat' klc_step

/-- `charge_liquidation_fee_delta` leaves the last_crank_slot unchanged in every outcome. -/
theorem charge_fee_LC (idx t o paid V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (charge_liquidation_fee_delta idx t o paid) E (fun e' => e'.last_crank_slot = V) := by
  unfold charge_liquidation_fee_delta
  simp only
  repeat' klc_step

/-- `liquidate_at_oracle` (`colada.rs:2242`) leaves the last_crank_slot unchanged in every outcome, with no
    precondition at all. -/
theorem liquidate_LC (M idx now o V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (liquidate_at_oracle M idx now o) E (fun e' => e'.last_crank_slot = V) := by
  unfold liquidate_at_oracle
  simp only
  repeat' klc_step

/-- One crank visit leaves the last_crank_slot unchanged in every outcome. No precondition. -/
theorem crank_visit_LC (M idx now o : Nat) (fra : Bool) (s : CrankLoop) (V : Nat) (e : RiskEngine)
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
    refine AllPost_tryR_bind _ _ _ _ (touch_force_LC M idx now o V E1 s1) ?_
    intro r E2 s2
    split
    · refine AllPost_tryR_bind _ _ _ _ (close_core_LC M idx o V E2 s2) ?_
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
    refine AllPost_tryR_bind _ _ _ _ (touch_liq_LC M idx now o V E1 s1) ?_
    intro r E2 s2
    refine AllPost_tryR_bind _ _ _ _ (close_core_LC M idx o V E2 s2) ?_
    intro r3 E3 s3
    refine AllPost_modify_bind _ _ _ _ ?_
    exact hj3 _ _ _ s3
  clear_value j4
  refine AllPost_tryR_bind _ _ _ _ (fee_LC M idx now V e h) ?_
  intro r E1 s1
  refine AllPost_tryR_bind _ _ _ _
    (AllPost_liftStep _ E1 _ s1 (fun e2 h2 => (lc_touch M E1 e2 idx h2).trans s1)) ?_
  intro r2 E2 s2
  refine AllPost_modify_bind _ _ _ _ ?_
  have s3 : (settle_warmup_to_capital_for_crank M E2 idx).last_crank_slot = V := (lc_warmup_crank M E2 idx).trans s2
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s3)
  refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx _ _ s3) ?_
  intro a E4 s4
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj4 _ _ _ s4)
  refine AllPost_tryR_bind _ _ _ _ (liquidate_LC M idx now o V E4 s4) ?_
  intro r5 E5 s5
  split
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6
  · exact hj4 _ _ _ s5
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6

/-- The crank loop leaves the last_crank_slot unchanged in every outcome, for any fuel. -/
theorem crank_loop_LC (M now o : Nat) (fra : Bool) (fuel : Nat) :
    ∀ (s : CrankLoop) (V : Nat) (E : RiskEngine), E.last_crank_slot = V →
      AllPost (crank_loop M now o fra fuel s) E (fun e' => e'.last_crank_slot = V) := by
  induction fuel with
  | zero => intro s V E h; exact AllPost_pure _ _ _ h
  | succ fuel ih =>
    intro s V E h
    simp only [crank_loop]
    repeat' (first | exact ih _ _ _ (by assumption) | klc_step)

/-- The dust scan leaves the last_crank_slot unchanged in every outcome. -/
theorem gc_scan_LC (M start : Nat) (l : List Nat) :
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
           exact AllPost_set_bind_Q _ _ _ _ ((lc_best_effort _ _ _ _ _ _ heq).trans (by assumption)) (fun _ => by
             repeat' (first | exact ih _ _ _ (by assumption) | klc_step))
         · repeat' (first | exact ih _ _ _ (by assumption) | klc_step))
      | klc_step)

/-- `garbage_collect_dust` (`colada.rs:1568`) leaves the last_crank_slot unchanged in every outcome. -/
theorem gc_LC (M V : Nat) (E : RiskEngine) (h : E.last_crank_slot = V) :
    AllPost (garbage_collect_dust M) E (fun e' => e'.last_crank_slot = V) := by
  unfold garbage_collect_dust
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_bind_post _ _ _ _ (gc_scan_LC M _ _ _ V E h) ?_
  intro l E1 h1
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_pure _ _ _ ?_
  rw [lc_foldl_free]; exact h1


theorem ok_bind {α β : Type} {m : EngM α} {f : α → EngM β} {e e' : RiskEngine} {b : β}
    (h : (m >>= f).exec e = (.ok b, e')) :
    ∃ a e1, m.exec e = (.ok a, e1) ∧ (f a).exec e1 = (.ok b, e') := by
  rw [exec_bind] at h
  split at h
  · rename_i a s hm; exact ⟨a, s, hm, h⟩
  · cases h

theorem liftStep_ok {g : RiskEngine → Result RiskEngine} {e e1 : RiskEngine} {u : Unit}
    (h : (liftStep g).exec e = (.ok u, e1)) : g e = .ok e1 := by
  unfold liftStep at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  split at h
  · rename_i e' hg; rw [exec_set] at h; cases h; exact hg
  · cases h

/-- **Harness 97 (`kani.rs:4752`), "Crank must advance last_crank_slot", for every engine, slot,
    oracle price and funding rate.** A successful `keeper_crank` leaves `last_crank_slot` at the later
    of its old value and the crank's slot: a crank never moves the freshness clock backwards, and a
    crank at a later slot always refreshes it (so the staleness gates of trades and withdrawals,
    `require_fresh_crank`, measure from the last successful crank). No precondition. -/
theorem keeper_crank_last_crank_slot (M caller now o : Nat) (rate : Int) (ap : Bool)
    {E e' : RiskEngine} {out : CrankOutcome}
    (h : EngM.toplevel (keeper_crank M caller now o rate ap) E = .ok (out, e')) :
    e'.last_crank_slot = max E.last_crank_slot now := by
  unfold EngM.toplevel at h
  split at h
  · rename_i a s hx
    cases h
    unfold keeper_crank at hx
    split at hx
    · rw [exec_bind] at hx; cases hx
    try dsimp only at hx
    obtain ⟨_, e1, h1, hx⟩ := ok_bind hx
    have l1 := lc_set_slot _ _ _ (liftStep_ok h1)
    try dsimp only at hx
    obtain ⟨_, _, hg, hx⟩ := ok_bind hx
    rw [exec_get] at hg; cases hg
    split at hx
    all_goals first
      | (obtain ⟨_, e2, h2, hx⟩ := ok_bind hx
         rw [exec_set] at h2; cases h2)
      | skip
    all_goals (
      obtain ⟨_, e3, h3, hx⟩ := ok_bind hx
      have l3 := lc_accrue _ _ _ _ (liftStep_ok h3)
      try dsimp only at l3
      try dsimp only at hx
      obtain ⟨_, e4, h4, hx⟩ := ok_bind hx
      have l4 := lc_rate _ _ _ (liftStep_ok h4)
      try dsimp only at hx
      obtain ⟨_, _, hg, hx⟩ := ok_bind hx
      rw [exec_get] at hg; cases hg
      try dsimp only at hx
      split at hx
      · rename_i hadv
        obtain ⟨_, e5, h5, hx⟩ := ok_bind hx
        have hv : e5.last_crank_slot = max E.last_crank_slot now := by
          rw [exec_set] at h5; cases h5
          simp only [decide_eq_true_eq] at hadv
          show now = _; omega
        refine (show AllPost _ e5 (fun x : RiskEngine => x.last_crank_slot = max E.last_crank_slot now)
          from ?_) _ _ hx
        repeat' klc_step
      · rename_i hadv
        have hv : e4.last_crank_slot = max E.last_crank_slot now := by
          simp only [decide_eq_true_eq] at hadv
          omega
        refine (show AllPost _ e4 (fun x : RiskEngine => x.last_crank_slot = max E.last_crank_slot now)
          from ?_) _ _ hx
        repeat' klc_step)
  · cases h

end ColadaEngine.Percolator.Kani.Q7c
