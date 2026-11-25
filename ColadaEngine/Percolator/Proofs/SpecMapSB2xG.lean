/-
  Goals.1 of `percolator/spec.md` ("one account's insolvency MUST NOT directly reduce any other
  account's protected principal") for liquidation and the crank: `liquidate_at_oracle`
  (`colada.rs:2242`) and one crank visit (`colada.rs:1773–1858`) write no account other than the
  one they act on, in every outcome. Built on the one-slot frame `FrP` of `Kani/FinalFLe.lean`.
  The clause map is `docs/SPEC_MAP_SB.md`.
-/
import ColadaEngine.Percolator.Kani.FinalFLe
import ColadaEngine.Percolator.Kani.FinalFLc

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFL

theorem closeRest_Fr2 (M idx o : Nat) (e : RiskEngine) (pos : Int) (ab cb : Nat) (mk : Int) (E0 : RiskEngine)
    (E : RiskEngine) (_h : FrP idx E0 E) (he : FrP idx E0 e) :
    AllPost (closeRest M idx o e pos ab cb mk) E (FrP idx E0) := by
  unfold closeRest
  have sX := frP_setAcct { acct (set_pnl e idx (i128_sat_add (acct e idx).pnl mk)) idx with
    position_size := 0, entry_price := o } (frP_set_pnl (i128_sat_add (acct e idx).pnl mk) he)
  refine AllPost_set_bind _ _ _ _ sX ?_
  refine AllPost_someOr_bind _ _ _ _ _ sX ?_
  intro oi _
  refine AllPost_set_bind _ _ _ _ (frP_congr rfl rfl rfl sX) ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine AllPost_someOr_bind _ _ _ _ _ (frP_congr rfl rfl rfl sX) ?_
    intro n _
    refine AllPost_set_bind _ _ _ _ (frP_congr rfl rfl rfl sX) ?_
    refine AllPost_get_bind _ _ _ ?_
    refine AllPost_someOr_bind _ _ _ _ _ (frP_congr rfl rfl rfl sX) ?_
    intro sm _
    refine AllPost_set_bind _ _ _ _ (frP_congr rfl rfl rfl sX) ?_
    exact closeTail_Fr _ _ _ _ _ _ _ (frP_congr rfl rfl rfl sX)
  · exact closeTail_Fr _ _ _ _ _ _ _ (frP_congr rfl rfl rfl sX)

theorem close_core_Fr2 (M idx o : Nat) (E0 E : RiskEngine) (h : FrP idx E0 E) :
    AllPost (oracle_close_position_core M idx o) E (FrP idx E0) := by
  rw [close_core_split]
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ h) (fun _ => ?_)
  exact closeRest_Fr2 _ _ _ _ _ _ _ _ _ _ h h

theorem sliceRest_Fr2 (M idx o c : Nat) (e : RiskEngine) (pos : Int) (cur cb : Nat) (mk : Int) (E0 : RiskEngine)
    (E : RiskEngine) (_h : FrP idx E0 E) (he : FrP idx E0 e) :
    AllPost (sliceRest M idx o c e pos cur cb mk) E (FrP idx E0) := by
  unfold sliceRest
  have sX := frP_setAcct { acct (set_pnl e idx (i128_sat_add (acct e idx).pnl mk)) idx with
    position_size := if pos > 0 then ((u128_sat_sub cur c : Nat) : Int) else -((u128_sat_sub cur c : Nat) : Int) }
    (frP_set_pnl (i128_sat_add (acct e idx).pnl mk) he)
  refine AllPost_set_bind _ _ _ _ sX ?_
  refine AllPost_someOr_bind _ _ _ _ _ sX ?_
  intro oi _
  refine AllPost_set_bind _ _ _ _ (frP_congr rfl rfl rfl sX) ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine AllPost_someOr_bind _ _ _ _ _ (frP_congr rfl rfl rfl sX) ?_
    intro n _
    refine AllPost_set_bind _ _ _ _ (frP_congr rfl rfl rfl sX) ?_
    refine AllPost_get_bind _ _ _ ?_
    refine AllPost_someOr_bind _ _ _ _ _ (frP_congr rfl rfl rfl sX) ?_
    intro sm _
    refine AllPost_set_bind _ _ _ _ (frP_congr rfl rfl rfl sX) ?_
    exact closeTail_Fr _ _ _ _ _ _ _ (frP_congr rfl rfl rfl sX)
  · exact closeTail_Fr _ _ _ _ _ _ _ (frP_congr rfl rfl rfl sX)

theorem slice_core_Fr2 (M idx o c : Nat) (E0 E : RiskEngine) (h : FrP idx E0 E) :
    AllPost (oracle_close_position_slice_core M idx o c) E (FrP idx E0) := by
  rw [slice_core_split]
  refine AllPost_get_bind _ _ _ ?_
  dsimp only
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ h) (fun _ => ?_)
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · first
      | exact close_core_Fr2 _ _ _ _ _ h
      | exact AllPost_bind_post _ _ _ _ (close_core_Fr2 _ _ _ _ _ h) (fun _ _ h' => AllPost_pure _ _ _ h')
  · exact sliceRest_Fr2 _ _ _ _ _ _ _ _ _ _ _ h h

/-- **Goals.1, liquidation.** `liquidate_at_oracle` (`colada.rs:2242`) writes no account other
    than the liquidated slot `idx` and leaves the occupancy bitmap and the global funding index
    unchanged, in every outcome (`Ok`, an error after partial writes, a panic), for every state,
    slot, clock and oracle price: liquidating an insolvent account never touches another
    account's protected principal; its uncovered loss is written off against its own PnL. -/
theorem liquidate_Fr2 (M idx now o : Nat) (E0 e : RiskEngine) (h : FrP idx E0 e) :
    AllPost (liquidate_at_oracle M idx now o) e (FrP idx E0) := by
  unfold liquidate_at_oracle
  refine AllPost_liftStep_bind _ _ _ _ h ?_
  intro e1 h1
  have s1 := frP_set_slot h h1
  refine AllPost_get_bind _ _ _ ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ s1) (fun _ => ?_)
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_throw_bind _ _ _ _ s1) (fun _ => ?_)
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ s1) (fun _ => ?_)
  refine AllPost_bind_post _ _ _ _ (touch_liq_Fr M idx now o E0 e1 s1) ?_
  intro _ e2 s2
  refine AllPost_get_bind _ _ _ ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ s2) (fun _ => ?_)
  split
  rename_i c full _
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ s2) (fun _ => ?_)
  lift_lets
  intro j2 j
  have hj2 : ∀ u a b E4, FrP idx E0 E4 → AllPost (j2 u a b) E4 (FrP idx E0) := by
    intro u a b E4 s4
    simp only [j2]
    refine AllPost_modify_bind _ _ _ _ ?_
    exact AllPost_pure _ _ _ (frP_congr rfl rfl rfl s4)
  have hj : ∀ out E', FrP idx E0 E' → AllPost (j out) E' (FrP idx E0) := by
    intro outcome E' sE
    simp only [j]
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ sE) (fun _ => ?_)
    show AllPost (charge_liquidation_fee_delta _ _ _ _ >>= _) _ _
    refine AllPost_bind_post _ _ _ _ (charge_fee_Fr idx _ o 0 E0 E' sE) ?_
    intro fee E3 s3
    refine AllPost_get_bind _ _ _ ?_
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    rotate_left
    · exact hj2 () outcome.abs_pos fee E3 s3
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    rotate_left
    · exact hj2 () outcome.abs_pos fee E3 s3
    refine AllPost_bind_post _ _ _ _ (close_core_Fr2 M idx o E0 E3 s3) ?_
    intro fb E5 s5
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    rotate_left
    · exact hj2 () outcome.abs_pos fee E5 s5
    show AllPost (charge_liquidation_fee_delta _ _ _ _ >>= _) _ _
    refine AllPost_bind_post _ _ _ _ (charge_fee_Fr idx _ o _ E0 E5 s5) ?_
    intro x E6 s6
    exact hj2 () (u128_sat_add outcome.abs_pos fb.abs_pos) x E6 s6
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine AllPost_bind_post _ _ _ _ (close_core_Fr2 M idx o E0 e2 s2) ?_
    intro out E' sE
    exact hj out E' sE
  · refine AllPost_tryR_bind _ _ _ _ (slice_core_Fr2 M idx o c E0 e2 s2) ?_
    intro r E' sE
    split
    · refine AllPost_bind_post _ _ _ _ (AllPost_pure _ _ _ sE) ?_
      intro out E'' sE'
      exact hj out E'' sE'
    · refine AllPost_bind_post _ _ _ _ (close_core_Fr2 M idx o E0 E' sE) ?_
      intro out E'' sE'
      exact hj out E'' sE'
    · exact AllPost_throw_bind _ _ _ _ sE


/-- Helper: the crank's warmup settlement of slot `idx` keeps `FrP`. -/
theorem frP_warmup_crank {M idx : Nat} {E0 e : RiskEngine} (hP : FrP idx E0 e) :
    FrP idx E0 (settle_warmup_to_capital_for_crank M e idx) := by
  unfold settle_warmup_to_capital_for_crank
  split
  · rename_i e' heq; exact frP_warmup hP heq
  · exact hP

/-- Helper: the strict mark settlement of slot `idx` keeps `FrP`. -/
theorem frP_mark {M idx o : Nat} {E0 e e' : RiskEngine} (hP : FrP idx E0 e)
    (h : settle_mark_to_oracle M e idx o = .ok e') : FrP idx E0 e' := by
  unfold settle_mark_to_oracle at h
  split at h
  · cases h
  · split at h
    · injection h with h; subst h; exact frP_setAcct _ hP
    · split at h
      · cases h
      · split at h
        · cases h
        · injection h with h; subst h; exact frP_setAcct _ (frP_set_pnl _ hP)

/-- `touch_account_for_force_realize` writes no account other than `idx`, in every outcome. -/
theorem touch_force_Fr (M idx now o : Nat) (E0 E : RiskEngine) (h : FrP idx E0 E) :
    AllPost (touch_account_for_force_realize M idx now o) E (FrP idx E0) := by
  unfold touch_account_for_force_realize
  repeat' (first
    | (refine AllPost_liftStep_bind _ _ _ _ (by assumption) (fun e1 h1 => ?_)
       have := frP_mark (by assumption) h1)
    | kfr_step
    | exact fee_Fr _ _ _ _ _ (by assumption)
    | refine AllPost_bind_post _ _ _ _ (fee_Fr _ _ _ _ _ (by assumption)) (fun _ _ _ => ?_))

/-- **Goals.1, crank.** One visit of the crank to slot `idx` (`colada.rs:1773–1858`: maintenance
    fee, funding, warmup, liquidation, dust or force-realize close) writes no account other than
    `idx` and leaves the occupancy bitmap and the global funding index unchanged, in every
    outcome (`Ok`, an error after partial writes, a panic), for every state: an insolvent
    account visited by the crank cannot move any other account's capital, PnL or position. -/
theorem crank_visit_Fr (M idx now o : Nat) (fra : Bool) (s : CrankLoop) (E0 e : RiskEngine)
    (h : FrP idx E0 e) : AllPost (crank_visit M idx now o fra s) e (FrP idx E0) := by
  unfold crank_visit
  lift_lets
  intro j1 j2 j3
  have hj2 : ∀ u s E, FrP idx E0 E → AllPost (j2 u s) E (FrP idx E0) := by
    intro u s E sE
    simp only [j2]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E' sE'
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => AllPost_pure _ _ _ sE')
    refine AllPost_modify_bind _ _ _ _ ?_
    exact AllPost_pure _ _ _ sE'
  clear_value j2
  have hj3 : ∀ u s E, FrP idx E0 E → AllPost (j3 u s) E (FrP idx E0) := by
    intro u s E sE
    simp only [j3]
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ sE)
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E1 s1
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ s1)
    refine AllPost_tryR_bind _ _ _ _ (touch_force_Fr M idx now o E0 E1 s1) ?_
    intro r E2 s2
    split
    · refine AllPost_tryR_bind _ _ _ _ (close_core_Fr2 M idx o E0 E2 s2) ?_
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
  have hj4 : ∀ u s E, FrP idx E0 E → AllPost (j4 u s) E (FrP idx E0) := by
    intro u s E sE
    simp only [j4]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx E _ sE) ?_
    intro a E1 s1
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s1)
    refine AllPost_get_bind _ _ _ ?_
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s1)
    refine AllPost_tryR_bind _ _ _ _ (touch_liq_Fr M idx now o E0 E1 s1) ?_
    intro r E2 s2
    refine AllPost_tryR_bind _ _ _ _ (close_core_Fr2 M idx o E0 E2 s2) ?_
    intro r3 E3 s3
    refine AllPost_modify_bind _ _ _ _ ?_
    exact hj3 _ _ _ s3
  clear_value j4
  refine AllPost_tryR_bind _ _ _ _ (fee_Fr M idx now E0 e h) ?_
  intro r E1 s1
  refine AllPost_tryR_bind _ _ _ _
    (AllPost_liftStep _ E1 _ s1 (fun e2 h2 => frP_touch s1 h2)) ?_
  intro r2 E2 s2
  refine AllPost_modify_bind _ _ _ _ ?_
  have s3 : FrP idx E0 (settle_warmup_to_capital_for_crank M E2 idx) := frP_warmup_crank s2
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s3)
  refine AllPost_bind_post _ _ _ _ (AllPost_accountAt idx _ _ s3) ?_
  intro a E4 s4
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj4 _ _ _ s4)
  refine AllPost_tryR_bind _ _ _ _ (liquidate_Fr2 M idx now o E0 E4 s4) ?_
  intro r5 E5 s5
  split
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6
  · exact hj4 _ _ _ s5
  · refine AllPost_bind_post _ _ _ _ (AllPost_strict _ E5 _ s5) ?_
    intro n E6 s6
    exact hj4 _ _ _ s6


end KaniFL
end ColadaEngine.Percolator
