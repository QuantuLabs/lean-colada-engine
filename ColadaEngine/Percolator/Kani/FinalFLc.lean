/-
  `percolator/tests/kani.rs` harness 61 (`proof_lq4_liquidation_fee_paid_to_insurance`,
  kani.rs:3040), whole operation, for every engine state, every `MAX_ACCOUNTS`, every slot and
  every oracle price: through `liquidate_at_oracle` (`colada.rs:2242`) the insurance balance only
  ever receives (maintenance fee, fee debt swept from capital, liquidation fee); no step pays out
  of it. The walk is the one of `Kani/FinalFB.lean` (open interest), with an insurance
  postcondition in every outcome (`AllPost`: `Ok`, a late error after partial writes, a panic).
-/
import ColadaEngine.Percolator.Kani.FinalFB

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFL

/-- Insurance holds at least `K` and is a `u128`. -/
def InsI (K : Nat) (e : RiskEngine) : Prop :=
  K ≤ e.insurance_fund.balance ∧ e.insurance_fund.balance < 2 ^ 128

/-- Helper: `InsI` depends only on the insurance balance. -/
theorem insI_congr {K : Nat} {e e' : RiskEngine}
    (h : e'.insurance_fund.balance = e.insurance_fund.balance) (hI : InsI K e) : InsI K e' := by
  unfold InsI at *; rw [h]; exact hI

/-- A saturating `u128` credit never lowers a `u128` balance and stays a `u128`. -/
theorem insI_credit {K : Nat} (e : RiskEngine) (p r : Nat) (hI : InsI K e) :
    InsI K { e with insurance_fund := { balance := u128_sat_add e.insurance_fund.balance p,
                                        fee_revenue := r } } := by
  unfold InsI at *
  dsimp only
  unfold u128_sat_add satU
  split
  · omega
  · split <;> omega

/-- Helper: a saturating `u128` credit never lowers a `u128` balance. -/
theorem insB_credit {K b p : Nat} (hI : K ≤ b ∧ b < 2 ^ 128) :
    K ≤ u128_sat_add b p ∧ u128_sat_add b p < 2 ^ 128 := by
  unfold u128_sat_add satU
  split
  · omega
  · split <;> omega

/-- Helper: writing capital leaves insurance unchanged. -/
theorem ins_set_capital (e : RiskEngine) (i c : Nat) :
    (set_capital e i c).insurance_fund = e.insurance_fund := rfl

/-- Helper: writing PnL leaves insurance unchanged. -/
theorem ins_set_pnl (e : RiskEngine) (i : Nat) (p : Int) :
    (set_pnl e i p).insurance_fund = e.insurance_fund := rfl

/-- Helper: writing an account leaves insurance unchanged. -/
theorem ins_setAcct (e : RiskEngine) (i : Nat) (a : Account) :
    (setAcct e i a).insurance_fund = e.insurance_fund := rfl

/-! ## Per-step frames -/

/-- Helper: the clock write leaves insurance unchanged. -/
theorem ins_set_slot (e e' : RiskEngine) (now : Nat) (h : set_current_slot_monotonic e now = .ok e') :
    e'.insurance_fund = e.insurance_fund := by
  unfold set_current_slot_monotonic at h; vpure

/-- Helper: funding settlement of one account leaves insurance unchanged. -/
theorem ins_touch (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : touch_account M e idx = .ok e') :
    e'.insurance_fund = e.insurance_fund := by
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

/-- Helper: the warmup slope update leaves insurance unchanged. -/
theorem ins_slope (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : update_warmup_slope M e idx = .ok e') :
    e'.insurance_fund = e.insurance_fund := by
  unfold update_warmup_slope at h; vpure

/-- Helper: best-effort mark settlement leaves insurance unchanged. -/
theorem ins_mark_be (M : Nat) (e e' : RiskEngine) (idx o : Nat)
    (h : settle_mark_to_oracle_best_effort M e idx o = .ok e') :
    e'.insurance_fund = e.insurance_fund := by
  unfold settle_mark_to_oracle_best_effort at h; vpure

/-- Helper: sweeping fee debt from capital only credits insurance. -/
theorem insI_pay_fee {K : Nat} (e : RiskEngine) (idx : Nat) (hI : InsI K e) :
    InsI K (pay_fee_debt_from_capital e idx) := by
  unfold pay_fee_debt_from_capital; dsimp only; split
  · split
    · exact insI_congr rfl (insI_credit _ _ _ (insI_congr rfl hI))
    · exact hI
  · exact hI

/-- Helper: the loss half of warmup settlement leaves insurance unchanged. -/
theorem ins_warmLoss (e : RiskEngine) (idx : Nat) :
    (warmLoss e idx).insurance_fund = e.insurance_fund := by
  unfold warmLoss; dsimp only; split
  · split <;> (try split) <;> rfl
  · rfl

/-- Helper: warmup settlement (`colada.rs:3490`) only credits insurance. -/
theorem insI_warmup {K M : Nat} (e e' : RiskEngine) (idx : Nat) (hI : InsI K e)
    (h : KeeperLocal.settle_warmup_to_capital M e idx = .ok e') : InsI K e' := by
  rw [settle_warmup_split] at h
  split at h
  · cases h
  · have hL : InsI K (warmLoss e idx) := insI_congr (by rw [ins_warmLoss]) hI
    generalize warmLoss e idx = E at h hL
    unfold warmProfit at h
    by_cases hpos : (acct E idx).pnl > 0
    · rw [if_pos hpos] at h
      injection h with h; subst h
      dsimp only
      unfold InsI
      rw [ins_setAcct, ins_setAcct]
      split
      · split
        · exact insI_pay_fee _ _ (insI_congr rfl hL)
        · exact insI_pay_fee _ _ (insI_congr rfl hL)
      · exact hL
    · rw [if_neg hpos] at h
      injection h with h; subst h; exact hL

/-- Helper: the maintenance charge only credits insurance. -/
theorem insI_charge_maint {K : Nat} (e : RiskEngine) (idx now dt : Nat) (hI : InsI K e) :
    InsI K (charge_maintenance e idx now dt).1 := by
  unfold charge_maintenance; dsimp only; split
  · unfold InsI at *
    simp only [ins_setAcct, ins_set_capital]
    exact insB_credit hI
  · exact insI_congr rfl hI

/-- Helper: the best-effort maintenance charge only credits insurance. -/
theorem insI_best_effort {K M : Nat} (e e' : RiskEngine) (idx now p : Nat) (hI : InsI K e)
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', p)) : InsI K e' := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with h; cases h; exact hI
    · injection h with h
      have h1 := congrArg Prod.fst h
      simp only at h1
      rw [← h1]; exact insI_charge_maint e idx now _ hI

/-- Walk an engine-method body keeping `InsI K` in every outcome. -/
macro "kins_step" : tactic => `(tactic| first
  | (with_reducible refine AllPost_throw_bind _ _ _ _ (by assumption))
  | (with_reducible refine AllPost_pure _ _ _ (by assumption))
  | (with_reducible show AllPost (throwR _) _ _
     intro r e' hx; cases hx; assumption)
  | (with_reducible refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine AllPost_get_bind _ _ _ ?_)
  | (with_reducible refine AllPost_set_bind_Q _ _ _ _ ?_ (fun _ => ?_)
     first
      | exact insI_congr rfl (by assumption)
      | exact insI_credit _ _ _ (insI_congr rfl (by assumption)))
  | (with_reducible refine AllPost_set _ _ _ ?_
     first
      | exact insI_congr rfl (by assumption)
      | exact insI_credit _ _ _ (insI_congr rfl (by assumption)))
  | (with_reducible refine AllPost_modify_bind_Q _ _ _ _ ?_ (fun _ => ?_)
     exact insI_congr rfl (by assumption))
  | (with_reducible refine AllPost_liftStep_bind _ _ _ _ (by assumption) (fun e1 h1 => ?_)
     first
      | have := insI_congr (congrArg (·.balance) (ins_set_slot _ _ _ h1)) (by assumption)
      | have := insI_congr (congrArg (·.balance) (ins_touch _ _ _ _ h1)) (by assumption)
      | have := insI_congr (congrArg (·.balance) (ins_mark_be _ _ _ _ _ h1)) (by assumption)
      | have := insI_congr (congrArg (·.balance) (ins_slope _ _ _ _ h1)) (by assumption)
      | have := insI_warmup _ _ _ (by assumption) h1)
  | (with_reducible refine AllPost_someOr_bind _ _ _ _ _ (by assumption) (fun _ hso => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_strict _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | split)

/-- Helper: the best-effort fee step keeps `InsI` in every outcome. -/
theorem fee_Ins (M idx now K : Nat) (E : RiskEngine) (h : InsI K E) :
    AllPost (fee_best_effortM M idx now) E (InsI K) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i r e' paid heq
    exact AllPost_set _ _ _ (insI_best_effort E e' idx now paid h heq)
  · intro r e' hx; cases hx; exact h

/-- Helper: `touch_account_for_liquidation` keeps `InsI` in every outcome. -/
theorem touch_liq_Ins (M idx now o K : Nat) (E : RiskEngine) (h : InsI K E) :
    AllPost (touch_account_for_liquidation M idx now o) E (InsI K) := by
  unfold touch_account_for_liquidation
  simp only
  repeat' (first
    | kins_step
    | exact fee_Ins _ _ _ _ _ (by assumption)
    | refine AllPost_bind_post _ _ _ _ (fee_Ins _ _ _ _ _ (by assumption)) (fun _ _ _ => ?_))

/-- Helper: the tail of a close keeps `InsI` in every outcome. -/
theorem closeTail_Ins (M idx ab : Nat) (mk : Int) (cb K : Nat) (E : RiskEngine) (h : InsI K E) :
    AllPost (closeTail M idx ab mk cb) E (InsI K) := by
  unfold closeTail
  repeat' kins_step

/-- Helper: the writes of a whole close after the mark keep `InsI`. -/
theorem closeRest_Ins (M idx o : Nat) (e : RiskEngine) (pos : Int) (ab cb : Nat) (mk : Int) (K : Nat)
    (E : RiskEngine) (h : InsI K E) (_he : InsI K e) :
    AllPost (closeRest M idx o e pos ab cb mk) E (InsI K) := by
  unfold closeRest
  repeat' (first
    | kins_step
    | exact closeTail_Ins _ _ _ _ _ _ _ (by assumption))

/-- Helper: `oracle_close_position_core` keeps `InsI` in every outcome. -/
theorem close_core_Ins (M idx o K : Nat) (E : RiskEngine) (h : InsI K E) :
    AllPost (oracle_close_position_core M idx o) E (InsI K) := by
  rw [close_core_split]
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ h) (fun _ => ?_)
  exact closeRest_Ins _ _ _ _ _ _ _ _ _ _ h h

/-- Helper: the writes of a partial close after the mark keep `InsI`. -/
theorem sliceRest_Ins (M idx o c : Nat) (e : RiskEngine) (pos : Int) (cur cb : Nat) (mk : Int) (K : Nat)
    (E : RiskEngine) (h : InsI K E) (_he : InsI K e) :
    AllPost (sliceRest M idx o c e pos cur cb mk) E (InsI K) := by
  unfold sliceRest
  repeat' (first
    | kins_step
    | exact closeTail_Ins _ _ _ _ _ _ _ (by assumption))

/-- Helper: `oracle_close_position_slice_core` keeps `InsI` in every outcome. -/
theorem slice_core_Ins (M idx o c K : Nat) (E : RiskEngine) (h : InsI K E) :
    AllPost (oracle_close_position_slice_core M idx o c) E (InsI K) := by
  rw [slice_core_split]
  refine AllPost_get_bind _ _ _ ?_
  dsimp only
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ h) (fun _ => ?_)
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · first
      | exact close_core_Ins _ _ _ _ _ h
      | exact AllPost_bind_post _ _ _ _ (close_core_Ins _ _ _ _ _ h) (fun _ _ h' => AllPost_pure _ _ _ h')
  · exact sliceRest_Ins _ _ _ _ _ _ _ _ _ _ _ h h

/-- Helper: `charge_liquidation_fee_delta` keeps `InsI` in every outcome. -/
theorem charge_fee_Ins (idx t o paid K : Nat) (E : RiskEngine) (h : InsI K E) :
    AllPost (charge_liquidation_fee_delta idx t o paid) E (InsI K) := by
  unfold charge_liquidation_fee_delta
  simp only
  repeat' kins_step

/-- Helper: `liquidate_at_oracle` keeps `InsI K` in every outcome. -/
theorem liquidate_Ins (M idx now o K : Nat) (e : RiskEngine) (h : InsI K e) :
    AllPost (liquidate_at_oracle M idx now o) e (InsI K) := by
  unfold liquidate_at_oracle
  refine AllPost_liftStep_bind _ _ _ _ h ?_
  intro e1 h1
  have s1 := insI_congr (congrArg (·.balance) (ins_set_slot _ _ _ h1)) h
  refine AllPost_get_bind _ _ _ ?_
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ s1) (fun _ => ?_)
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_throw_bind _ _ _ _ s1) (fun _ => ?_)
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ s1) (fun _ => ?_)
  refine AllPost_bind_post _ _ _ _ (touch_liq_Ins M idx now o K e1 s1) ?_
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
  have hj2 : ∀ u a b E4, InsI K E4 → AllPost (j2 u a b) E4 (InsI K) := by
    intro u a b E4 s4
    simp only [j2]
    refine AllPost_modify_bind _ _ _ _ ?_
    exact AllPost_pure _ _ _ (insI_congr rfl s4)
  have hj : ∀ out E', InsI K E' → AllPost (j out) E' (InsI K) := by
    intro outcome E' sE
    simp only [j]
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ sE) (fun _ => ?_)
    show AllPost (charge_liquidation_fee_delta _ _ _ _ >>= _) _ _
    refine AllPost_bind_post _ _ _ _ (charge_fee_Ins idx _ o 0 K E' sE) ?_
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
    refine AllPost_bind_post _ _ _ _ (close_core_Ins M idx o K E3 s3) ?_
    intro fb E5 s5
    show AllPost (if _ then _ else _) _ _
    refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
    rotate_left
    · exact hj2 () outcome.abs_pos fee E5 s5
    show AllPost (charge_liquidation_fee_delta _ _ _ _ >>= _) _ _
    refine AllPost_bind_post _ _ _ _ (charge_fee_Ins idx _ o _ K E5 s5) ?_
    intro x E6 s6
    exact hj2 () (u128_sat_add outcome.abs_pos fb.abs_pos) x E6 s6
  show AllPost (if _ then _ else _) _ _
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · refine AllPost_bind_post _ _ _ _ (close_core_Ins M idx o K e2 s2) ?_
    intro out E' sE
    exact hj out E' sE
  · refine AllPost_tryR_bind _ _ _ _ (slice_core_Ins M idx o c K e2 s2) ?_
    intro r E' sE
    split
    · refine AllPost_bind_post _ _ _ _ (AllPost_pure _ _ _ sE) ?_
      intro out E'' sE'
      exact hj out E'' sE'
    · refine AllPost_bind_post _ _ _ _ (close_core_Ins M idx o K E' sE) ?_
      intro out E'' sE'
      exact hj out E'' sE'
    · exact AllPost_throw_bind _ _ _ _ sE

/-- **A liquidation never draws on the insurance fund** (harness 61, whole operation, every
    state): whatever `liquidate_at_oracle` does — nothing, a partial close, a full close, the
    fallback close, any number of fee charges — and in every outcome (`Ok`, an error returned
    after partial writes, a panic), the insurance balance afterwards is at least what it was
    before. Every write to insurance on the way is a credit (maintenance fee and fee debt swept
    from the account's capital, `colada.rs:1257`, `1319`; liquidation fee, `colada.rs:2011`); a
    loss the account cannot cover is written off against its PnL (`colada.rs:2223`), never paid
    by insurance. With `kani61_fee_to_insurance_sanitized` (FinalFBb: the first fee charge moves
    exactly `min(min(fee, cap), capital)`), insurance ends at least that fee above its start.
    Precondition: the insurance balance is a `u128` (the field type of `insurance_fund.balance`). -/
theorem kani61_insurance_never_decreases (M idx now o : Nat) (e : RiskEngine)
    (hb : e.insurance_fund.balance < 2 ^ 128) :
    AllPost (liquidate_at_oracle M idx now o) e
      (fun e' => e.insurance_fund.balance ≤ e'.insurance_fund.balance) :=
  AllPost_weaken _ _ _ _ (liquidate_Ins M idx now o _ e ⟨Nat.le_refl _, hb⟩) (fun _ hx => hx.1)

end KaniFL
end ColadaEngine.Percolator
