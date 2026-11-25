/-
  `percolator/tests/kani.rs` harnesses 58 and 60 (`proof_lq1_…`, `proof_lq3a_…`): open interest
  through `liquidate_at_oracle` (`colada.rs:2242`), for every engine state, every `MAX_ACCOUNTS`,
  every slot and every oracle price. Every theorem is about the liquidation model of
  `Percolator/Liquidation.lean` that the trace replay runs.
-/
import ColadaEngine.Percolator.Kani.Part2Q5

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFB

/-! ## Per-step frames: no step other than a close writes `total_open_interest` -/

/-- Helper: the clock write leaves open interest unchanged. -/
theorem oi_set_slot (e e' : RiskEngine) (now : Nat) (h : set_current_slot_monotonic e now = .ok e') :
    e'.total_open_interest = e.total_open_interest := by
  unfold set_current_slot_monotonic at h; vpure

/-- Helper: funding settlement of one account leaves open interest unchanged. -/
theorem oi_touch (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : touch_account M e idx = .ok e') :
    e'.total_open_interest = e.total_open_interest := by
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

/-- Helper: the warmup slope update leaves open interest unchanged. -/
theorem oi_slope (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : update_warmup_slope M e idx = .ok e') :
    e'.total_open_interest = e.total_open_interest := by
  unfold update_warmup_slope at h; vpure

/-- Helper: writing an account leaves open interest unchanged. -/
theorem oi_setAcct (e : RiskEngine) (i : Nat) (a : Account) :
    (setAcct e i a).total_open_interest = e.total_open_interest := rfl

/-- Helper: paying fee debt from capital leaves open interest unchanged. -/
theorem oi_pay_fee (e : RiskEngine) (idx : Nat) :
    (pay_fee_debt_from_capital e idx).total_open_interest = e.total_open_interest := by
  unfold pay_fee_debt_from_capital; dsimp only; split
  · split <;> rfl
  · rfl

/-- Helper: the loss half of warmup settlement leaves open interest unchanged. -/
theorem oi_warmLoss (e : RiskEngine) (idx : Nat) :
    (warmLoss e idx).total_open_interest = e.total_open_interest := by
  unfold warmLoss; dsimp only; split
  · split <;> (try split) <;> rfl
  · rfl

/-- Helper: warmup settlement (`colada.rs:3490`) leaves open interest unchanged. -/
theorem oi_warmup (M : Nat) (e e' : RiskEngine) (idx : Nat)
    (h : KeeperLocal.settle_warmup_to_capital M e idx = .ok e') :
    e'.total_open_interest = e.total_open_interest := by
  rw [settle_warmup_split] at h
  split at h
  · cases h
  · rw [← oi_warmLoss e idx]
    generalize warmLoss e idx = E at h
    unfold warmProfit at h
    by_cases hpos : (acct E idx).pnl > 0
    · rw [if_pos hpos] at h
      injection h with h; subst h
      dsimp only
      rw [oi_setAcct, oi_setAcct]
      split
      · split <;> (rw [oi_pay_fee]; rfl)
      · rfl
    · rw [if_neg hpos] at h
      injection h with h; subst h; rfl

/-- Helper: best-effort mark settlement leaves open interest unchanged. -/
theorem oi_mark_be (M : Nat) (e e' : RiskEngine) (idx o : Nat)
    (h : settle_mark_to_oracle_best_effort M e idx o = .ok e') :
    e'.total_open_interest = e.total_open_interest := by
  unfold settle_mark_to_oracle_best_effort at h; vpure

/-- Helper: the maintenance charge leaves open interest unchanged. -/
theorem oi_charge_maint (e : RiskEngine) (idx now dt : Nat) :
    (charge_maintenance e idx now dt).1.total_open_interest = e.total_open_interest := by
  unfold charge_maintenance; dsimp only; split <;> rfl

/-- Helper: the crank's best-effort maintenance charge leaves open interest unchanged. -/
theorem oi_best_effort (M : Nat) (e e' : RiskEngine) (idx now p : Nat)
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', p)) :
    e'.total_open_interest = e.total_open_interest := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with h; cases h; rfl
    · injection h with h
      have h1 := congrArg Prod.fst h
      simp only at h1
      rw [← h1]; exact oi_charge_maint e idx now _

/-- Helper: a checked `u128` subtraction never returns more than its first operand. -/
theorem checked_sub_le {a b r : Nat} (h : u128_checked_sub a b = some r) : r + b = a := by
  unfold u128_checked_sub chkU at h
  split at h
  · injection h with h; omega
  · cases h

/-- Walk an engine-method body keeping `total_open_interest ≤ K` in every outcome. -/
macro "koi_step" : tactic => `(tactic| first
  | (with_reducible refine AllPost_throw_bind _ _ _ _ (by assumption))
  | (with_reducible refine AllPost_pure _ _ _ (by assumption))
  | (with_reducible show AllPost (throwR _) _ _
     intro r e' hx; cases hx; assumption)
  | (with_reducible refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine AllPost_get_bind _ _ _ ?_)
  | (with_reducible refine AllPost_set_bind_Q _ _ _ _ ?_ (fun _ => ?_)
     first
      | assumption
      | (dsimp only; assumption)
      | (dsimp only [set_capital, setAcct, set_pnl]; assumption)
      | (dsimp only; omega))
  | (with_reducible refine AllPost_set _ _ _ ?_
     first
      | assumption
      | (dsimp only; assumption)
      | (dsimp only [set_capital, setAcct, set_pnl]; assumption)
      | (dsimp only; omega))
  | (with_reducible refine AllPost_modify_bind_Q _ _ _ _ ?_ (fun _ => ?_)
     first
      | assumption
      | (dsimp only; assumption))
  | (with_reducible refine AllPost_liftStep_bind _ _ _ _ (by assumption) (fun e1 h1 => ?_)
     first
      | have := Nat.le_trans (Nat.le_of_eq (oi_set_slot _ _ _ h1)) (by assumption)
      | have := Nat.le_trans (Nat.le_of_eq (oi_touch _ _ _ _ h1)) (by assumption)
      | have := Nat.le_trans (Nat.le_of_eq (oi_mark_be _ _ _ _ _ h1)) (by assumption)
      | have := Nat.le_trans (Nat.le_of_eq (oi_slope _ _ _ _ h1)) (by assumption)
      | have := Nat.le_trans (Nat.le_of_eq (oi_warmup _ _ _ _ h1)) (by assumption))
  | (with_reducible refine AllPost_someOr_bind _ _ _ _ _ (by assumption) (fun _ hso => ?_)
     try have := checked_sub_le hso)
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_strict _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | split)

/-- Helper: the crank's best-effort fee step never raises open interest, in any outcome. -/
theorem fee_OI (M idx now K : Nat) (E : RiskEngine) (h : E.total_open_interest ≤ K) :
    AllPost (fee_best_effortM M idx now) E (fun e' => e'.total_open_interest ≤ K) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i r e' paid heq
    exact AllPost_set _ _ _ (Nat.le_trans (Nat.le_of_eq (oi_best_effort M E e' idx now paid heq)) h)
  · intro r e' hx; cases hx; exact h

/-- Helper: `touch_account_for_liquidation` never raises open interest, in any outcome. -/
theorem touch_liq_OI (M idx now o K : Nat) (E : RiskEngine) (h : E.total_open_interest ≤ K) :
    AllPost (touch_account_for_liquidation M idx now o) E (fun e' => e'.total_open_interest ≤ K) := by
  unfold touch_account_for_liquidation
  simp only
  repeat' (first
    | koi_step
    | exact fee_OI _ _ _ _ _ (by assumption)
    | refine AllPost_bind_post _ _ _ _ (fee_OI _ _ _ _ _ (by assumption)) (fun _ _ _ => ?_))

/-- Helper: the tail of a close (warmup settlement, negative-PnL write-off) never raises open
    interest, in any outcome. -/
theorem closeTail_OI (M idx ab : Nat) (mk : Int) (cb K : Nat) (E : RiskEngine)
    (h : E.total_open_interest ≤ K) :
    AllPost (closeTail M idx ab mk cb) E (fun e' => e'.total_open_interest ≤ K) := by
  unfold closeTail
  repeat' koi_step

/-- Helper: the writes of a whole close after the mark never raise open interest. -/
theorem closeRest_OI (M idx o : Nat) (e : RiskEngine) (pos : Int) (ab cb : Nat) (mk : Int) (K : Nat)
    (E : RiskEngine) (h : E.total_open_interest ≤ K) (he : e.total_open_interest ≤ K) :
    AllPost (closeRest M idx o e pos ab cb mk) E (fun e' => e'.total_open_interest ≤ K) := by
  unfold closeRest
  repeat' (first
    | koi_step
    | exact closeTail_OI _ _ _ _ _ _ _ (by assumption))

/-- Helper: `oracle_close_position_core` never raises open interest, in any outcome. -/
theorem close_core_OI (M idx o K : Nat) (E : RiskEngine) (h : E.total_open_interest ≤ K) :
    AllPost (oracle_close_position_core M idx o) E (fun e' => e'.total_open_interest ≤ K) := by
  rw [close_core_split]
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ h) (fun _ => ?_)
  exact closeRest_OI _ _ _ _ _ _ _ _ _ _ h h

/-- Helper: the writes of a partial close after the mark never raise open interest. -/
theorem sliceRest_OI (M idx o c : Nat) (e : RiskEngine) (pos : Int) (cur cb : Nat) (mk : Int) (K : Nat)
    (E : RiskEngine) (h : E.total_open_interest ≤ K) (he : e.total_open_interest ≤ K) :
    AllPost (sliceRest M idx o c e pos cur cb mk) E (fun e' => e'.total_open_interest ≤ K) := by
  unfold sliceRest
  repeat' (first
    | koi_step
    | exact closeTail_OI _ _ _ _ _ _ _ (by assumption))

/-- Helper: `oracle_close_position_slice_core` never raises open interest, in any outcome. -/
theorem slice_core_OI (M idx o c K : Nat) (E : RiskEngine) (h : E.total_open_interest ≤ K) :
    AllPost (oracle_close_position_slice_core M idx o c) E (fun e' => e'.total_open_interest ≤ K) := by
  rw [slice_core_split]
  refine AllPost_get_bind _ _ _ ?_
  dsimp only
  refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ h) (fun _ => ?_)
  refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · first
      | exact close_core_OI _ _ _ _ _ h
      | exact AllPost_bind_post _ _ _ _ (close_core_OI _ _ _ _ _ h) (fun _ _ h' => AllPost_pure _ _ _ h')
  · exact sliceRest_OI _ _ _ _ _ _ _ _ _ _ _ h h

/-- Helper: `charge_liquidation_fee_delta` never raises open interest, in any outcome. -/
theorem charge_fee_OI (idx t o paid K : Nat) (E : RiskEngine) (h : E.total_open_interest ≤ K) :
    AllPost (charge_liquidation_fee_delta idx t o paid) E (fun e' => e'.total_open_interest ≤ K) := by
  unfold charge_liquidation_fee_delta
  simp only
  repeat' koi_step

/-! ## A close that reports a position closed strictly lowers open interest -/

open KaniQ5

/-- Helper: an `AllPost` frame read as a statement about `Ok` runs. -/
theorem Trip_of_AllPost {α : Type} {P : RiskEngine → Prop} {m : EngM α} {Q : RiskEngine → Prop}
    (h : ∀ E, P E → AllPost m E Q) : Trip P m (fun _ => Q) := by
  intro e a e' hP hx; exact h e hP _ _ hx

/-- Helper: a step that never raises open interest keeps a strict bound too. -/
theorem Trip_lt_of_le {α : Type} {m : EngM α} {K : Nat}
    (h : ∀ K' E, E.total_open_interest ≤ K' → AllPost m E (fun e' => e'.total_open_interest ≤ K')) :
    Trip (fun e => e.total_open_interest < K) m (fun _ e => e.total_open_interest < K) := by
  intro e a e' hP hx
  have := h (K - 1) e (by omega) _ _ hx
  omega

/-- Helper: the absolute value `total_open_interest` counts for a non-zero position is positive. -/
theorem sat_abs_pos (p : Int) (hp : p ≠ 0) : 0 < (saturating_abs_i128 p).toNat := by
  unfold saturating_abs_i128
  split
  · decide
  · omega

/-- Helper: the writes of a whole close, on `Ok`, take at least one unit off open interest. -/
theorem closeRest_lt (M idx o : Nat) (e : RiskEngine) (pos : Int) (ab cb : Nat) (mk : Int) (K : Nat)
    (hab : 0 < ab) (he : e.total_open_interest ≤ K) :
    Trip (fun _ => True) (closeRest M idx o e pos ab cb mk) (fun _ e' => e'.total_open_interest < K) := by
  unfold closeRest
  refine Trip_bind Trip_set (fun _ => ?_)
  refine Trip_bind Trip_someOr (fun a => ?_)
  intro E r e' hP hx
  have hs := checked_sub_le hP.2
  have h0 : (setAcct (set_pnl e idx (i128_sat_add (acct e idx).pnl mk)) idx
      { acct (set_pnl e idx (i128_sat_add (acct e idx).pnl mk)) idx with
        position_size := 0, entry_price := o }).total_open_interest = e.total_open_interest := rfl
  refine Nat.lt_of_le_of_lt
    ((?_ : AllPost _ E (fun e' : RiskEngine => e'.total_open_interest ≤ a)) _ _ hx) (by omega)
  repeat' (first
    | koi_step
    | exact closeTail_OI _ _ _ _ _ _ _ (by assumption))

/-- Helper: the writes of a partial close of `c > 0` units, on `Ok`, lower open interest. -/
theorem sliceRest_lt (M idx o c : Nat) (e : RiskEngine) (pos : Int) (cur cb : Nat) (mk : Int) (K : Nat)
    (hc : 0 < c) (he : e.total_open_interest ≤ K) :
    Trip (fun _ => True) (sliceRest M idx o c e pos cur cb mk) (fun _ e' => e'.total_open_interest < K) := by
  unfold sliceRest
  refine Trip_bind Trip_set (fun _ => ?_)
  refine Trip_bind Trip_someOr (fun a => ?_)
  intro E r e' hP hx
  have hs := checked_sub_le hP.2
  refine Nat.lt_of_le_of_lt
    ((?_ : AllPost _ E (fun e' : RiskEngine => e'.total_open_interest ≤ a)) _ _ hx) (by
      have h0 : ∀ X : RiskEngine, X.total_open_interest = X.total_open_interest := fun _ => rfl
      revert hs; dsimp only [setAcct, set_pnl]; omega)
  repeat' (first
    | koi_step
    | exact closeTail_OI _ _ _ _ _ _ _ (by assumption))

/-- What a close guarantees about open interest on `Ok`: it never rises above the bound `K`, and
    it is strictly below `K` when the close reports the position closed. -/
def CloseOI (K : Nat) (r : ClosedOutcome) (e : RiskEngine) : Prop :=
  e.total_open_interest ≤ K ∧ (r.position_was_closed = true → e.total_open_interest < K)

theorem Trip_and {α : Type} {P : RiskEngine → Prop} {m : EngM α} {Q1 Q2 : α → RiskEngine → Prop}
    (h1 : Trip P m Q1) (h2 : Trip P m Q2) : Trip P m (fun a e => Q1 a e ∧ Q2 a e) := by
  intro e a e' hP hx; exact ⟨h1 e a e' hP hx, h2 e a e' hP hx⟩

/-- Helper: the whole close at the oracle in the `CloseOI` form. -/
theorem core_CloseOI (M idx o K : Nat) :
    Trip (fun e => e.total_open_interest ≤ K) (oracle_close_position_core M idx o) (CloseOI K) := by
  refine Trip_and (Trip_of_AllPost (fun E h => close_core_OI M idx o K E h)) ?_
  rw [close_core_split]
  refine Trip_get_bind (fun e0 h0 => ?_)
  refine Trip_ite (fun _ => ?_) (fun hp => ?_)
  · exact Trip_pure (fun _ _ hc => by simp [ClosedOutcome.noClose] at hc)
  · exact Trip_conseq (closeRest_lt _ _ _ _ _ _ _ _ K (sat_abs_pos _ hp) h0) (fun _ _ => trivial)
      (fun _ _ h _ => h)

/-- Helper: the partial close in the `CloseOI` form. -/
theorem slice_CloseOI (M idx o c K : Nat) :
    Trip (fun e => e.total_open_interest ≤ K) (oracle_close_position_slice_core M idx o c) (CloseOI K) := by
  refine Trip_and (Trip_of_AllPost (fun E h => slice_core_OI M idx o c K E h)) ?_
  rw [slice_core_split]
  refine Trip_get_bind (fun e0 h0 => ?_)
  dsimp only
  refine Trip_ite (fun _ => ?_) (fun hc => ?_)
  · exact Trip_pure (fun _ _ hc => by simp [ClosedOutcome.noClose] at hc)
  · refine Trip_ite (fun _ => ?_) (fun _ => ?_)
    · have hk := Trip_conseq (core_CloseOI M idx o K) (fun e (h : e = e0) => h ▸ h0) (fun r e h => h.2)
      first
        | exact hk
        | exact Trip_bind hk (fun r => Trip_pure (fun _ h => h))
    · exact Trip_conseq (sliceRest_lt _ _ _ _ _ _ _ _ _ K (by omega) h0) (fun _ _ => trivial)
        (fun _ _ h _ => h)

/-- What the caught partial close guarantees about open interest. -/
def TRO (K : Nat) : Except RiskError ClosedOutcome → RiskEngine → Prop
  | .ok r => CloseOI K r
  | .error _ => fun e => e.total_open_interest ≤ K

theorem slice_TRO (M idx o c K : Nat) :
    Trip (fun e => e.total_open_interest ≤ K) (tryR (oracle_close_position_slice_core M idx o c)) (TRO K) := by
  intro e x e' hP hx
  rw [tryR_exec] at hx
  have hs := slice_CloseOI M idx o c K e
  have ha := slice_core_OI M idx o c K e hP
  generalize hg : (oracle_close_position_slice_core M idx o c).exec e = p at hx
  obtain ⟨r, s⟩ := p
  rcases r with (y | _) | a
  · cases hx; exact ha _ _ hg
  · cases hx
  · cases hx; exact hs a e' hP hg

/-! ## Harnesses 58 and 60: open interest strictly decreases on every `Ok(true)` -/

theorem Trip_get_keep {β : Type} {P : RiskEngine → Prop} {f : RiskEngine → EngM β}
    {Q : β → RiskEngine → Prop} (h : ∀ e0, Trip P (f e0) Q) : Trip P (get >>= f) Q := by
  intro e b e' hP hx
  rw [exec_bind, exec_get] at hx
  exact h e e b e' hP hx

theorem Trip_modify_keep {P : RiskEngine → Prop} (f : RiskEngine → RiskEngine)
    (hf : ∀ e, P e → P (f e)) : Trip P (modify f : EngM PUnit) (fun _ => P) := by
  intro e a e' h hx
  have k : (modify f : EngM PUnit).exec e = (.ok (), f e) := rfl
  rw [k] at hx; cases hx; exact hf e h

/-- Helper: `if !closed then return false else X`, from the `CloseOI` postcondition. -/
theorem closedOI_ite {K : Nat} {r : ClosedOutcome} {X : EngM Bool}
    {Q : Bool → RiskEngine → Prop} (hQ : ∀ e, Q false e)
    (hX : Trip (fun e => e.total_open_interest < K) X Q) :
    Trip (CloseOI K r) (if (!r.position_was_closed) = true then pure false else X) Q := by
  split
  · exact Trip_pure (fun e _ => hQ e)
  · rename_i hc
    exact Trip_conseq hX (fun e h => h.2 (by simpa using hc)) (fun _ _ h => h)

theorem qo_false (K : Nat) : ∀ e, (fun b (e : RiskEngine) => b = true → e.total_open_interest < K) false e :=
  fun _ h => nomatch h

theorem touch_liq_le (M idx now o K : Nat) :
    Trip (fun e => e.total_open_interest ≤ K) (touch_account_for_liquidation M idx now o)
      (fun _ e => e.total_open_interest ≤ K) :=
  Trip_of_AllPost (fun E h => touch_liq_OI M idx now o K E h)

theorem set_slot_le (now K : Nat) :
    Trip (fun e => e.total_open_interest ≤ K) (liftStep (fun e => set_current_slot_monotonic e now))
      (fun _ e => e.total_open_interest ≤ K) :=
  Trip_of_AllPost (fun E h => AllPost_liftStep _ _ _ h
    (fun e1 h1 => Nat.le_trans (Nat.le_of_eq (oi_set_slot _ _ _ h1)) h))

theorem charge_lt (idx t o paid K : Nat) :
    Trip (fun e => e.total_open_interest < K) (charge_liquidation_fee_delta idx t o paid)
      (fun _ e => e.total_open_interest < K) :=
  Trip_lt_of_le (fun K' E h => charge_fee_OI idx t o paid K' E h)

theorem core_lt (M idx o K : Nat) :
    Trip (fun e => e.total_open_interest < K) (oracle_close_position_core M idx o)
      (fun _ e => e.total_open_interest < K) :=
  Trip_lt_of_le (fun K' E h => close_core_OI M idx o K' E h)

attribute [local irreducible] tryR liftStep charge_liquidation_fee_delta oracle_close_position_core
  oracle_close_position_slice_core touch_account_for_liquidation in
/-- **Harnesses 58 and 60, open interest.** Whenever `liquidate_at_oracle` (`colada.rs:2242`)
    succeeds and reports that it liquidated (`Ok(true)`), the engine's total open interest is
    strictly lower than before: a liquidation that claims to have acted always takes exposure off
    the book, so a keeper can never be paid for a liquidation that left the market's open
    interest where it was. On every other path (`Ok(false)`, errors) open interest never rises.
    Holds for every engine state, every `MAX_ACCOUNTS`, slot and oracle price, on the full-close,
    partial-close, `Overflow`-fallback and post-fee fallback paths. No precondition. -/
theorem liquidate_at_oracle_oi_decreases (M idx now o : Nat) (e e' : RiskEngine)
    (h : (liquidate_at_oracle M idx now o).exec e = (.ok true, e')) :
    e'.total_open_interest < e.total_open_interest := by
  have key : Trip (fun e1 => e1.total_open_interest ≤ e.total_open_interest)
      (liquidate_at_oracle M idx now o)
      (fun b e1 => b = true → e1.total_open_interest < e.total_open_interest) := by
    unfold liquidate_at_oracle
    dsimp only
    repeat (first
      | with_reducible exact Trip_pure (fun e _ => qo_false _ e)
      | with_reducible exact Trip_pure (fun _ hI _ => hI)
      | with_reducible exact Trip_throw
      | with_reducible exact Trip_throw_bind
      | with_reducible refine closedOI_ite (qo_false _) ?_
      | with_reducible refine Trip_bind (set_slot_le _ _) (fun _ => ?_)
      | with_reducible refine Trip_bind (touch_liq_le _ _ _ _ _) (fun _ => ?_)
      | with_reducible refine Trip_bind (charge_lt _ _ _ _ _) (fun _ => ?_)
      | with_reducible refine Trip_bind (core_lt _ _ _ _) (fun _ => ?_)
      | with_reducible refine Trip_bind (core_CloseOI _ _ _ _) (fun _ => ?_)
      | with_reducible refine Trip_bind (slice_TRO _ _ _ _ _) (fun _ => ?_)
      | with_reducible refine Trip_bind (Trip_modify_keep _ (fun _ h => h)) (fun _ => ?_)
      | with_reducible refine Trip_get_keep (fun _ => ?_)
      | with_reducible refine Trip_pure_bind ?_
      | with_reducible refine Trip_ite (fun _ => ?_) (fun _ => ?_)
      | (split <;> (try dsimp only [TRO]))
      | (dsimp only; done)
      | dsimp only)
  exact key e true e' (Nat.le_refl _) h rfl

/-- **Harness 58** `proof_lq1_liquidation_reduces_oi_and_enforces_safety` (kani.rs:2843), all four
    assertions, for every engine state and every `Ok(true)` liquidation: open interest strictly
    decreases; the position left is zero or at least `min_liquidation_abs` (no dust); a position
    that remains is above maintenance margin at the oracle; and the account's PnL is not negative
    (stronger than N1 `pnl ≥ 0 ∨ capital = 0`). Precondition, for the margin clause only: the
    maintenance rate is a `u64` (`RiskParams.maintenance_margin_bps: u64`). -/
theorem kani58_liquidation_safety (M idx now o : Nat) (e e' : RiskEngine)
    (hmm : e'.params.maintenance_margin_bps < 2 ^ 64)
    (h : (liquidate_at_oracle M idx now o).exec e = (.ok true, e')) :
    e'.total_open_interest < e.total_open_interest ∧
    ((acct e' idx).position_size = 0 ∨
      e'.params.min_liquidation_abs ≤ (acct e' idx).position_size.natAbs) ∧
    ((acct e' idx).position_size ≠ 0 → is_above_maintenance_margin_mtm e' (acct e' idx) o = true) ∧
    0 ≤ (acct e' idx).pnl :=
  ⟨liquidate_at_oracle_oi_decreases M idx now o e e' h,
   liquidate_at_oracle_no_dust M idx now o e e' h,
   fun hp => liquidate_at_oracle_partial_above_mm M idx now o e e' hmm h hp,
   liquidate_at_oracle_n1 M idx now o e e' h⟩

end KaniFB
