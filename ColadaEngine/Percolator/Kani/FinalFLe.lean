/-
  The one-slot frame of the steps of `liquidate_at_oracle` (`colada.rs:2242`), for every engine
  state, in every outcome: the touch (`touch_account_for_liquidation`, `colada.rs:1362`), the
  warmup settlement and write-off at the end of a close (`closeTail`), and the liquidation fee
  (`charge_liquidation_fee_delta`, `colada.rs:2011`) write no account other than the liquidated
  one and leave the occupancy bitmap and the global funding index unchanged. This is the part of
  the `check_conservation` fold (harnesses 59, 60, 66, 67) that does not depend on the liquidated
  account.
-/
import ColadaEngine.Percolator.Kani.FinalFLc

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFL

/-- Every account other than `idx`, the bitmap and the global funding index are those of `E0`. -/
def FrP (idx : Nat) (E0 e : RiskEngine) : Prop :=
  (∀ j, j ≠ idx → acct e j = acct E0 j) ∧ e.used = E0.used ∧
    e.funding_index_qpb_e6 = E0.funding_index_qpb_e6

/-- Helper: `FrP` depends only on the accounts, the bitmap and the funding index. -/
theorem frP_congr {idx : Nat} {E0 e e' : RiskEngine} (ha : e'.accounts = e.accounts)
    (hu : e'.used = e.used) (hf : e'.funding_index_qpb_e6 = e.funding_index_qpb_e6)
    (h : FrP idx E0 e) : FrP idx E0 e' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun j hj => ?_, hu.trans h2, hf.trans h3⟩
  rw [← h1 j hj]; unfold acct; rw [ha]

/-- Helper: writing slot `idx` leaves every other slot unchanged. -/
theorem acct_setAcct_other (e : RiskEngine) (idx j : Nat) (a : Account) (hj : j ≠ idx) :
    acct (setAcct e idx a) j = acct e j := by
  unfold acct setAcct
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  rw [if_neg (Ne.symm hj)]

/-- Helper: writing slot `idx` keeps `FrP`. -/
theorem frP_setAcct {idx : Nat} {E0 e : RiskEngine} (a : Account) (h : FrP idx E0 e) :
    FrP idx E0 (setAcct e idx a) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun j hj => (acct_setAcct_other e idx j a hj).trans (h1 j hj), h2, h3⟩

/-- Helper: writing the PnL of slot `idx` keeps `FrP`. -/
theorem frP_set_pnl {idx : Nat} {E0 e : RiskEngine} (p : Int) (h : FrP idx E0 e) :
    FrP idx E0 (set_pnl e idx p) :=
  frP_setAcct _ (frP_congr rfl rfl rfl h)

/-- Helper: writing the capital of slot `idx` keeps `FrP`. -/
theorem frP_set_capital {idx : Nat} {E0 e : RiskEngine} (c : Nat) (h : FrP idx E0 e) :
    FrP idx E0 (set_capital e idx c) :=
  frP_setAcct _ (frP_congr rfl rfl rfl h)

/-! ## Per-step frames -/

/-- Helper: the clock write keeps `FrP`. -/
theorem frP_set_slot {idx : Nat} {E0 e e' : RiskEngine} {now : Nat} (hP : FrP idx E0 e)
    (h : set_current_slot_monotonic e now = .ok e') : FrP idx E0 e' := by
  unfold set_current_slot_monotonic at h
  split at h
  · cases h
  · injection h with h; subst h; exact frP_congr rfl rfl rfl hP

/-- Helper: funding settlement of slot `idx` keeps `FrP`. -/
theorem frP_touch {M idx : Nat} {E0 e e' : RiskEngine} (hP : FrP idx E0 e)
    (h : touch_account M e idx = .ok e') : FrP idx E0 e' := by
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
          | some new_pnl =>
            simp only [hp, hq] at h; injection h with h; subst h
            exact frP_setAcct _ (frP_set_pnl _ hP)
      · rw [if_neg hc] at h
        simp only at h; injection h with h; subst h
        exact frP_setAcct _ hP

/-- Helper: the warmup slope update of slot `idx` keeps `FrP`. -/
theorem frP_slope {M idx : Nat} {E0 e e' : RiskEngine} (hP : FrP idx E0 e)
    (h : update_warmup_slope M e idx = .ok e') : FrP idx E0 e' := by
  unfold update_warmup_slope at h
  split at h
  · cases h
  · injection h with h; subst h; exact frP_setAcct _ hP

/-- Helper: best-effort mark settlement of slot `idx` keeps `FrP`. -/
theorem frP_mark_be {M idx o : Nat} {E0 e e' : RiskEngine} (hP : FrP idx E0 e)
    (h : settle_mark_to_oracle_best_effort M e idx o = .ok e') : FrP idx E0 e' := by
  unfold settle_mark_to_oracle_best_effort at h
  split at h
  · cases h
  · split at h
    · injection h with h; subst h; exact frP_setAcct _ hP
    · split at h
      · cases h
      · injection h with h; subst h; exact frP_setAcct _ (frP_set_pnl _ hP)

/-- Helper: sweeping the fee debt of slot `idx` keeps `FrP`. -/
theorem frP_pay_fee {idx : Nat} {E0 e : RiskEngine} (hP : FrP idx E0 e) :
    FrP idx E0 (pay_fee_debt_from_capital e idx) := by
  unfold pay_fee_debt_from_capital; dsimp only; split
  · split
    · exact frP_setAcct _ (frP_congr rfl rfl rfl (frP_set_capital _ hP))
    · exact hP
  · exact hP

/-- Helper: the negative-PnL write-off of slot `idx` keeps `FrP`. -/
theorem frP_wo {idx : Nat} {E0 : RiskEngine} (E1 : RiskEngine) (h : FrP idx E0 E1) :
    FrP idx E0 (if (acct E1 idx).pnl < 0 then set_pnl E1 idx 0 else E1) := by
  split
  · exact frP_set_pnl _ h
  · exact h

/-- Helper: the loss half of warmup settlement keeps `FrP`. -/
theorem frP_warmLoss {idx : Nat} {E0 e : RiskEngine} (hP : FrP idx E0 e) :
    FrP idx E0 (warmLoss e idx) := by
  unfold warmLoss; dsimp only; split
  · apply frP_wo
    split
    · exact frP_set_pnl _ (frP_set_capital _ hP)
    · exact hP
  · exact hP

/-- Helper: warmup settlement of slot `idx` keeps `FrP`. -/
theorem frP_warmup {M idx : Nat} {E0 e e' : RiskEngine} (hP : FrP idx E0 e)
    (h : KeeperLocal.settle_warmup_to_capital M e idx = .ok e') : FrP idx E0 e' := by
  rw [settle_warmup_split] at h
  split at h
  · cases h
  · have hL := frP_warmLoss (idx := idx) hP
    generalize warmLoss e idx = E at h hL
    unfold warmProfit at h
    by_cases hpos : (acct E idx).pnl > 0
    · rw [if_pos hpos] at h
      injection h with h; subst h
      dsimp only
      refine frP_setAcct _ (frP_setAcct _ ?_)
      split
      · split
        · exact frP_pay_fee (frP_set_capital _ (frP_set_pnl _ hL))
        · exact frP_pay_fee (frP_set_capital _ (frP_set_pnl _ hL))
      · exact hL
    · rw [if_neg hpos] at h
      injection h with h; subst h; exact hL

/-- Helper: the maintenance charge of slot `idx` keeps `FrP`. -/
theorem frP_charge_maint {idx now dt : Nat} {E0 e : RiskEngine} (hP : FrP idx E0 e) :
    FrP idx E0 (charge_maintenance e idx now dt).1 := by
  unfold charge_maintenance; dsimp only; split
  · exact frP_setAcct _ (frP_congr rfl rfl rfl (frP_set_capital _
      (frP_setAcct _ (frP_setAcct _ hP))))
  · exact frP_setAcct _ (frP_setAcct _ hP)

/-- Helper: the best-effort maintenance charge keeps `FrP`. -/
theorem frP_best_effort {M idx now p : Nat} {E0 e e' : RiskEngine} (hP : FrP idx E0 e)
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', p)) : FrP idx E0 e' := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with h; cases h; exact hP
    · injection h with h
      have h1 := congrArg Prod.fst h
      simp only at h1
      rw [← h1]; exact frP_charge_maint hP

/-- Close a write: the record updates, `set_pnl`, `setAcct` and `set_capital` at `idx`. -/
macro "fr_close" : tactic => `(tactic| first
  | (with_reducible exact frP_congr rfl rfl rfl (by with_reducible assumption))
  | (with_reducible exact frP_setAcct _ (frP_set_pnl _ (by with_reducible assumption)))
  | (with_reducible exact frP_set_pnl _ (by with_reducible assumption))
  | (with_reducible exact frP_congr rfl rfl rfl (frP_set_capital _ (by with_reducible assumption))))

/-- Walk an engine-method body keeping `FrP idx E0` in every outcome. -/
macro "kfr_step" : tactic => `(tactic| first
  | (with_reducible refine AllPost_throw_bind _ _ _ _ (by with_reducible assumption))
  | (with_reducible refine AllPost_pure _ _ _ (by with_reducible assumption))
  | (with_reducible show AllPost (throwR _) _ _
     intro r e' hx; cases hx; with_reducible assumption)
  | (with_reducible refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine AllPost_get_bind _ _ _ ?_)
  | (with_reducible refine AllPost_set_bind_Q _ _ _ _ ?_ (fun _ => ?_)
     fr_close)
  | (with_reducible refine AllPost_set _ _ _ ?_
     fr_close)
  | (with_reducible refine AllPost_modify_bind_Q _ _ _ _ ?_ (fun _ => ?_)
     exact frP_congr rfl rfl rfl (by with_reducible assumption))
  | (with_reducible refine AllPost_liftStep_bind _ _ _ _ (by with_reducible assumption) (fun e1 h1 => ?_)
     first
      | have := frP_set_slot (by with_reducible assumption) h1
      | have := frP_touch (by with_reducible assumption) h1
      | have := frP_mark_be (by with_reducible assumption) h1
      | have := frP_slope (by with_reducible assumption) h1
      | have := frP_warmup (by with_reducible assumption) h1)
  | (with_reducible refine AllPost_someOr_bind _ _ _ _ _ (by with_reducible assumption) (fun _ hso => ?_))
  | (with_reducible refine AllPost_bind_post _ _ _ _ (AllPost_strict _ _ _ (by with_reducible assumption)) (fun _ _ _ => ?_))
  | split)

/-- The best-effort maintenance fee step of a liquidation writes no other account, in every outcome. -/
theorem fee_Fr (M idx now : Nat) (E0 E : RiskEngine) (h : FrP idx E0 E) :
    AllPost (fee_best_effortM M idx now) E (FrP idx E0) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i r e' paid heq
    exact AllPost_set _ _ _ (frP_best_effort h heq)
  · intro r e' hx; cases hx; exact h

/-- `touch_account_for_liquidation` (`colada.rs:1362`) writes no account other than `idx` and leaves the bitmap and the funding index unchanged, in every outcome. -/
theorem touch_liq_Fr (M idx now o : Nat) (E0 E : RiskEngine) (h : FrP idx E0 E) :
    AllPost (touch_account_for_liquidation M idx now o) E (FrP idx E0) := by
  unfold touch_account_for_liquidation
  simp only
  repeat' (first
    | kfr_step
    | exact fee_Fr _ _ _ _ _ (by assumption)
    | refine AllPost_bind_post _ _ _ _ (fee_Fr _ _ _ _ _ (by assumption)) (fun _ _ _ => ?_))

/-- The tail of a close (warmup settlement, negative-PnL write-off) writes no account other than `idx`, in every outcome. -/
theorem closeTail_Fr (M idx ab : Nat) (mk : Int) (cb : Nat) (E0 E : RiskEngine) (h : FrP idx E0 E) :
    AllPost (closeTail M idx ab mk cb) E (FrP idx E0) := by
  unfold closeTail
  repeat' kfr_step

/-- `charge_liquidation_fee_delta` (`colada.rs:2011`) writes no account other than `idx`, in every outcome. -/
theorem charge_fee_Fr (idx t o paid : Nat) (E0 E : RiskEngine) (h : FrP idx E0 E) :
    AllPost (charge_liquidation_fee_delta idx t o paid) E (FrP idx E0) := by
  unfold charge_liquidation_fee_delta
  simp only
  repeat' kfr_step

end KaniFL
end ColadaEngine.Percolator
