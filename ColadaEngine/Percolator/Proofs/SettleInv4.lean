/-
  The keeper model's funding settlement (`Funding.lean`, called by `liquidate_at_oracle` and
  `keeper_crank`) and checked mark settlement (`Liquidation.lean`) are the trading model's, so the
  settlement theorems of `SettleInv.lean` hold on the liquidation and crank paths; the saturating
  mark step of the liquidation touch keeps the invariant as well.
-/
import ColadaEngine.Percolator.Proofs.SettleInv3

namespace ColadaEngine.Percolator.FS
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3


/-- The trading model's funding payment step (`Utilities.lean`) is the inner step of the keeper
    model's `settle_account_funding` (`Funding.lean`): the payment `funding_payment pos ΔF`, then the
    checked PnL write. -/
theorem fundingPayStep_eq (e : RiskEngine) (i : Nat) (d : Int) :
    Local.fundingPayStep e i d =
      if d ≠ 0 ∧ (acct e i).position_size ≠ 0 then
        match funding_payment (acct e i).position_size d with
        | none => .error .Overflow
        | some payment =>
          match i128_checked_sub (acct e i).pnl payment with
          | none => .error .Overflow
          | some new_pnl => .ok (Percolator.set_pnl e i new_pnl)
      else .ok e := by
  unfold Local.fundingPayStep funding_payment
  simp only [acc_eq_acct]
  split
  · cases hm : i128_checked_mul (acct e i).position_size d with
    | none => simp [Local.okOr, bind, Except.bind, Option.bind]
    | some raw =>
      by_cases hr : raw > 0
      · cases ha : i128_checked_add raw 999999 with
        | none => simp [Local.okOr, ha, hr, bind, Except.bind, Option.bind]
        | some r =>
          cases hd : i128_checked_div r 1000000 with
          | none => simp [Local.okOr, ha, hr, hd, bind, Except.bind, Option.bind]
          | some p =>
            cases hs : i128_checked_sub (acct e i).pnl p with
            | none => simp [Local.okOr, ha, hr, hd, hs, bind, Except.bind, Option.bind]
            | some q => simp [Local.okOr, ha, hr, hd, hs, bind, Except.bind, Option.bind, pure, Except.pure, Q6.local_set_pnl_eq]
      · cases hd : i128_checked_div raw 1000000 with
        | none => simp [Local.okOr, hr, hd, bind, Except.bind, Option.bind]
        | some p =>
          cases hs : i128_checked_sub (acct e i).pnl p with
          | none => simp [Local.okOr, hr, hd, hs, bind, Except.bind, Option.bind]
          | some q => simp [Local.okOr, hr, hd, hs, bind, Except.bind, Option.bind, pure, Except.pure, Q6.local_set_pnl_eq]
  · rfl

/-- The keeper model's `settle_account_funding` (colada.rs:2479, `Funding.lean`) is the trading
    model's, for every state and slot. -/
theorem settle_account_funding_eq (e : RiskEngine) (i : Nat) :
    Percolator.settle_account_funding e i = Local.settle_account_funding e i := by
  unfold Percolator.settle_account_funding Local.settle_account_funding
  simp only [acc_eq_acct, show KeeperLocal.acct = acct from rfl,
    show KeeperLocal.set_pnl = Percolator.set_pnl from rfl, show KeeperLocal.setAcct = setAcct from rfl]
  cases h1 : i128_checked_sub e.funding_index_qpb_e6 (acct e i).funding_index with
  | none => rfl
  | some d =>
    simp only [Local.okOr, bind, Except.bind]
    rw [fundingPayStep_eq]
    by_cases hc : d ≠ 0 ∧ (acct e i).position_size ≠ 0
    · simp only [hc, ↓reduceIte, ne_eq, not_false_eq_true, and_self]
      cases funding_payment (acct e i).position_size d with
      | none => rfl
      | some p =>
        dsimp only
        cases i128_checked_sub (acct e i).pnl p with
        | none => rfl
        | some q => simp only [pure, Except.pure, Q6.local_modAcc_eq]
    · simp only [hc, ↓reduceIte, pure, Except.pure, Q6.local_modAcc_eq]

/-- **The liquidation and crank paths settle funding with the same function as the trading path**:
    the keeper model's `touch_account` (colada.rs:2523, `Funding.lean`, the one `liquidate_at_oracle`
    and `keeper_crank` call) equals `Local.touch_account`, so every `touch_account` theorem above
    holds for it. -/
theorem keeper_touch_account_eq (M : Nat) (e : RiskEngine) (i : Nat) :
    Percolator.touch_account M e i = Local.touch_account M e i := by
  unfold Percolator.touch_account Local.touch_account
  rw [show KeeperLocal.is_used = is_used from rfl, local_is_used_eq, settle_account_funding_eq]

/-- **The keeper's funding step keeps the canonical invariant** (the funding settlement inside
    harnesses 86 and 89): `touch_account_canon` for the keeper model's `touch_account`; the vault,
    `c_tot` and the insurance fund do not move.
    Hypotheses: as `touch_account_canon` (`hroom` no saturation of the positive-PnL aggregate;
    `hok` PA1/PA2 for the settled PnL). -/
theorem keeper_touch_account_canon {M : Nat} {e e' : RiskEngine} {i : Nat} (hinv : CanonInv M e)
    (hroom : PnlPosRoom e) (h : Percolator.touch_account M e i = .ok e')
    (hok : PnlOk e i (acct e' i).pnl) :
    CanonInv M e' ∧ is_used M e' i = true ∧ e'.vault = e.vault ∧ e'.c_tot = e.c_tot ∧
      e'.insurance_fund = e.insurance_fund :=
  touch_account_canon hinv hroom (by rw [← keeper_touch_account_eq]; exact h) hok

/-- The keeper model's `mark_pnl_for_position` (colada.rs:1910, `Liquidation.lean`) is the trading
    model's (`Utilities.lean`). -/
theorem mark_pnl_eq (pos : Int) (entry oracle : Nat) :
    Percolator.mark_pnl_for_position pos entry oracle = Local.mark_pnl_for_position pos entry oracle := by
  unfold Percolator.mark_pnl_for_position Local.mark_pnl_for_position
  split
  · rfl
  · dsimp only
    cases i128_checked_mul (if pos > 0 then i128_sat_sub oracle entry else i128_sat_sub entry oracle)
      (saturating_abs_i128 pos) with
    | none => rfl
    | some v =>
      dsimp only
      unfold Local.okOr
      cases i128_checked_div v 1000000 <;> rfl

/-- **The crank's force-realize step and the keeper's full settlement realise the mark with the
    same function as the trading path**: the keeper model's checked `settle_mark_to_oracle`
    (colada.rs:2539, `Liquidation.lean`, called by `touch_account_for_force_realize`, colada.rs:1340)
    equals `Local.settle_mark_to_oracle`, so every `settle_mark_to_oracle` theorem above holds for
    it. -/
theorem keeper_settle_mark_eq (M : Nat) (e : RiskEngine) (i o : Nat) :
    Percolator.settle_mark_to_oracle M e i o = Local.settle_mark_to_oracle M e i o := by
  unfold Percolator.settle_mark_to_oracle Local.settle_mark_to_oracle
  simp only [acc_eq_acct, show KeeperLocal.acct = acct from rfl,
    show KeeperLocal.set_pnl = Percolator.set_pnl from rfl, show KeeperLocal.setAcct = setAcct from rfl,
    show KeeperLocal.is_used = is_used from rfl, local_is_used_eq, mark_pnl_eq, Q6.local_modAcc_eq,
    Q6.local_set_pnl_eq]
  by_cases h1 : M ≤ i
  · simp [h1]
  · cases h2 : is_used M e i
    · simp
    · simp only [h2, Bool.not_true, ge_iff_le, h1, decide_false, Bool.or_false, false_or,
        Bool.false_eq_true, ↓reduceIte, or_false]
      split
      · rfl
      · cases Local.mark_pnl_for_position (acct e i).position_size (acct e i).entry_price o with
        | error err => rfl
        | ok mark =>
          simp only [bind, Except.bind, Local.okOr, pure, Except.pure]
          cases i128_checked_add (acct e i).pnl mark <;> rfl

/-- **The keeper's mark step keeps the canonical invariant**: `settle_mark_canon` for the keeper
    model's `settle_mark_to_oracle`; the vault, `c_tot` and the insurance fund do not move.
    Hypotheses: as `settle_mark_canon` (`hroom` no saturation of the positive-PnL aggregate; `hok`
    PA1/PA2 for the realised PnL). -/
theorem keeper_settle_mark_canon {M : Nat} {e e' : RiskEngine} {i o : Nat} (hinv : CanonInv M e)
    (hroom : PnlPosRoom e) (h : Percolator.settle_mark_to_oracle M e i o = .ok e')
    (hok : PnlOk e i (acct e' i).pnl) :
    CanonInv M e' ∧ is_used M e' i = true ∧ e'.vault = e.vault ∧ e'.c_tot = e.c_tot ∧
      e'.insurance_fund = e.insurance_fund :=
  settle_mark_canon hinv hroom (by rw [← keeper_settle_mark_eq]; exact h) hok

/-- What a successful saturating mark settlement does (`settle_mark_to_oracle_best_effort`,
    colada.rs:2574): a PnL write with an `i128` value (the saturated sum, or nothing when the
    position is flat), then the entry price moves to the oracle. -/
theorem settle_mark_best_effort_shape {M : Nat} {e e' : RiskEngine} {i o : Nat}
    (h : settle_mark_to_oracle_best_effort M e i o = .ok e') :
    is_used M e i = true ∧ ∃ e1, PnlWrite e e1 i ∧
      e' = Local.modAcc e1 i fun a => { a with entry_price := o } := by
  unfold settle_mark_to_oracle_best_effort at h
  simp only [show KeeperLocal.acct = acct from rfl, show KeeperLocal.set_pnl = Percolator.set_pnl from rfl,
    show KeeperLocal.setAcct = setAcct from rfl, show KeeperLocal.is_used = is_used from rfl] at h
  split at h
  · cases h
  rename_i hu
  have hu' : is_used M e i = true := by
    revert hu; cases is_used M e i <;> simp
  refine ⟨hu', ?_⟩
  split at h
  · cases h
    exact ⟨e, Or.inl rfl, by rw [Q6.local_modAcc_eq]⟩
  · split at h
    · cases h
    · cases h
      exact ⟨_, Or.inr ⟨_, InI128_satI _, rfl⟩, by rw [Q6.local_modAcc_eq, Q6.local_set_pnl_eq]; rfl⟩

/-- **The liquidation's saturating mark step keeps the whole canonical invariant** (the mark step of
    `touch_account_for_liquidation`, colada.rs:1362, inside harness 86): the mark PnL enters PnL
    through `set_pnl` with a saturating add, the entry price moves to the oracle, and the vault,
    `c_tot` and the insurance fund do not move.
    Hypotheses: as `settle_mark_canon` (`hroom` no saturation of the positive-PnL aggregate; `hok`
    PA1/PA2 for the realised PnL). -/
theorem settle_mark_best_effort_canon {M : Nat} {e e' : RiskEngine} {i o : Nat}
    (hinv : CanonInv M e) (hroom : PnlPosRoom e)
    (h : settle_mark_to_oracle_best_effort M e i o = .ok e') (hok : PnlOk e i (acct e' i).pnl) :
    CanonInv M e' ∧ is_used M e' i = true ∧ e'.vault = e.vault ∧ e'.c_tot = e.c_tot ∧
      e'.insurance_fund = e.insurance_fund := by
  obtain ⟨hu, e1, hw, rfl⟩ := settle_mark_best_effort_shape h
  have hsz : i < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  have hfr := pnlWrite_frame hsz hw
  have hsz1 : i < e1.accounts.size := by
    rcases hfr with h' | rfl
    · rw [h'.2.1]; exact hsz
    · exact hsz
  have hu1 : is_used M e1 i = true := by
    rcases hfr with h' | rfl
    · rw [is_used_congr h'.1]; exact hu
    · exact hu
  have hp1 := acct_modAcc_self (f := fun a => { a with entry_price := o }) hsz1
  rw [hp1] at hok
  have c1 := pnlWrite_canon hinv hu hroom hw hok
  refine ⟨modAcc_inert_canon c1 hu1 (fun a => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩), hu1, ?_, ?_, ?_⟩
  · rcases hfr with h' | rfl
    · exact h'.2.2.1
    · rfl
  · rcases hfr with h' | rfl
    · exact h'.2.2.2.1
    · rfl
  · rcases hfr with h' | rfl
    · exact h'.2.2.2.2.1
    · rfl

/-- The saturating mark step keeps `CanonBut` with no condition on the PnL it writes (the form the
    liquidation touch composes, as `settle_mark_canonBut` for the checked step). -/
theorem settle_mark_best_effort_canonBut {M : Nat} {e e' : RiskEngine} {i o : Nat}
    (h : CanonBut M e i) (hroom : PnlPosRoom e)
    (ht : settle_mark_to_oracle_best_effort M e i o = .ok e') :
    CanonBut M e' i ∧ is_used M e' i = true := by
  obtain ⟨hu, e1, hw, rfl⟩ := settle_mark_best_effort_shape ht
  have hsz : i < e.accounts.size := h.1.2.2.2.1 ▸ is_used_lt hu
  have hfr := pnlWrite_frame hsz hw
  have hu1 : is_used M e1 i = true := by
    rcases hfr with h' | rfl
    · rw [is_used_congr h'.1]; exact hu
    · exact hu
  have c1 := pnlWrite_canonBut h hu hroom hw
  rw [Q6.local_modAcc_eq]
  exact ⟨setAcct_canonBut c1 hu1 rfl rfl rfl rfl c1.2.2.2.2, hu1⟩

/-- The keeper model's maintenance-fee charge (`charge_maintenance`, the body of colada.rs:1190
    and 1257, `Liquidation.lean`) is `charge_maintenance_fee` (`Fees.lean`). -/
theorem keeper_charge_eq : KeeperLocal.charge_maintenance = charge_maintenance_fee := rfl

/-- The keeper model's `update_warmup_slope` (colada.rs:2354, `Warmup.lean`, called by the
    liquidation touch) is the trading model's. -/
theorem keeper_update_warmup_slope_eq (M : Nat) (e : RiskEngine) (i : Nat) :
    Percolator.update_warmup_slope M e i = Local.update_warmup_slope M e i := by
  unfold Percolator.update_warmup_slope Local.update_warmup_slope
  simp only [acc_eq_acct, show KeeperLocal.acct = acct from rfl, show KeeperLocal.setAcct = setAcct from rfl,
    show KeeperLocal.is_used = is_used from rfl, local_is_used_eq, Q6.local_modAcc_eq]

/-- The liquidation touch's best-effort maintenance fee
    (`settle_maintenance_fee_best_effort_for_crank`, colada.rs:1257) keeps `CanonBut`, the account's
    PnL and its reserve: it moves only capital, fee credits, the fee slot and the insurance fund. -/
theorem fee_best_effort_canonBut {M : Nat} {e e' : RiskEngine} {i now pay : Nat}
    (h : CanonBut M e i) (hu : is_used M e i = true)
    (ht : KeeperLocal.settle_maintenance_fee_best_effort_for_crank M e i now = .ok (e', pay)) :
    CanonBut M e' i ∧ is_used M e' i = true ∧ (acct e' i).pnl = (acct e i).pnl ∧
      (acct e' i).reserved_pnl = (acct e i).reserved_pnl := by
  unfold KeeperLocal.settle_maintenance_fee_best_effort_for_crank at ht
  split at ht
  · cases ht
  dsimp only at ht
  split at ht
  · simp only [Except.ok.injEq, Prod.mk.injEq] at ht
    rw [← ht.1]; exact ⟨h, hu, rfl, rfl⟩
  · simp only [Except.ok.injEq] at ht
    rw [keeper_charge_eq] at ht
    have he' : e' = (charge_maintenance_fee e i now
        (u64_sat_sub now (KeeperLocal.acct e i).last_fee_slot)).1 := by rw [ht]
    rw [he']
    obtain ⟨fu, -, -⟩ := charge_maintenance_fee_frame e i now
      (u64_sat_sub now (KeeperLocal.acct e i).last_fee_slot)
    exact ⟨charge_canonBut h hu, by rw [is_used_congr fu]; exact hu,
      (charge_maintenance_fee_keeps e i now _).1, (charge_maintenance_fee_keeps e i now _).2.2⟩

end ColadaEngine.Percolator.FS
