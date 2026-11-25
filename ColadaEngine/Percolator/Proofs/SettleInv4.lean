/-
  The keeper model's funding settlement (`Funding.lean`, called by `liquidate_at_oracle` and
  `keeper_crank`) and checked mark settlement (`Liquidation.lean`) are the trading model's, so the
  settlement theorems of `SettleInv.lean` hold on the liquidation and crank paths.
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

end ColadaEngine.Percolator.FS
