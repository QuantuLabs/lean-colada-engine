/-
  The keeper model's funding settlement (`Funding.lean`, called by `liquidate_at_oracle` and
  `keeper_crank`) is the trading model's, so the settlement theorems of `SettleInv.lean` hold on
  the liquidation and crank paths.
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

end ColadaEngine.Percolator.FS
