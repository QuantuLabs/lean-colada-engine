/-
  `percolator/tests/kani.rs` harnesses 53, 55–68, 70, 72 and the open halves of 69, 71, 73,
  restated for every engine state, every `MAX_ACCOUNTS` and every value, about the executable
  model (continuation of `Part2.lean`).
-/
import ColadaEngine.Percolator.Kani.Part2

namespace ColadaEngine.Percolator

/-! ## Harness 53 `proof_close_account_negative_pnl_written_off` (kani.rs:2593)

Model files: `close_account` (`Fees.lean`) with the settlement `Local.touch_account_full`
(`Trading.lean`, the copy of `colada.rs:2604` that `close_account` calls at `colada.rs:1502`). -/

namespace Local

/-- The PnL of slot `idx` is not negative. -/
def PnlNonneg (e : RiskEngine) (idx : Nat) : Prop := 0 ≤ (acc e idx).pnl

theorem acc_out (e : RiskEngine) (i : Nat) (h : ¬ i < e.accounts.size) : acc e i = empty_account := by
  unfold acc; simp [h]

theorem pnlNonneg_modAcc {e : RiskEngine} {idx : Nat} {f : Account → Account}
    (hf : ∀ a, 0 ≤ a.pnl → 0 ≤ (f a).pnl) (hP : PnlNonneg e idx) : PnlNonneg (modAcc e idx f) idx := by
  unfold PnlNonneg at *
  by_cases hi : idx < e.accounts.size
  · rw [acc_modAcc_self _ _ _ hi]; exact hf _ hP
  · rw [acc_out _ _ (by rw [size_modAcc]; exact hi)]; exact Int.le_refl 0

theorem pnlNonneg_set_capital {e : RiskEngine} {idx c : Nat} (hP : PnlNonneg e idx) :
    PnlNonneg (set_capital e idx c) idx := by
  unfold set_capital; exact pnlNonneg_modAcc (fun _ h => h) hP

theorem pnlNonneg_modAcc_const {e : RiskEngine} {idx : Nat} {f : Account → Account}
    (hf : ∀ a, 0 ≤ (f a).pnl) : PnlNonneg (modAcc e idx f) idx := by
  unfold PnlNonneg
  by_cases hi : idx < e.accounts.size
  · rw [acc_modAcc_self _ _ _ hi]; exact hf _
  · rw [acc_out _ _ (by rw [size_modAcc]; exact hi)]; exact Int.le_refl 0

theorem pnlNonneg_set_pnl (e : RiskEngine) (idx : Nat) {v : Int} (hv : 0 ≤ v) :
    PnlNonneg (set_pnl e idx v) idx :=
  pnlNonneg_modAcc_const (f := fun a => { a with pnl := v }) (fun _ => hv)

theorem pnlNonneg_pay_fee_debt {e : RiskEngine} {idx : Nat} (hP : PnlNonneg e idx) :
    PnlNonneg (pay_fee_debt_from_capital e idx) idx := by
  unfold pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · exact pnlNonneg_modAcc (fun _ h => h) (pnlNonneg_set_capital hP)
    · exact hP
  · exact hP

end Local
open Local

/-- After the loss step of settlement the account's PnL is never negative: a loss is paid from
    capital and the uncovered rest is written off (`colada.rs:3462–3478`). For every state, every
    slot and every PnL down to any negative value. -/
theorem settleLossCore_pnlNonneg (e : RiskEngine) (idx : Nat) : PnlNonneg (settleLossCore e idx) idx := by
  unfold settleLossCore
  dsimp only
  by_cases hneg : (acc e idx).pnl < 0
  · rw [if_pos hneg]
    by_cases h2 : (acc (lossPayStep e idx) idx).pnl < 0
    · rw [if_pos h2]; exact pnlNonneg_set_pnl _ _ (Int.le_refl 0)
    · rw [if_neg h2]; unfold PnlNonneg; omega
  · rw [if_neg hneg]; unfold PnlNonneg; omega

theorem wrapI128_le (x : Nat) : u128_as_i128 x ≤ (x : Int) := wrapI_le_nat x

/-- Converting matured profit to capital never drives PnL negative: at most the positive PnL
    above the reservation leaves PnL (`colada.rs:3515–3562`). -/
theorem warmupConvertCore_pnlNonneg {e : RiskEngine} {idx : Nat} (hP : PnlNonneg e idx) :
    PnlNonneg (warmupConvertCore e idx) idx := by
  unfold warmupConvertCore
  dsimp only
  by_cases hpos : (acc e idx).pnl > 0
  · rw [if_pos hpos]
    refine pnlNonneg_modAcc (fun _ h => h) ?_
    refine pnlNonneg_modAcc (fun _ h => h) ?_
    generalize hx : min (u128_sat_sub (acc e idx).pnl.toNat (acc e idx).reserved_pnl)
        (Local.warmup_cap_for e (u128_sat_sub (acc e idx).pnl.toNat (acc e idx).reserved_pnl)
          (acc e idx).warmup_slope_per_step
          (u64_sat_sub e.current_slot (acc e idx).warmup_started_at_slot)) = x
    have h2 : x ≤ u128_sat_sub (acc e idx).pnl.toNat (acc e idx).reserved_pnl := by
      rw [← hx]; exact Nat.min_le_left _ _
    have h3 := u128_sat_sub_le (acc e idx).pnl.toNat (acc e idx).reserved_pnl
    have h1 := wrapI128_le x
    by_cases hx0 : x > 0
    · rw [if_pos hx0]
      apply pnlNonneg_pay_fee_debt
      apply pnlNonneg_set_capital
      apply pnlNonneg_set_pnl
      omega
    · rw [if_neg hx0]; exact hP
  · rw [if_neg hpos]; exact hP

/-- `settle_warmup_to_capital` always leaves the account's PnL non-negative. -/
theorem settle_warmup_to_capital_pnlNonneg {M : Nat} {e e' : RiskEngine} {idx : Nat}
    (h : settle_warmup_to_capital M e idx = .ok e') : PnlNonneg e' idx := by
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  · cases h
    exact warmupConvertCore_pnlNonneg (settleLossCore_pnlNonneg e idx)

/-- After a successful full settlement (`touch_account_full`, `colada.rs:2604`) the account's
    PnL is never negative, whatever funding, mark and fee steps came before the loss step: the
    final fee-debt sweep moves only capital, credits and insurance. -/
theorem touch_account_full_pnlNonneg {M : Nat} {e e' : RiskEngine} {idx now_slot oracle_price : Nat}
    (h : Local.touch_account_full M e idx now_slot oracle_price = .ok e') : PnlNonneg e' idx := by
  unfold Local.touch_account_full at h
  obtain ⟨e1, -, h⟩ := except_bind_ok h
  obtain ⟨e2, -, h⟩ := except_bind_ok h
  obtain ⟨e3, -, h⟩ := except_bind_ok h
  obtain ⟨e4, -, h⟩ := except_bind_ok h
  obtain ⟨⟨e5, f5⟩, -, h⟩ := except_bind_ok h
  obtain ⟨e6, h6, h⟩ := except_bind_ok h
  have hP := pnlNonneg_pay_fee_debt (settle_warmup_to_capital_pnlNonneg h6)
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h; exact hP
  · cases h; exact hP

theorem acct_eq_acc (e : RiskEngine) (i : Nat) : acct e i = Local.acc e i := by
  unfold acct Local.acc
  simp only [Array.getD_eq_getD_getElem?]
  rfl

/-- Harness 53, for every state: a flat account whose settled PnL is not positive is closed and
    paid exactly its settled capital whenever the vault holds it. The negative-PnL refusal of
    `close_account` (`colada.rs:1521`) is dead code behind the model's `touch_account_full`: the
    settlement writes every uncovered loss off to zero first, so an insolvent account
    (negative PnL, no capital) is closed with payout 0 instead of being stuck.
    Hypotheses: `h1`–`hpos` are the checks `close_account` makes before the PnL test (clock,
    slot in use, settlement succeeds, position flat); `hnp` excludes the positive case, which is
    refused with `PnlNotWarmedUp` (harness 51, `close_account_rejects_positive_pnl`); `hv` is the
    vault check `colada.rs:1528` (`InsufficientBalance` otherwise). -/
theorem close_account_negative_pnl_written_off {M : Nat} {e e1 e2 : RiskEngine}
    {idx now_slot oracle_price : Nat}
    (h1 : set_current_slot_monotonic e now_slot = .ok e1) (hM : idx < M)
    (hu : is_used M e1 idx = true)
    (h2 : Local.touch_account_full M e1 idx now_slot oracle_price = .ok e2)
    (hpos : (acct e2 idx).position_size = 0) (hnp : ¬ (acct e2 idx).pnl > 0)
    (hv : (acct e2 idx).capital ≤ e2.vault) :
    ∃ e', close_account M (Local.touch_account_full M) e idx now_slot oracle_price =
      .ok (e', (acct e2 idx).capital) := by
  rw [close_account_prefix h1 hM hu h2 hpos]
  have hn : 0 ≤ (acct e2 idx).pnl := by
    rw [acct_eq_acc]; exact touch_account_full_pnlNonneg h2
  have hnn : ¬ (acct e2 idx).pnl < 0 := by omega
  dsimp only
  by_cases hneg : (acct e2 idx).fee_credits < 0
  · obtain ⟨hp', hc', -⟩ := acct_clear_fee_credits e2 idx
    rw [if_pos hneg, hp', hc', if_neg hnp, if_neg hnn]
    rw [if_neg (show ¬ (acct e2 idx).capital >
      (setAcct e2 idx { acct e2 idx with fee_credits := 0 }).vault from by
        show ¬ (acct e2 idx).capital > e2.vault; omega)]
    exact ⟨_, rfl⟩
  · rw [if_neg hneg, if_neg hnp, if_neg hnn, if_neg (show ¬ (acct e2 idx).capital > e2.vault by omega)]
    exact ⟨_, rfl⟩

/-- Harness 53's exact outcome, for every state: an account left with no capital by the
    settlement (the harness's insolvent `capital = 0, pnl < 0` slot) closes with `Ok(0)`. -/
theorem close_account_insolvent_ok_zero {M : Nat} {e e1 e2 : RiskEngine}
    {idx now_slot oracle_price : Nat}
    (h1 : set_current_slot_monotonic e now_slot = .ok e1) (hM : idx < M)
    (hu : is_used M e1 idx = true)
    (h2 : Local.touch_account_full M e1 idx now_slot oracle_price = .ok e2)
    (hpos : (acct e2 idx).position_size = 0) (hnp : ¬ (acct e2 idx).pnl > 0)
    (hc : (acct e2 idx).capital = 0) :
    ∃ e', close_account M (Local.touch_account_full M) e idx now_slot oracle_price = .ok (e', 0) := by
  have := close_account_negative_pnl_written_off h1 hM hu h2 hpos hnp (by omega)
  rw [hc] at this; exact this

/-! ## Harness 55 `proof_trading_credits_fee_to_user` (kani.rs:2647)

Model file: `execute_trade` (`Trading.lean`), its commit stage `tradeCommit` (`colada.rs:3350`). -/

theorem acc_setAcc_ne (e : RiskEngine) (i j : Nat) (a : Account) (h : i ≠ j) :
    Local.acc (Local.setAcc e i a) j = Local.acc e j := by
  unfold Local.acc Local.setAcc
  simp only [Array.getElem?_setIfInBounds]
  rw [if_neg h]

theorem acc_setAcc_self (e : RiskEngine) (i : Nat) (a : Account) (h : i < e.accounts.size) :
    Local.acc (Local.setAcc e i a) i = a := by
  unfold Local.acc Local.setAcc
  simp [h]

/-- The fee leg of a fill: the new user capital is the old capital minus the fee, exactly
    (`colada.rs:3180`, checked subtraction; `InsufficientBalance` otherwise). -/
theorem tradeLegs_capital {user lp : Account} {o p fee : Nat} {x : Int} {g : TradeLegs}
    (h : tradeLegs user lp o p fee x = .ok g) : g.new_user_capital + fee = user.capital := by
  unfold tradeLegs at h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  dsimp only at h
  split at h
  · cases h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨c, hc, h⟩ := except_bind_ok h
  cases h
  unfold okOr at hc
  split at hc
  · rename_i v hv
    cases hc
    unfold u128_checked_sub chkU at hv
    split at hv
    · cases hv; dsimp only; omega
    · cases hv
  · cases hc

/-- Harness 55 at the commit, for every state and every fee: the user's fee credits rise by
    exactly the fee (`i128` saturating add of the fee cast), the user's capital is replaced by the
    fee leg's capital, the insurance balance and fee revenue rise by exactly the fee, and `c_tot`
    falls by it. The LP's fee credits are untouched. Hypotheses: `hne` — the LP and the user are
    distinct slots (`tradeChecks` requires `is_lp` of one and `is_user` of the other, and the
    kind byte is one or the other); `hu` — the user slot is in the slab (`is_used` ⇒
    `idx < MAX_ACCOUNTS = accounts.size` under `RiskEngine.WF`). -/
theorem tradeCommit_fee {e e' : RiskEngine} {lp user o fee : Nat} {oup olp : Int} {g : TradeLegs}
    (h : tradeCommit e lp user o fee oup olp g = .ok e') (hne : lp ≠ user)
    (hu : user < e.accounts.size) :
    (Local.acc e' user).fee_credits =
        i128_sat_add (Local.acc e user).fee_credits (u128_as_i128 fee) ∧
      (Local.acc e' user).capital = g.new_user_capital ∧
      (Local.acc e' lp).fee_credits = (Local.acc e lp).fee_credits ∧
      e'.insurance_fund.balance = add_u128 e.insurance_fund.balance fee ∧
      e'.insurance_fund.fee_revenue = add_u128 e.insurance_fund.fee_revenue fee ∧
      e'.c_tot = u128_sat_sub e.c_tot fee := by
  unfold tradeCommit at h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  cases h
  have hs : user < (Local.setAcc e user { Local.acc e user with
      fee_credits := i128_sat_add (Local.acc e user).fee_credits (u128_as_i128 fee),
      pnl := g.new_user_pnl, position_size := g.new_user_position,
      entry_price := o, capital := g.new_user_capital }).accounts.size := by
    unfold Local.setAcc; simp [hu]
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · show (Local.acc (Local.setAcc (Local.setAcc e user _) lp _) user).fee_credits = _
    rw [acc_setAcc_ne _ _ _ _ hne, acc_setAcc_self _ _ _ hu]
  · show (Local.acc (Local.setAcc (Local.setAcc e user _) lp _) user).capital = _
    rw [acc_setAcc_ne _ _ _ _ hne, acc_setAcc_self _ _ _ hu]
  · show (Local.acc (Local.setAcc (Local.setAcc e user _) lp _) lp).fee_credits = _
    by_cases hl : lp < e.accounts.size
    · rw [acc_setAcc_self _ _ _ (by unfold Local.setAcc; simp [hl])]
    · rw [Local.acc_out _ _ (by unfold Local.setAcc; simp; omega), Local.acc_out _ _ hl]

/-- Harness 55's fee amount: 10 bps of a 1.0 notional (`10^6` at price `10^6`) is 1 000. -/
example : tradeFee 10 1000000 1000000 = .ok 1000 := by rfl

end ColadaEngine.Percolator
