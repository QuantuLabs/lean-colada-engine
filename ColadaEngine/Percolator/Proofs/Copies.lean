/-
  The Percolator state machine (`colada-engine/percolator/src/colada.rs`) was modelled in three
  parts: lines 1–1648 (`Arith` … `Fees`, root namespace), 1649–2675 (`Warmup` … `Crank`, local
  helpers in `KeeperLocal`) and 2676–3692 (`Utilities` … `Vault`, local helpers in `Local`).
  Each part re-modelled the helpers it calls from another part. This file proves that every such
  pair is the same function on every input: no copy reads the Rust differently from another.
-/
import ColadaEngine.Percolator.Crank
import ColadaEngine.Percolator.Vault
import ColadaEngine.Percolator.Fees
import ColadaEngine.Percolator.I128

namespace ColadaEngine.Percolator

/-! ## Accessors -/

/-- `self.accounts[i]`: `Local.acc` (`[i]?.getD empty_account`) reads the same account as
    `acct` (`getD i default`) at every index, including past the end. -/
theorem local_acc_eq_acct : @Local.acc = @acct := by
  funext e i
  simp only [Local.acc, acct, Array.getD_eq_getD_getElem?]
  rfl

/-- `self.accounts[i] = a`: the two slot writes are the same function. -/
theorem local_setAcc_eq_setAcct : @Local.setAcc = @setAcct := rfl

/-- `self.accounts[i].f = …`: `Local.modAcc` is a read then a write of the same slot. -/
theorem local_modAcc_eq (e : RiskEngine) (i : Nat) (f : Account → Account) :
    Local.modAcc e i f = setAcct e i (f (acct e i)) := by
  simp only [Local.modAcc, local_acc_eq_acct, local_setAcc_eq_setAcct]

private theorem modify_eq_setIfInBounds (a : Array Nat) (i : Nat) (f : Nat → Nat) :
    a.modify i f = a.setIfInBounds i (f (a.getD i 0)) := by
  by_cases h : i < a.size
  · simp [Array.modify, Array.modifyM, Array.setIfInBounds, Array.getD, h, Id.run]; rfl
  · simp [Array.modify, Array.modifyM, Array.setIfInBounds, h, Id.run]; rfl

private theorem and_63 (idx : Nat) : idx &&& 63 = idx % 64 := by
  have := Nat.and_two_pow_sub_one_eq_mod idx 6
  simpa using this

/-! ## `KeeperLocal` (lines 1649–2675) against the root models (lines 1–1648): same text -/

/-- `self.accounts[idx]` `acct`: the `KeeperLocal` and `root` models of the account read at a slot are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_acct_copy_eq : @KeeperLocal.acct = @acct := rfl

/-- `self.accounts[idx] = …` `setAcct`: the `KeeperLocal` and `root` models of the account write at a slot are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_setAcct_copy_eq : @KeeperLocal.setAcct = @setAcct := rfl

/-- `colada.rs:1355` `avail_gross_of`: the `KeeperLocal` and `root` models of unreserved positive PnL are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_avail_gross_of_copy_eq : @KeeperLocal.avail_gross_of = @avail_gross_of := rfl

/-- `colada.rs:685` `effective_max_funding_rate_bps_per_slot`: the `KeeperLocal` and `root` models of the funding-rate cap are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_effective_max_funding_rate_bps_per_slot_copy_eq : @KeeperLocal.effective_max_funding_rate_bps_per_slot = @effective_max_funding_rate_bps_per_slot := rfl

/-- `colada.rs:971` `effective_pos_pnl`: the `KeeperLocal` and `root` models of the haircut positive PnL counted in equity are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_effective_pos_pnl_copy_eq : @KeeperLocal.effective_pos_pnl = @effective_pos_pnl := rfl

/-- `colada.rs:938` `haircut_ratio`: the `KeeperLocal` and `root` models of the share of profit the vault can back are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_haircut_ratio_copy_eq : @KeeperLocal.haircut_ratio = @haircut_ratio := rfl

/-- `colada.rs:836` `is_used`: the `KeeperLocal` and `root` models of slot occupancy are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_is_used_copy_eq : @KeeperLocal.is_used = @is_used := rfl

/-- `colada.rs:1319` `pay_fee_debt_from_capital`: the `KeeperLocal` and `root` models of the capital swept into insurance for fee debt are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_pay_fee_debt_from_capital_copy_eq : @KeeperLocal.pay_fee_debt_from_capital = @pay_fee_debt_from_capital := rfl

/-- `colada.rs:909` `set_capital`: the `KeeperLocal` and `root` models of a capital write and its `c_tot` update are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_set_capital_copy_eq : @KeeperLocal.set_capital = @set_capital := rfl

/-- `colada.rs:711` `set_current_slot_monotonic`: the `KeeperLocal` and `root` models of the clock update are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_set_current_slot_monotonic_copy_eq : @KeeperLocal.set_current_slot_monotonic = @set_current_slot_monotonic := rfl

/-- `colada.rs:894` `set_pnl`: the `KeeperLocal` and `root` models of a PnL write and its `pnl_pos_tot` update are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_set_pnl_copy_eq : @KeeperLocal.set_pnl = @set_pnl := rfl

/-- `colada.rs:1257` `settle_maintenance_fee_best_effort_for_crank`: the `KeeperLocal` and `root` models of the crank's fee charge are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_settle_maintenance_fee_best_effort_for_crank_copy_eq : @KeeperLocal.settle_maintenance_fee_best_effort_for_crank = @settle_maintenance_fee_best_effort_for_crank := rfl

/-- `colada.rs:959` `signed_residual`: the `KeeperLocal` and `root` models of the vault surplus over capital and insurance are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_signed_residual_copy_eq : @KeeperLocal.signed_residual = @signed_residual := rfl

/-- `colada.rs:693` `validate_funding_rate`: the `KeeperLocal` and `root` models of the funding-rate bound are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_validate_funding_rate_copy_eq : @KeeperLocal.validate_funding_rate = @validate_funding_rate := rfl

/-- `colada.rs:720` `warmup_cap_for`: the `KeeperLocal` and `root` models of the vested profit are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_warmup_cap_for_copy_eq : @KeeperLocal.warmup_cap_for = @warmup_cap_for := rfl

/-- `colada.rs:1205–1240` `charge_maintenance`: the `KeeperLocal.charge_maintenance` and `charge_maintenance_fee` models of the maintenance-fee charge and the capital it takes are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_charge_maintenance_copy_eq :
    @KeeperLocal.charge_maintenance = @charge_maintenance_fee := rfl

/-- `colada.rs:851` `clear_used`: the `KeeperLocal` and `root` models of freeing a slot bit are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. `Array.modify` and `setIfInBounds (getD …)` agree,
    also on a block past the end of the bitmap (both leave it unchanged). -/
theorem keeper_clear_used_copy_eq : @KeeperLocal.clear_used = @clear_used := by
  funext e idx
  simp only [KeeperLocal.clear_used, clear_used, modify_eq_setIfInBounds]

/-- `colada.rs:1546` `free_slot`: the `KeeperLocal` and `root` models of freeing a slot are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem keeper_free_slot_copy_eq : @KeeperLocal.free_slot = @free_slot := by
  funext e idx
  simp only [KeeperLocal.free_slot, free_slot, keeper_clear_used_copy_eq, keeper_setAcct_copy_eq]

/-! ## `Local` (lines 2676–3692) against the root models -/

/-- `colada.rs:1030` `check_inflow`: the `Local` and `root` models of the inflow overflow gate are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_check_inflow_copy_eq : @Local.check_inflow = @check_inflow := rfl

/-- `colada.rs:971` `effective_pos_pnl`: the `Local` and `root` models of the haircut positive PnL counted in equity are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_effective_pos_pnl_copy_eq : @Local.effective_pos_pnl = @effective_pos_pnl := rfl

/-- `colada.rs:938` `haircut_ratio`: the `Local` and `root` models of the share of profit the vault can back are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_haircut_ratio_copy_eq : @Local.haircut_ratio = @haircut_ratio := rfl

/-- `colada.rs:1654` `require_fresh_crank`: the `Local` and `root` models of the crank-staleness gate are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_require_fresh_crank_copy_eq : @Local.require_fresh_crank = @require_fresh_crank := rfl

/-- `colada.rs:1665` `require_recent_full_sweep`: the `Local` and `root` models of the sweep-staleness gate are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_require_recent_full_sweep_copy_eq : @Local.require_recent_full_sweep = @require_recent_full_sweep := rfl

/-- `colada.rs:711` `set_current_slot_monotonic`: the `Local` and `root` models of the clock update are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_set_current_slot_monotonic_copy_eq : @Local.set_current_slot_monotonic = @set_current_slot_monotonic := rfl

/-- `colada.rs:959` `signed_residual`: the `Local` and `root` models of the vault surplus over capital and insurance are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_signed_residual_copy_eq : @Local.signed_residual = @signed_residual := rfl

/-- `colada.rs:701` `validate_exec_price_deviation`: the `Local` and `root` models of the fill-price deviation gate are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_validate_exec_price_deviation_copy_eq : @Local.validate_exec_price_deviation = @validate_exec_price_deviation := rfl

/-- `colada.rs:720` `warmup_cap_for`: the `Local` and `root` models of the vested profit are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_warmup_cap_for_copy_eq : @Local.warmup_cap_for = @warmup_cap_for := rfl

/-- `colada.rs:836` `is_used`: the `Local` and `root` models of slot occupancy are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. `idx / 64`, `idx % 64`, `% 2` are `>>> 6`, `&&& 63`, `&&& 1`. -/
theorem local_is_used_copy_eq : @Local.is_used = @is_used := by
  funext M e idx
  simp only [Local.is_used, is_used, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, and_63]

/-- `colada.rs:894` `set_pnl`: the `Local` and `root` models of a PnL write and its `pnl_pos_tot` update are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_set_pnl_copy_eq : @Local.set_pnl = @set_pnl := by
  funext e idx p
  simp only [Local.set_pnl, set_pnl, local_modAcc_eq, local_acc_eq_acct, Local.posPart]

/-- `colada.rs:909` `set_capital`: the `Local` and `root` models of a capital write and its `c_tot` update are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_set_capital_copy_eq : @Local.set_capital = @set_capital := by
  funext e idx c
  simp only [Local.set_capital, set_capital, local_modAcc_eq, local_acc_eq_acct]

/-- `colada.rs:1319` `pay_fee_debt_from_capital`: the `Local` and `root` models of the capital swept into insurance for fee debt are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_pay_fee_debt_from_capital_copy_eq :
    @Local.pay_fee_debt_from_capital = @pay_fee_debt_from_capital := by
  funext e idx
  simp only [Local.pay_fee_debt_from_capital, pay_fee_debt_from_capital, local_modAcc_eq,
    local_acc_eq_acct, Local.creditInsurance, local_set_capital_copy_eq]

/-- `colada.rs:1910` `mark_pnl_for_position`: the `Local` and `root (`Liquidation.lean`)` models of the mark PnL of a position are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_mark_pnl_for_position_copy_eq :
    @Local.mark_pnl_for_position = @mark_pnl_for_position := by
  funext pos entry oracle
  simp only [Local.mark_pnl_for_position, mark_pnl_for_position, Local.okOr]
  split
  · rfl
  · split <;> (try split) <;> simp_all

/-! ## `Local` (lines 2676–3692) against the root models of lines 1649–2675 -/

/-- `colada.rs:2354` `update_warmup_slope`: the `Local` and `root (`Warmup.lean`)` models of the warmup restart are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. -/
theorem local_update_warmup_slope_copy_eq : @Local.update_warmup_slope = @update_warmup_slope := by
  funext M e idx
  simp only [Local.update_warmup_slope, update_warmup_slope, local_acc_eq_acct, local_modAcc_eq,
    local_is_used_copy_eq, keeper_is_used_copy_eq, keeper_acct_copy_eq,
    keeper_setAcct_copy_eq]
  all_goals rfl

/-- `colada.rs:2892` `account_equity_mtm_at_oracle`: the `KeeperLocal` and `root (`Trading.lean`)` models of mark-to-market equity are the same function, so every
    amount either one computes (and every theorem about one) holds for the other. The list `payDebt` over three
    buckets and the triple `payDebt3` pay the same debt out of the same buckets. -/
theorem keeper_account_equity_mtm_at_oracle_copy_eq :
    @KeeperLocal.account_equity_mtm_at_oracle = @account_equity_mtm_at_oracle := by
  funext e a p
  simp only [KeeperLocal.account_equity_mtm_at_oracle, account_equity_mtm_at_oracle,
    local_mark_pnl_for_position_copy_eq, keeper_effective_pos_pnl_copy_eq,
    local_effective_pos_pnl_copy_eq]
  all_goals rfl

/-- `colada.rs:2924` `is_above_margin_bps_mtm`: the `KeeperLocal` and root (`Trading.lean`) models
    of the margin test (equity strictly above `bps` of the notional) give the same answer for
    every account, price and requirement. -/
theorem keeper_is_above_margin_bps_mtm_copy_eq :
    @KeeperLocal.is_above_margin_bps_mtm = @is_above_margin_bps_mtm := by
  funext e a p bps
  simp only [KeeperLocal.is_above_margin_bps_mtm, is_above_margin_bps_mtm, notionalAt,
    keeper_account_equity_mtm_at_oracle_copy_eq]
  all_goals rfl

/-- `colada.rs:2941` `is_above_maintenance_margin_mtm`: the two models decide the maintenance
    test the same way, so liquidation (`wt/h`) and trading (`wt/i`) never disagree on who is
    under water. -/
theorem keeper_is_above_maintenance_margin_mtm_copy_eq :
    @KeeperLocal.is_above_maintenance_margin_mtm = @is_above_maintenance_margin_mtm := by
  funext e a p
  simp only [KeeperLocal.is_above_maintenance_margin_mtm, is_above_maintenance_margin_mtm,
    keeper_is_above_margin_bps_mtm_copy_eq]

/-! ## `KeeperLocal` against `Local` (the helpers both later parts re-modelled) -/

/-- `is_used`: the `wt/h` (`KeeperLocal`) and `wt/i` (`Local`) copies are the same function (both
    equal the root model). -/
theorem keeper_local_is_used_copy_eq : @KeeperLocal.is_used = @Local.is_used := by
  rw [keeper_is_used_copy_eq, local_is_used_copy_eq]

/-- `set_pnl`: the `wt/h` (`KeeperLocal`) and `wt/i` (`Local`) copies are the same function (both
    equal the root model). -/
theorem keeper_local_set_pnl_copy_eq : @KeeperLocal.set_pnl = @Local.set_pnl := by
  rw [keeper_set_pnl_copy_eq, local_set_pnl_copy_eq]

/-- `set_capital`: the `wt/h` (`KeeperLocal`) and `wt/i` (`Local`) copies are the same function (both
    equal the root model). -/
theorem keeper_local_set_capital_copy_eq : @KeeperLocal.set_capital = @Local.set_capital := by
  rw [keeper_set_capital_copy_eq, local_set_capital_copy_eq]

/-- `signed_residual`: the `wt/h` (`KeeperLocal`) and `wt/i` (`Local`) copies are the same function (both
    equal the root model). -/
theorem keeper_local_signed_residual_copy_eq : @KeeperLocal.signed_residual = @Local.signed_residual := by
  rw [keeper_signed_residual_copy_eq, local_signed_residual_copy_eq]

/-- `haircut_ratio`: the `wt/h` (`KeeperLocal`) and `wt/i` (`Local`) copies are the same function (both
    equal the root model). -/
theorem keeper_local_haircut_ratio_copy_eq : @KeeperLocal.haircut_ratio = @Local.haircut_ratio := by
  rw [keeper_haircut_ratio_copy_eq, local_haircut_ratio_copy_eq]

/-- `effective_pos_pnl`: the `wt/h` (`KeeperLocal`) and `wt/i` (`Local`) copies are the same function (both
    equal the root model). -/
theorem keeper_local_effective_pos_pnl_copy_eq : @KeeperLocal.effective_pos_pnl = @Local.effective_pos_pnl := by
  rw [keeper_effective_pos_pnl_copy_eq, local_effective_pos_pnl_copy_eq]

/-- `set_current_slot_monotonic`: the `wt/h` (`KeeperLocal`) and `wt/i` (`Local`) copies are the same function (both
    equal the root model). -/
theorem keeper_local_set_current_slot_monotonic_copy_eq : @KeeperLocal.set_current_slot_monotonic = @Local.set_current_slot_monotonic := by
  rw [keeper_set_current_slot_monotonic_copy_eq, local_set_current_slot_monotonic_copy_eq]

/-- `warmup_cap_for`: the `wt/h` (`KeeperLocal`) and `wt/i` (`Local`) copies are the same function (both
    equal the root model). -/
theorem keeper_local_warmup_cap_for_copy_eq : @KeeperLocal.warmup_cap_for = @Local.warmup_cap_for := by
  rw [keeper_warmup_cap_for_copy_eq, local_warmup_cap_for_copy_eq]

/-- `pay_fee_debt_from_capital`: the `wt/h` (`KeeperLocal`) and `wt/i` (`Local`) copies are the same function (both
    equal the root model). -/
theorem keeper_local_pay_fee_debt_from_capital_copy_eq : @KeeperLocal.pay_fee_debt_from_capital = @Local.pay_fee_debt_from_capital := by
  rw [keeper_pay_fee_debt_from_capital_copy_eq, local_pay_fee_debt_from_capital_copy_eq]

/-! ## `Arith` (machine-word helpers of the model) against `I128.lean` (the meaning of the
  deployed `I128`/`U128` methods, proven to refine the limb code) -/

/-- `i128.rs:67` `saturating_add`: `i128_sat_add` (Arith) is `I128::saturating_add` for every pair of
    integers: a saturating PnL or fee-credit update clamps exactly as the deployed wrapper does. -/
theorem link_i128_sat_add (a b : Int) : i128_sat_add a b = I128.saturatingAdd a b := by
  simp only [i128_sat_add, satI, I128.saturatingAdd, I128.clamp, I128.MIN, I128.MAX]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- `saturating_sub`: `i128_sat_sub` is `I128::saturating_sub` for every pair of integers. -/
theorem link_i128_sat_sub (a b : Int) : i128_sat_sub a b = I128.saturatingSub a b := by
  simp only [i128_sat_sub, satI, I128.saturatingSub, I128.clamp, I128.MIN, I128.MAX]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- `i128_sat_mul` is the clamped product `I128::mul` for every pair of integers. -/
theorem link_i128_sat_mul (a b : Int) : i128_sat_mul a b = I128.mul a b := by
  simp only [i128_sat_mul, satI, I128.mul, I128.clamp, I128.MIN, I128.MAX]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- `i128_sat_neg` is `I128::neg` (clamped negation: `-MIN` gives `MAX`) for every integer. -/
theorem link_i128_sat_neg (a : Int) : i128_sat_neg a = I128.neg a := by
  simp only [i128_sat_neg, satI, I128.neg, I128.clamp, I128.MIN, I128.MAX]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- `i128_sat_abs` is `I128::abs` (clamped: `|MIN|` gives `MAX`) for every integer. -/
theorem link_i128_sat_abs (a : Int) : i128_sat_abs a = I128.abs a := by
  simp only [i128_sat_abs, satI, I128.abs, I128.clamp, I128.MIN, I128.MAX]
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

/-- `i128_unsigned_abs` is `I128::unsigned_abs` for every integer. -/
theorem link_i128_unsigned_abs (a : Int) : i128_unsigned_abs a = I128.unsignedAbs a := rfl

/-- `i128_checked_add` is `I128::checked_add`: the same sum, `none` exactly when it leaves `i128`. -/
theorem link_i128_checked_add (a b : Int) : i128_checked_add a b = I128.checkedAdd a b := by
  simp only [i128_checked_add, chkI, I128.checkedAdd, I128.checked]
  split <;> split <;> (try simp only [I128.InRange, I128.MIN, I128.MAX] at *) <;> first | rfl | omega

/-- `i128_checked_sub` is `I128::checked_sub` for every pair of integers. -/
theorem link_i128_checked_sub (a b : Int) : i128_checked_sub a b = I128.checkedSub a b := by
  simp only [i128_checked_sub, chkI, I128.checkedSub, I128.checked]
  split <;> split <;> (try simp only [I128.InRange, I128.MIN, I128.MAX] at *) <;> first | rfl | omega

/-- `i128_checked_mul` is `I128::checked_mul`: a funding or mark product overflows in the model
    exactly when it overflows in the deployed wrapper. -/
theorem link_i128_checked_mul (a b : Int) : i128_checked_mul a b = I128.checkedMul a b := by
  simp only [i128_checked_mul, chkI, I128.checkedMul, I128.checked]
  split <;> split <;> (try simp only [I128.InRange, I128.MIN, I128.MAX] at *) <;> first | rfl | omega

/-- `i128_checked_div` is `I128::checked_div` (truncating; `none` on zero or `MIN / -1`). -/
theorem link_i128_checked_div (a b : Int) : i128_checked_div a b = I128.checkedDiv a b := by
  simp only [i128_checked_div, chkI, I128.checkedDiv, I128.checked]
  by_cases hb : b = 0
  · simp [hb]
  · simp only [hb, if_false]
    split <;> split <;> (try simp only [I128.InRange, I128.MIN, I128.MAX] at *) <;> first | rfl | omega

/-- `u128_sat_add` is `U128::saturating_add` for every pair of naturals: a capital or vault credit
    saturates exactly as the deployed wrapper does. -/
theorem link_u128_sat_add (a b : Nat) : u128_sat_add a b = U128.saturatingAdd a b := by
  simp only [u128_sat_add, satU, U128.saturatingAdd, U128.MAX]
  by_cases h : a + b ≤ 2 ^ 128 - 1
  · simp only [h, if_true]; split <;> (try split) <;> omega
  · simp only [h, if_false]; split <;> (try split) <;> omega

/-- `u128_sat_mul` is `U128::saturating_mul` for every pair of naturals. -/
theorem link_u128_sat_mul (a b : Nat) : u128_sat_mul a b = U128.saturatingMul a b := by
  simp only [u128_sat_mul, satU, U128.saturatingMul, U128.MAX]
  by_cases h : a * b ≤ 2 ^ 128 - 1
  · simp only [h, if_true]; split <;> (try split) <;> omega
  · simp only [h, if_false]; split <;> (try split) <;> omega

/-- `u128_sat_sub` is `U128::saturating_sub` when the minuend is a `u128` (`a ≤ u128::MAX`: every
    stored amount is a Rust `u128`). Without it they differ: `u128_sat_sub (2^128) 0 = 2^128 - 1`
    (Arith clamps) but `U128.saturatingSub (2^128) 0 = 2^128`; no Rust value reaches that input. -/
theorem link_u128_sat_sub (a b : Nat) (ha : a ≤ U128_MAX) :
    u128_sat_sub a b = U128.saturatingSub a b := by
  simp only [U128_MAX] at ha
  simp only [u128_sat_sub, satU, U128.saturatingSub]
  split <;> (try split) <;> omega

/-- `u128_checked_add` is `U128::checked_add`: `none` exactly when the sum leaves `u128`. -/
theorem link_u128_checked_add (a b : Nat) : u128_checked_add a b = U128.checkedAdd a b := by
  simp only [u128_checked_add, chkU, U128.checkedAdd, U128.checked]
  split <;> split <;> (try simp only [U128.InRange, U128.MAX] at *) <;> first | rfl | (congr 1; omega) | omega

/-- `u128_checked_sub` is `U128::checked_sub` when the minuend is a `u128` (`a ≤ u128::MAX`, as
    for every stored amount); for `a = 2^128`, `b = 0` Arith gives `none`, the wrapper `some`. -/
theorem link_u128_checked_sub (a b : Nat) (ha : a ≤ U128_MAX) :
    u128_checked_sub a b = U128.checkedSub a b := by
  simp only [U128_MAX] at ha
  simp only [u128_checked_sub, chkU, U128.checkedSub]
  split
  · rw [if_pos (by omega)]; congr 1; omega
  · rw [if_neg (by omega)]

/-- `u128_checked_mul` is `U128::checked_mul` for every pair of naturals. -/
theorem link_u128_checked_mul (a b : Nat) : u128_checked_mul a b = U128.checkedMul a b := by
  simp only [u128_checked_mul, chkU, U128.checkedMul, U128.checked]
  split <;> split <;> (try simp only [U128.InRange, U128.MAX] at *) <;> first | rfl | (congr 1; omega) | omega

/-- `u128_checked_div` is `U128::checked_div` (`none` on a zero divisor). -/
theorem link_u128_checked_div (a b : Nat) : u128_checked_div a b = U128.checkedDiv a b := rfl

/-- `u128_wrapping_add` is `U128::wrapping_add` (sum modulo `2^128`) for every pair of naturals. -/
theorem link_u128_wrapping_add (a b : Nat) : u128_wrapping_add a b = U128.wrappingAdd a b := by
  simp only [u128_wrapping_add, wrapU, U128.wrappingAdd]
  omega

end ColadaEngine.Percolator
