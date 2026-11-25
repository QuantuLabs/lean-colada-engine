/-
  `percolator/src/colada.rs` lines 2675–2865 (Deposits and Withdrawals) and 3567–3585
  (`top_up_insurance_fund`).
-/
import ColadaEngine.Percolator.Trading

namespace ColadaEngine.Percolator
open Local

/-- `colada.rs:2701–2725`: accrue the maintenance fee since `last_fee_slot` against fee credits
    (no margin check), then pay fee debt out of the deposit first. Returns the account and the
    part of the deposit left for capital. `due as i128` and `pay as i128` are `as` casts. -/
def depositFeeCore (fee_per_slot : Nat) (a : Account) (amount now_slot : Nat) :
    Account × Nat × Nat :=
  let dt := u64_sat_sub now_slot a.last_fee_slot
  let a :=
    if dt > 0 then
      let due := u128_sat_mul fee_per_slot dt
      { a with last_fee_slot := now_slot,
               fee_credits := i128_sat_sub a.fee_credits (u128_as_i128 due) }
    else a
  if a.fee_credits < 0 then
    let owed := neg_i128_to_u128 a.fee_credits
    let pay := min owed amount
    ({ a with fee_credits := i128_sat_add a.fee_credits (u128_as_i128 pay) }, amount - pay, pay)
  else (a, amount, 0)

/-- `colada.rs:2684` `deposit`: the vault receives the whole `amount`; accrued maintenance-fee
    debt is paid from it into insurance first and the rest becomes capital; then warmup and
    remaining fee debt are settled. -/
def deposit (M : Nat) (e : RiskEngine) (idx amount now_slot : Nat) : Result RiskEngine := do
  let e ← set_current_slot_monotonic e now_slot
  if !is_used M e idx then throw .AccountNotFound
  check_inflow e amount amount amount (acc e idx).capital
  let (a, deposit_remaining, pay) :=
    depositFeeCore e.params.maintenance_fee_per_slot (acc e idx) amount now_slot
  let e := setAcc e idx a
  let e := creditInsurance e pay
  let e := { e with vault := add_u128 e.vault amount }
  let new_cap := add_u128 (acc e idx).capital deposit_remaining
  let e := set_capital e idx new_cap
  let e ← settle_warmup_to_capital M e idx
  pure (pay_fee_debt_from_capital e idx)

/-- `colada.rs:2803–2830`: the mark-to-market equity the account would have after the
    withdrawal, with the pre-withdrawal haircut, minus fee debt; 0 if the mark PnL overflows. -/
def withdrawEquityAfter (e : RiskEngine) (new_capital : Nat) (pnl position_size : Int)
    (entry_price : Nat) (fee_credits : Int) (oracle_price : Nat) : Nat :=
  let eq :=
    match mark_pnl_for_position position_size entry_price oracle_price with
    | .ok mark_pnl =>
      let new_eq_i := i128_sat_add (i128_sat_add (i128_sat_add (u128_to_i128_clamped new_capital)
        (min pnl 0)) (u128_to_i128_clamped (effective_pos_pnl e pnl))) mark_pnl
      if new_eq_i > 0 then new_eq_i.toNat else 0
    | .error _ => 0
  let fee_debt := if fee_credits < 0 then neg_i128_to_u128 fee_credits else 0
  u128_sat_sub eq fee_debt

/-- `colada.rs:2793–2855`: on the touched engine, refuse if capital is short or if a position would
    end below initial margin at the oracle price; pay `amount` of capital out of the vault; refuse
    (re-checked after the commit) unless strictly above maintenance margin. -/
def withdrawCommit (e : RiskEngine) (idx amount oracle_price : Nat) : Result RiskEngine :=
  let a := acc e idx
  let old_capital := a.capital
  if old_capital < amount then .error .InsufficientBalance
  else
    let new_capital := sub_u128 old_capital amount
    let new_equity_mtm :=
      withdrawEquityAfter e new_capital a.pnl a.position_size a.entry_price a.fee_credits
        oracle_price
    let initial_margin_required :=
      mul_u128 (notionalAt a.position_size oracle_price) e.params.initial_margin_bps / 10000
    if a.position_size ≠ 0 ∧ new_equity_mtm < initial_margin_required then
      .error .Undercollateralized
    else
      let e := set_capital e idx new_capital
      let e := { e with vault := sub_u128 e.vault amount }
      if (acc e idx).position_size ≠ 0 ∧ !is_above_maintenance_margin_mtm e (acc e idx) oracle_price
      then .error .Undercollateralized
      else .ok e

/-- `colada.rs:2747` `withdraw`: after full settlement, pay `amount` of capital out of the vault,
    refused if capital is short, if a position would end below initial margin at the oracle price,
    or (re-checked after the commit) not strictly above maintenance margin. The
    `#[cfg(any(test, kani))] debug_assert!` at 2857 is test-only. -/
def withdraw (M : Nat) (e : RiskEngine) (idx amount now_slot oracle_price : Nat) :
    Result RiskEngine := do
  let e ← set_current_slot_monotonic e now_slot
  if oracle_price = 0 ∨ oracle_price > MAX_ORACLE_PRICE then throw .Overflow
  require_fresh_crank e now_slot
  require_recent_full_sweep e now_slot
  if !is_used M e idx then throw .AccountNotFound
  let e ← touch_account_full M e idx now_slot oracle_price
  withdrawCommit e idx amount oracle_price

/-- `colada.rs:3573` `top_up_insurance_fund`: add `amount` to both the vault and the insurance
    balance; report whether insurance is now strictly above the risk-reduction threshold. -/
def top_up_insurance_fund (e : RiskEngine) (amount : Nat) : Result (RiskEngine × Bool) := do
  check_inflow e amount amount 0 0
  let e := { e with vault := add_u128 e.vault amount }
  let e := { e with insurance_fund :=
    { e.insurance_fund with balance := add_u128 e.insurance_fund.balance amount } }
  pure (e, decide (e.insurance_fund.balance > e.params.risk_reduction_threshold))

end ColadaEngine.Percolator
