/-
  Liquidation and mark-to-oracle settlement (`percolator/src/colada.rs:1902–2322` and
  `2533–2672`): mark PnL, the closed-form liquidation amount, the liquidation fee, the partial
  and full oracle closes, `liquidate_at_oracle`, `settle_mark_to_oracle` and the account
  touches.
-/
import ColadaEngine.Percolator.Funding

namespace ColadaEngine.Percolator

open KeeperLocal

/-- `colada.rs:1910` `mark_pnl_for_position`: the profit (or loss) of closing `pos` base units
    bought at `entry` at the price `oracle`: `(oracle − entry) × |pos| / 10^6` for a long,
    `(entry − oracle) × |pos| / 10^6` for a short, truncated toward zero. `|i128::MIN|` is taken
    as `i128::MAX` (`saturating_abs_i128`). `Overflow` exactly when the `i128` product overflows. -/
def mark_pnl_for_position (pos : Int) (entry oracle : Nat) : Result Int :=
  if pos = 0 then .ok 0
  else
    let abs_pos := saturating_abs_i128 pos
    let diff : Int := if pos > 0 then i128_sat_sub oracle entry else i128_sat_sub entry oracle
    match i128_checked_mul diff abs_pos with
    | none => .error .Overflow
    | some v =>
      match i128_checked_div v 1000000 with
      | none => .error .Overflow
      | some r => .ok r

/-! ## KeeperLocal copies (owned by other modules; replaced at the merge) -/

namespace KeeperLocal

/-- Pay `debt` out of the buckets of `vs` in order (`colada.rs:2902–2908`, inner loop). -/
def payDebt : List Nat → Nat → List Nat
  | [], _ => []
  | v :: vs, debt => let paid := min v debt; (v - paid) :: payDebt vs (debt - paid)

/-- `colada.rs:2892` `account_equity_mtm_at_oracle`: capital + haircut positive PnL + positive
    mark, minus negative PnL and negative mark (each loss eats the buckets in that order), minus
    fee debt; floored at 0, and 0 when the mark overflows. -/
def account_equity_mtm_at_oracle (e : RiskEngine) (a : Account) (oracle_price : Nat) : Nat :=
  match mark_pnl_for_position a.position_size a.entry_price oracle_price with
  | .error _ => 0
  | .ok mark =>
    let pnl := a.pnl
    let positive := [a.capital, effective_pos_pnl e pnl, clamp_pos_i128 mark]
    let positive := payDebt positive (min pnl 0).natAbs
    let positive := payDebt positive (min mark 0).natAbs
    let eq := u128_sat_add (u128_sat_add (positive.getD 0 0) (positive.getD 1 0)) (positive.getD 2 0)
    let fee_debt := if a.fee_credits < 0 then neg_i128_to_u128 a.fee_credits else 0
    u128_sat_sub eq fee_debt

/-- `colada.rs:2924` `is_above_margin_bps_mtm`: equity strictly above `bps` of the position's
    notional `|pos| × oracle / 10^6` (both floors, saturating products). -/
def is_above_margin_bps_mtm (e : RiskEngine) (a : Account) (oracle_price bps : Nat) : Bool :=
  let equity := account_equity_mtm_at_oracle e a oracle_price
  let position_value := mul_u128 (saturating_abs_i128 a.position_size).toNat oracle_price / 1000000
  let margin_required := mul_u128 position_value bps / 10000
  decide (equity > margin_required)

/-- `colada.rs:2941` `is_above_maintenance_margin_mtm`. -/
def is_above_maintenance_margin_mtm (e : RiskEngine) (a : Account) (oracle_price : Nat) : Bool :=
  is_above_margin_bps_mtm e a oracle_price e.params.maintenance_margin_bps

/-- The common body of `colada.rs:1190` and `1257` after the `dt == 0` return: charge
    `fee_per_slot × dt` against fee credits, pay any debt from capital into insurance.
    Returns the new state and the amount paid from capital. -/
def charge_maintenance (e : RiskEngine) (idx now_slot dt : Nat) : RiskEngine × Nat :=
  let due := u128_sat_mul e.params.maintenance_fee_per_slot dt
  let e := setAcct e idx { acct e idx with last_fee_slot := now_slot }
  let e := setAcct e idx { acct e idx with
    fee_credits := i128_sat_sub (acct e idx).fee_credits (u128_as_i128 due) }
  if (acct e idx).fee_credits < 0 then
    let owed := neg_i128_to_u128 (acct e idx).fee_credits
    let current_cap := (acct e idx).capital
    let pay := min owed current_cap
    let e := set_capital e idx (u128_sat_sub current_cap pay)
    let e := { e with insurance_fund :=
      { balance := u128_sat_add e.insurance_fund.balance pay,
        fee_revenue := u128_sat_add e.insurance_fund.fee_revenue pay } }
    let e := setAcct e idx { acct e idx with
      fee_credits := i128_sat_add (acct e idx).fee_credits (u128_as_i128 pay) }
    (e, pay)
  else (e, 0)

/-- `colada.rs:1190` `settle_maintenance_fee`: charge the maintenance fee since
    `last_fee_slot`; `Unauthorized` on an unused slot; `Undercollateralized` (AFTER the fee is
    written) when the account holds a position below maintenance margin. -/
def settle_maintenance_fee (M : Nat) (idx now_slot oracle_price : Nat) : EngM Nat := do
  let e ← get
  if idx ≥ M ∨ !is_used M e idx then throwR .Unauthorized
  let dt := u64_sat_sub now_slot (acct e idx).last_fee_slot
  if dt = 0 then return 0
  let (e, paid) := charge_maintenance e idx now_slot dt
  set e
  if (acct e idx).position_size ≠ 0 then
    if !is_above_maintenance_margin_mtm e (acct e idx) oracle_price then
      throwR .Undercollateralized
  return paid

/-- `colada.rs:1257` `settle_maintenance_fee_best_effort_for_crank`: the same charge without the
    margin check; fails (before any write) only on an unused slot. -/
def settle_maintenance_fee_best_effort_for_crank (M : Nat) (e : RiskEngine) (idx now_slot : Nat) :
    Result (RiskEngine × Nat) :=
  if idx ≥ M ∨ !is_used M e idx then .error .Unauthorized
  else
    let dt := u64_sat_sub now_slot (acct e idx).last_fee_slot
    if dt = 0 then .ok (e, 0)
    else .ok (charge_maintenance e idx now_slot dt)

/-- `colada.rs:1356` `avail_gross_of`: unreserved positive PnL. -/
def avail_gross_of (e : RiskEngine) (idx : Nat) : Nat :=
  let a := acct e idx
  u128_sat_sub (clamp_pos_i128 a.pnl) a.reserved_pnl

end KeeperLocal

/-! ## Liquidation amount and fee (`colada.rs:1932–2054`) -/

/-- `colada.rs:1946` `compute_liquidation_close_amount`: how much of the position to close so
    the rest meets `maintenance + buffer` bps at the current MTM equity, returned as
    `(close_abs, is_full_close)`. Full close when the equity product overflows, when
    `oracle × target_bps` is 0 or overflows, or when the remainder would be below
    `min_liquidation_abs` (dust kill-switch). One unit more than the floor is closed. -/
def compute_liquidation_close_amount (e : RiskEngine) (a : Account) (oracle_price : Nat) :
    Nat × Bool :=
  let abs_pos := (saturating_abs_i128 a.position_size).toNat
  if abs_pos = 0 then (0, false)
  else
    let equity := account_equity_mtm_at_oracle e a oracle_price
    let target_bps := u64_sat_add e.params.maintenance_margin_bps e.params.liquidation_buffer_bps
    match u128_checked_mul equity 10000000000 with
    | none => (abs_pos, true)
    | some numerator =>
      match u128_checked_mul oracle_price target_bps with
      | none => (abs_pos, true)
      | some denominator =>
        if denominator = 0 then (abs_pos, true)
        else
          let safe := min (numerator / denominator) abs_pos
          let safe := if safe > 0 then safe - 1 else safe
          let close_abs := u128_sat_sub abs_pos safe
          let remaining := u128_sat_sub abs_pos close_abs
          if remaining < e.params.min_liquidation_abs then (abs_pos, true)
          else (close_abs, close_abs == abs_pos)

/-- `colada.rs:2002` `liquidation_fee_for_abs`: `ceil(notional × fee_bps / 10_000)` on the
    notional `floor(closed × oracle / 10^6)`; 0 for a zero notional or zero fee rate.
    `none` = the panic of the plain `+ 9999` when the saturating product is within 9999 of
    `u128::MAX` (unreachable while `closed ≤ MAX_POSITION_ABS` and `fee_bps ≤ 10_000`). -/
def liquidation_fee_for_abs (e : RiskEngine) (closed_abs oracle_price : Nat) : Option Nat :=
  let notional := mul_u128 closed_abs oracle_price / 1000000
  if notional > 0 ∧ e.params.liquidation_fee_bps > 0 then
    (u128_add_strict (mul_u128 notional e.params.liquidation_fee_bps) 9999).map (· / 10000)
  else some 0

/-- `colada.rs:2011` `charge_liquidation_fee_delta`: charge, from capital only and into
    insurance, the part of the (capped) fee on `total_closed_abs` not yet paid; returns the
    updated amount paid so far. -/
def charge_liquidation_fee_delta (idx total_closed_abs oracle_price fee_paid_so_far : Nat) :
    EngM Nat := do
  let e ← get
  let total_fee_raw ← strict (liquidation_fee_for_abs e total_closed_abs oracle_price)
  let total_fee := min total_fee_raw e.params.liquidation_fee_cap
  let fee_delta := u128_sat_sub total_fee fee_paid_so_far
  if fee_delta = 0 then return fee_paid_so_far
  let account_capital := (acct e idx).capital
  let pay := min fee_delta account_capital
  if pay = 0 then return fee_paid_so_far
  let e := set_capital e idx (u128_sat_sub account_capital pay)
  set { e with insurance_fund :=
    { balance := u128_sat_add e.insurance_fund.balance pay,
      fee_revenue := u128_sat_add e.insurance_fund.fee_revenue pay } }
  return u128_sat_add fee_paid_so_far pay

/-! ## Oracle closes (`colada.rs:2056–2240`) -/

/-- The outcome of closing nothing. -/
def ClosedOutcome.noClose (cap : Nat) : ClosedOutcome :=
  { abs_pos := 0, mark_pnl := 0, cap_before := cap, cap_after := cap, position_was_closed := false }

/-- `colada.rs:2162` `oracle_close_position_core`: close the whole position at the oracle:
    realize the mark (a mark overflow is booked as a loss of all capital), zero the position,
    reset the entry, reduce open interest and the LP aggregates (`Overflow` if they would go
    below zero — AFTER pnl and position are written), settle warmup, write off negative PnL. -/
def oracle_close_position_core (M idx oracle_price : Nat) : EngM ClosedOutcome := do
  let e ← get
  if (acct e idx).position_size = 0 then return ClosedOutcome.noClose (acct e idx).capital
  let pos := (acct e idx).position_size
  let abs_pos := (saturating_abs_i128 pos).toNat
  let entry := (acct e idx).entry_price
  let cap_before := (acct e idx).capital
  let mark_pnl := match mark_pnl_for_position pos entry oracle_price with
    | .ok p => p
    | .error _ => -u128_to_i128_clamped cap_before
  let new_pnl := i128_sat_add (acct e idx).pnl mark_pnl
  let e := set_pnl e idx new_pnl
  let e := setAcct e idx { acct e idx with position_size := 0, entry_price := oracle_price }
  set e
  let oi ← someOr (u128_checked_sub e.total_open_interest abs_pos) .Overflow
  let e := { e with total_open_interest := oi }
  set e
  if (acct e idx).is_lp then
    let n ← someOr (i128_checked_sub e.net_lp_pos pos) .Overflow
    set { e with net_lp_pos := n }
    let e ← get
    let s ← someOr (u128_checked_sub e.lp_sum_abs abs_pos) .Overflow
    set { e with lp_sum_abs := s }
  liftStep (fun e => settle_warmup_to_capital M e idx)
  let e ← get
  if (acct e idx).pnl < 0 then set (set_pnl e idx 0)
  let e ← get
  return { abs_pos := abs_pos, mark_pnl := mark_pnl, cap_before := cap_before,
           cap_after := (acct e idx).capital, position_was_closed := true }

/-- `colada.rs:2056` `oracle_close_position_slice_core`: close `close_abs` units of the
    position at the oracle (entry unchanged); delegates to the full close when
    `close_abs ≥ |pos|`. Same write order and late `Overflow` checks as the full close. -/
def oracle_close_position_slice_core (M idx oracle_price close_abs : Nat) :
    EngM ClosedOutcome := do
  let e ← get
  let pos := (acct e idx).position_size
  let current_abs_pos := (saturating_abs_i128 pos).toNat
  if close_abs = 0 ∨ current_abs_pos = 0 then return ClosedOutcome.noClose (acct e idx).capital
  if close_abs ≥ current_abs_pos then return ← oracle_close_position_core M idx oracle_price
  let entry := (acct e idx).entry_price
  let cap_before := (acct e idx).capital
  let diff : Int := if pos > 0 then i128_sat_sub oracle_price entry
                    else i128_sat_sub entry oracle_price
  let mark_pnl := match (i128_checked_mul diff close_abs).bind (fun v => i128_checked_div v 1000000) with
    | some p => p
    | none => -u128_to_i128_clamped cap_before
  let new_pnl := i128_sat_add (acct e idx).pnl mark_pnl
  let e := set_pnl e idx new_pnl
  let new_abs_pos := u128_sat_sub current_abs_pos close_abs
  let e := setAcct e idx { acct e idx with
    position_size := if pos > 0 then (new_abs_pos : Int) else -(new_abs_pos : Int) }
  set e
  let oi ← someOr (u128_checked_sub e.total_open_interest close_abs) .Overflow
  let e := { e with total_open_interest := oi }
  set e
  if (acct e idx).is_lp then
    let new_pos := (acct e idx).position_size
    let n ← someOr ((i128_checked_sub e.net_lp_pos pos).bind (fun v => i128_checked_add v new_pos))
      .Overflow
    set { e with net_lp_pos := n }
    let e ← get
    let s ← someOr (u128_checked_sub e.lp_sum_abs close_abs) .Overflow
    set { e with lp_sum_abs := s }
  liftStep (fun e => settle_warmup_to_capital M e idx)
  let e ← get
  if (acct e idx).pnl < 0 then set (set_pnl e idx 0)
  let e ← get
  return { abs_pos := close_abs, mark_pnl := mark_pnl, cap_before := cap_before,
           cap_after := (acct e idx).capital, position_was_closed := true }

/-! ## Mark settlement and touches (`colada.rs:2533–2672`, `1340–1380`) -/

/-- `colada.rs:2539` `settle_mark_to_oracle`: realize the mark PnL into PnL (checked add) and
    reset the entry to the oracle. `AccountNotFound`, `Overflow`: before any write. -/
def settle_mark_to_oracle (M : Nat) (e : RiskEngine) (idx oracle_price : Nat) : Result RiskEngine :=
  if idx ≥ M ∨ !is_used M e idx then .error .AccountNotFound
  else if (acct e idx).position_size = 0 then
    .ok (setAcct e idx { acct e idx with entry_price := oracle_price })
  else
    match mark_pnl_for_position (acct e idx).position_size (acct e idx).entry_price oracle_price with
    | .error err => .error err
    | .ok mark =>
      match i128_checked_add (acct e idx).pnl mark with
      | none => .error .Overflow
      | some new_pnl =>
        let e := set_pnl e idx new_pnl
        .ok (setAcct e idx { acct e idx with entry_price := oracle_price })

/-- `colada.rs:2574` `settle_mark_to_oracle_best_effort`: the same with a saturating add.
    It still fails with `Overflow` when the mark itself overflows (`?` at `colada.rs:2584`). -/
def settle_mark_to_oracle_best_effort (M : Nat) (e : RiskEngine) (idx oracle_price : Nat) :
    Result RiskEngine :=
  if idx ≥ M ∨ !is_used M e idx then .error .AccountNotFound
  else if (acct e idx).position_size = 0 then
    .ok (setAcct e idx { acct e idx with entry_price := oracle_price })
  else
    match mark_pnl_for_position (acct e idx).position_size (acct e idx).entry_price oracle_price with
    | .error err => .error err
    | .ok mark =>
      let e := set_pnl e idx (i128_sat_add (acct e idx).pnl mark)
      .ok (setAcct e idx { acct e idx with entry_price := oracle_price })

/-- Lift `settle_maintenance_fee_best_effort_for_crank` (`let _ = ...?`: the amount is dropped,
    the error propagates). -/
def fee_best_effortM (M idx now_slot : Nat) : EngM Unit := do
  let e ← get
  match settle_maintenance_fee_best_effort_for_crank M e idx now_slot with
  | .ok (e', _) => set e'
  | .error err => throwR err

/-- `colada.rs:2604` `touch_account_full`: funding, mark settlement (restarting warmup when the
    available profit grew), maintenance fee, warmup, fee-debt sweep, then
    `Undercollateralized` if a position is left below maintenance margin. -/
def touch_account_full (M idx now_slot oracle_price : Nat) : EngM Unit := do
  liftStep (fun e => set_current_slot_monotonic e now_slot)
  liftStep (fun e => touch_account M e idx)
  let e ← get
  let old_avail_gross :=
    let pnl := (acct e idx).pnl
    if pnl > 0 then u128_sat_sub pnl.toNat (acct e idx).reserved_pnl else 0
  liftStep (fun e => settle_mark_to_oracle M e idx oracle_price)
  let e ← get
  let new_avail_gross :=
    let pnl := (acct e idx).pnl
    if pnl > 0 then u128_sat_sub pnl.toNat (acct e idx).reserved_pnl else 0
  if new_avail_gross > old_avail_gross then
    liftStep (fun e => update_warmup_slope M e idx)
  let _ ← settle_maintenance_fee M idx now_slot oracle_price
  liftStep (fun e => settle_warmup_to_capital M e idx)
  modify (fun e => pay_fee_debt_from_capital e idx)
  let e ← get
  if (acct e idx).position_size ≠ 0 then
    if !is_above_maintenance_margin_mtm e (acct e idx) oracle_price then
      throwR .Undercollateralized

/-- `colada.rs:2659` `touch_account_for_crank`: funding then maintenance fee. Private and never
    called in the crate (dead code); modelled for completeness. -/
def touch_account_for_crank (M idx now_slot oracle_price : Nat) : EngM Unit := do
  liftStep (fun e => touch_account M e idx)
  let _ ← settle_maintenance_fee M idx now_slot oracle_price

/-- `colada.rs:1340` `touch_account_for_force_realize` (local copy): funding, checked mark
    settlement, best-effort fee. -/
def KeeperLocal.touch_account_for_force_realize (M idx now_slot oracle_price : Nat) : EngM Unit := do
  liftStep (fun e => touch_account M e idx)
  liftStep (fun e => settle_mark_to_oracle M e idx oracle_price)
  fee_best_effortM M idx now_slot

/-- `colada.rs:1362` `touch_account_for_liquidation` (local copy): funding, saturating mark
    settlement (warmup restarted if available profit grew), best-effort fee. -/
def KeeperLocal.touch_account_for_liquidation (M idx now_slot oracle_price : Nat) : EngM Unit := do
  liftStep (fun e => touch_account M e idx)
  let old_avail_gross := avail_gross_of (← get) idx
  liftStep (fun e => settle_mark_to_oracle_best_effort M e idx oracle_price)
  if avail_gross_of (← get) idx > old_avail_gross then
    liftStep (fun e => update_warmup_slope M e idx)
  fee_best_effortM M idx now_slot

/-! ## `liquidate_at_oracle` (`colada.rs:2242`) -/

/-- `colada.rs:2242` `liquidate_at_oracle`: if the account is below maintenance margin after
    settlement, close the amount from `compute_liquidation_close_amount` (a partial close that
    fails with `Overflow` falls back to a full close from the partly written state), charge the
    liquidation fee, and close the rest if the remainder is still below the target margin.
    `Ok(false)` when nothing is closed. -/
def liquidate_at_oracle (M idx now_slot oracle_price : Nat) : EngM Bool := do
  liftStep (fun e => set_current_slot_monotonic e now_slot)
  let e ← get
  if idx ≥ M ∨ !is_used M e idx then return false
  if oracle_price = 0 ∨ oracle_price > MAX_ORACLE_PRICE then throwR .Overflow
  if (acct e idx).position_size = 0 then return false
  touch_account_for_liquidation M idx now_slot oracle_price
  let e ← get
  let account := acct e idx
  if is_above_maintenance_margin_mtm e account oracle_price then return false
  let (close_abs, is_full_close) := compute_liquidation_close_amount e account oracle_price
  if close_abs = 0 then return false
  let outcome ←
    if is_full_close then oracle_close_position_core M idx oracle_price
    else do
      match ← tryR (oracle_close_position_slice_core M idx oracle_price close_abs) with
      | .ok r => pure r
      | .error .Overflow => oracle_close_position_core M idx oracle_price
      | .error err => throwR err
  if !outcome.position_was_closed then return false
  let mut abs_total := outcome.abs_pos
  let mut fee_paid ← charge_liquidation_fee_delta idx abs_total oracle_price 0
  let e ← get
  if (acct e idx).position_size ≠ 0 then
    let target_bps := u64_sat_add e.params.maintenance_margin_bps e.params.liquidation_buffer_bps
    if !is_above_margin_bps_mtm e (acct e idx) oracle_price target_bps then
      let fallback ← oracle_close_position_core M idx oracle_price
      if fallback.position_was_closed then
        abs_total := u128_sat_add abs_total fallback.abs_pos
        fee_paid ← charge_liquidation_fee_delta idx abs_total oracle_price fee_paid
  modify (fun e => { e with lifetime_liquidations := u64_sat_add e.lifetime_liquidations 1 })
  return true

/-! ## Spot checks against values computed by hand from the Rust -/

-- long 3 units bought at 100, oracle 1_000_100: (1_000_100 − 100) × 3 / 10^6 = 3
example : mark_pnl_for_position 3 100 1000100 = .ok 3 := rfl
-- short 3 units at 1_000_100, oracle 100: profit 3
example : mark_pnl_for_position (-3) 1000100 100 = .ok 3 := rfl
-- a loss truncates toward zero: long 1 unit, 500_000 below entry → −0.5 → 0
example : mark_pnl_for_position 1 1000000 500000 = .ok 0 := rfl
example : mark_pnl_for_position 0 5 7 = .ok 0 := rfl
-- the i128 product overflows
example : mark_pnl_for_position I128_MAX 0 2 = .error .Overflow := rfl
-- fee: 5 units at 10^6 → notional 5; 100 bps → ceil(500 / 10^4) = 1
example (e : RiskEngine) (h : e.params.liquidation_fee_bps = 100) :
    liquidation_fee_for_abs e 5 1000000 = some 1 := by
  simp [liquidation_fee_for_abs, h, mul_u128, u128_sat_mul, satU, u128_add_strict,
    u128_checked_add, chkU]

-- The names these helpers had before the merge (`Local.*`), kept as aliases.
namespace Local
export KeeperLocal (payDebt account_equity_mtm_at_oracle is_above_margin_bps_mtm is_above_maintenance_margin_mtm charge_maintenance settle_maintenance_fee_best_effort_for_crank avail_gross_of)
end Local

end ColadaEngine.Percolator
