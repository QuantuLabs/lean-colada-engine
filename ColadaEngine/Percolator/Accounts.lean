/-
  Engine construction, parameter sanitizing, small validators, slot allocation and account
  creation (`colada.rs:653–1170`).

  A Rust `assert!` / index panic aborts the transaction; functions that can panic return
  `Option` with `none` for the panic.
-/
import ColadaEngine.Percolator.Aggregates

namespace ColadaEngine.Percolator

/-- `colada.rs:653` `sanitize_params`: panics (`none`) unless maintenance ≤ initial margin and
    both fee rates are ≤ 100 %; then floors the warmup period at one slot and clamps the funding
    cap (≤ 100 bps/slot), the crank staleness (< warmup period), `max_accounts`
    (≤ `MAX_ACCOUNTS`) and the execution-price deviation (≤ 100 %). -/
def sanitize_params (M : Nat) (p : RiskParams) : Option RiskParams :=
  if ¬ (p.maintenance_margin_bps ≤ p.initial_margin_bps) then none
  else if ¬ (p.trading_fee_bps ≤ 10000 ∧ p.liquidation_fee_bps ≤ 10000) then none
  else
    let p := if p.warmup_period_slots = 0 then { p with warmup_period_slots := 1 } else p
    let p := { p with
      max_funding_rate_bps_per_slot :=
        min p.max_funding_rate_bps_per_slot ABSOLUTE_MAX_FUNDING_RATE_BPS_PER_SLOT }
    let p := { p with
      max_crank_staleness_slots :=
        min p.max_crank_staleness_slots (u64_sat_sub p.warmup_period_slots 1) }
    let p := { p with max_accounts := min p.max_accounts (as_u64 M) }
    let p := { p with max_exec_deviation_bps := min p.max_exec_deviation_bps 10000 }
    some p

/-- `colada.rs:685` `effective_max_funding_rate_bps_per_slot`: the configured funding-rate cap,
    never above the absolute 100 bps/slot. -/
def effective_max_funding_rate_bps_per_slot (e : RiskEngine) : Nat :=
  min e.params.max_funding_rate_bps_per_slot ABSOLUTE_MAX_FUNDING_RATE_BPS_PER_SLOT

/-- `colada.rs:693` `validate_funding_rate`: `Overflow` when `|rate|` exceeds the cap. -/
def validate_funding_rate (e : RiskEngine) (rate_bps_per_slot : Int) : Result Unit :=
  if i64_unsigned_abs rate_bps_per_slot > effective_max_funding_rate_bps_per_slot e then
    .error .Overflow
  else .ok ()

/-- `colada.rs:701` `validate_exec_price_deviation`: `InvalidMatchingEngine` when the fill price
    is more than `max_exec_deviation_bps` away from the oracle (floor of `|Δ|·10⁴ / oracle`).
    Precondition: `oracle_price ≠ 0` (Rust divides by it; the only caller, `execute_trade`,
    rejects a zero oracle first). -/
def validate_exec_price_deviation (e : RiskEngine) (oracle_price exec_price : Nat) : Result Unit :=
  let diff := u64_abs_diff oracle_price exec_price
  let deviation_bps := mul_u128 diff 10000 / oracle_price
  if deviation_bps > e.params.max_exec_deviation_bps then .error .InvalidMatchingEngine
  else .ok ()

/-- `colada.rs:711` `set_current_slot_monotonic`: `Unauthorized` if the clock would go back. -/
def set_current_slot_monotonic (e : RiskEngine) (now_slot : Nat) : Result RiskEngine :=
  if now_slot < e.current_slot then .error .Unauthorized
  else .ok { e with current_slot := now_slot }

/-- `colada.rs:720` `warmup_cap_for`: how much of `avail_gross` has vested after
    `elapsed_slots` (`slope · elapsed`, saturating; all of it once the period is over). -/
def warmup_cap_for (e : RiskEngine) (avail_gross slope elapsed_slots : Nat) : Nat :=
  if avail_gross = 0 then 0
  else
    let period := e.params.warmup_period_slots
    if period = 0 ∨ elapsed_slots ≥ period then avail_gross
    else min avail_gross (mul_u128 slope elapsed_slots)

/-- The initial free list `0 → 1 → … → MAX_ACCOUNTS−1 → u16::MAX` (`colada.rs:774`, `:825`). -/
def initial_next_free (M : Nat) : Array Nat :=
  (Array.range M).map fun i => if i + 1 < M then usize_as_u16 (i + 1) else U16_MAX

/-- `colada.rs:735` `new`: an empty engine with sanitized parameters (`none` if
    `sanitize_params` panics). -/
def RiskEngine.new (M : Nat) (params : RiskParams) : Option RiskEngine :=
  (sanitize_params M params).map fun params =>
    { vault := 0
      insurance_fund := { balance := 0, fee_revenue := 0 }
      params := params
      current_slot := 0
      funding_index_qpb_e6 := 0
      last_funding_slot := 0
      funding_rate_bps_per_slot_last := 0
      last_crank_slot := 0
      max_crank_staleness_slots := params.max_crank_staleness_slots
      total_open_interest := 0
      c_tot := 0
      pnl_pos_tot := 0
      liq_cursor := 0
      gc_cursor := 0
      last_full_sweep_start_slot := 0
      last_full_sweep_completed_slot := 0
      crank_cursor := 0
      sweep_start_idx := 0
      lifetime_liquidations := 0
      lifetime_force_realize_closes := 0
      net_lp_pos := 0
      lp_sum_abs := 0
      lp_max_abs := 0
      lp_max_abs_sweep := 0
      used := Array.replicate (BITMAP_WORDS M) 0
      num_used_accounts := 0
      next_account_id := 0
      free_head := 0
      next_free := initial_next_free M
      accounts := Array.replicate M empty_account }

/-- `colada.rs:789` `init_in_place`: `Unauthorized` unless the listed fields are zero (the
    accounts, the LP aggregates, the cursors and counters are NOT checked); `Overflow` for
    invalid margin/fee parameters; then installs sanitized parameters and the free list. -/
def init_in_place (M : Nat) (e : RiskEngine) (params : RiskParams) : Result RiskEngine :=
  if e.vault ≠ 0 ∨ e.insurance_fund.balance ≠ 0 ∨ e.insurance_fund.fee_revenue ≠ 0 ∨
      e.current_slot ≠ 0 ∨ e.funding_index_qpb_e6 ≠ 0 ∨ e.last_funding_slot ≠ 0 ∨
      e.funding_rate_bps_per_slot_last ≠ 0 ∨ e.last_crank_slot ≠ 0 ∨
      e.total_open_interest ≠ 0 ∨ e.c_tot ≠ 0 ∨ e.pnl_pos_tot ≠ 0 ∨
      e.num_used_accounts ≠ 0 ∨ e.next_account_id ≠ 0 ∨ e.free_head ≠ 0 ∨
      e.used.any (· ≠ 0) ∨ e.next_free.any (· ≠ 0) then
    .error .Unauthorized
  else if params.maintenance_margin_bps > params.initial_margin_bps ∨
      params.trading_fee_bps > 10000 ∨ params.liquidation_fee_bps > 10000 then
    .error .Overflow
  else
    match sanitize_params M params with
    | none => .error .Overflow  -- unreachable: the checks above are exactly the asserts
    | some params =>
      .ok { e with params := params
                   max_crank_staleness_slots := params.max_crank_staleness_slots
                   next_free := initial_next_free M }

/-- `colada.rs:1023` `alloc_slot`: pop the free-list head and mark it used; `Overflow` when
    the free list is empty (`free_head = u16::MAX`). -/
def alloc_slot (e : RiskEngine) : Result (RiskEngine × Nat) :=
  if e.free_head = U16_MAX then .error .Overflow
  else
    let idx := e.free_head
    let e := { e with free_head := e.next_free.getD idx 0 }
    let e := set_used e idx
    let e := { e with num_used_accounts := u16_sat_add e.num_used_accounts 1 }
    .ok (e, idx)

/-- `colada.rs:1050` `check_inflow`: `Overflow` unless vault + amount, insurance + fee,
    fee revenue + fee, `c_tot` + capital credit and the account's capital + credit all fit
    in `u128`. -/
def check_inflow (e : RiskEngine) (amount to_insurance to_capital capital : Nat) : Result Unit :=
  let ok := (u128_checked_add e.vault amount).isSome &&
    (u128_checked_add e.insurance_fund.balance to_insurance).isSome &&
    (u128_checked_add e.insurance_fund.fee_revenue to_insurance).isSome &&
    (u128_checked_add e.c_tot to_capital).isSome &&
    (u128_checked_add capital to_capital).isSome
  if ok then .ok () else .error .Overflow

/-- The shared body of `add_user` (`colada.rs:1060`) and `add_lp` (`colada.rs:1116`): the two
    Rust functions are line-for-line identical except for the kind byte and the two matcher
    keys written into the new account. The fee goes to the insurance fund, any excess becomes
    the new account's capital, and the whole payment enters the vault.
    Mutates (vault, insurance) BEFORE `alloc_slot` can fail; that failure needs an empty free
    list while `num_used_accounts < max_accounts`, i.e. a state breaking the free-list
    invariant. -/
def add_account (e : RiskEngine) (kind : AccountKind) (prog ctx : Bytes32) (fee_payment : Nat) :
    Result (RiskEngine × Nat) :=
  let used_count := as_u64 e.num_used_accounts
  if used_count ≥ e.params.max_accounts then .error .Overflow
  else
    let required_fee := e.params.new_account_fee
    if fee_payment < required_fee then .error .InsufficientBalance
    else
      let excess := u128_sat_sub fee_payment required_fee
      match check_inflow e fee_payment required_fee excess 0 with
      | .error err => .error err
      | .ok () =>
        let e := { e with
          vault := u128_sat_add e.vault fee_payment
          insurance_fund :=
            { balance := u128_sat_add e.insurance_fund.balance required_fee
              fee_revenue := u128_sat_add e.insurance_fund.fee_revenue required_fee } }
        match alloc_slot e with
        | .error err => .error err
        | .ok (e, idx) =>
          let account_id := e.next_account_id
          let e := { e with next_account_id := u64_sat_add e.next_account_id 1 }
          let a : Account :=
            { kind := kind.as_u8
              account_id := account_id
              capital := excess
              pnl := 0
              reserved_pnl := 0
              warmup_started_at_slot := e.current_slot
              warmup_slope_per_step := 0
              position_size := 0
              entry_price := 0
              funding_index := e.funding_index_qpb_e6
              matcher_program := prog
              matcher_context := ctx
              owner := ZERO32
              fee_credits := 0
              last_fee_slot := e.current_slot }
          let e := setAcct e idx a
          let e := if excess > 0 then { e with c_tot := u128_sat_add e.c_tot excess } else e
          .ok (e, idx)

/-- `colada.rs:1060` `add_user`: open a user account for a creation fee; returns its slot. -/
def add_user (e : RiskEngine) (fee_payment : Nat) : Result (RiskEngine × Nat) :=
  add_account e .User ZERO32 ZERO32 fee_payment

/-- `colada.rs:1116` `add_lp`: open an LP account bound to a matcher; returns its slot. -/
def add_lp (e : RiskEngine) (matching_engine_program matching_engine_context : Bytes32)
    (fee_payment : Nat) : Result (RiskEngine × Nat) :=
  add_account e .LP matching_engine_program matching_engine_context fee_payment

end ColadaEngine.Percolator
