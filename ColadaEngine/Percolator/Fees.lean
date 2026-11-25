/-
  Maintenance fees, the crank's touch helpers, owner / reserved-PnL setters, fee credits,
  the risk-reduction threshold, account closing and dust collection (`colada.rs:1172–1645`).

  Functions defined in `colada.rs` after line 1648 (`touch_account`, `settle_mark_to_oracle`,
  `settle_mark_to_oracle_best_effort`, `update_warmup_slope`, `settle_warmup_to_capital`,
  `touch_account_full`, `is_above_maintenance_margin_mtm`) are taken as parameters, with the
  Rust signature; the modules that define them instantiate these parameters.
-/
import ColadaEngine.Percolator.Accounts

namespace ColadaEngine.Percolator

/-- The fee charge shared by `settle_maintenance_fee` and its crank variant, once `dt > 0`
    (`colada.rs:1205–1240` = `:1269–1303`): `due = fee_per_slot · dt` (saturating) is taken
    from the fee credits (`due as i128`, a WRAPPING cast), then any debt is paid from capital
    into the insurance fund. Returns the new state and the amount paid from capital. -/
def charge_maintenance_fee (e : RiskEngine) (idx now_slot dt : Nat) : RiskEngine × Nat :=
  let due := u128_sat_mul e.params.maintenance_fee_per_slot dt
  let e := setAcct e idx { acct e idx with last_fee_slot := now_slot }
  let e := setAcct e idx
    { acct e idx with fee_credits := i128_sat_sub (acct e idx).fee_credits (u128_as_i128 due) }
  if (acct e idx).fee_credits < 0 then
    let owed := neg_i128_to_u128 (acct e idx).fee_credits
    let current_cap := (acct e idx).capital
    let pay := min owed current_cap
    let e := set_capital e idx (u128_sat_sub current_cap pay)
    let e := { e with insurance_fund :=
      { balance := u128_sat_add e.insurance_fund.balance pay
        fee_revenue := u128_sat_add e.insurance_fund.fee_revenue pay } }
    let e := setAcct e idx
      { acct e idx with fee_credits := i128_sat_add (acct e idx).fee_credits (u128_as_i128 pay) }
    (e, pay)
  else (e, 0)

/-- `colada.rs:1190` `settle_maintenance_fee`: charge the maintenance fee accrued since the
    account's last settlement; `Undercollateralized` if the account then holds a position below
    maintenance margin. Mutates BEFORE that check (rolled back by the runtime; every Rust caller
    propagates with `?`). `is_above_mm` is `is_above_maintenance_margin_mtm(account, price)`. -/
def settle_maintenance_fee (M : Nat) (is_above_mm : RiskEngine → Account → Nat → Bool)
    (e : RiskEngine) (idx now_slot oracle_price : Nat) : Result (RiskEngine × Nat) :=
  if idx ≥ M ∨ !is_used M e idx then .error .Unauthorized
  else
    let dt := u64_sat_sub now_slot (acct e idx).last_fee_slot
    if dt = 0 then .ok (e, 0)
    else
      let (e, paid) := charge_maintenance_fee e idx now_slot dt
      if (acct e idx).position_size ≠ 0 ∧ !is_above_mm e (acct e idx) oracle_price then
        .error .Undercollateralized
      else .ok (e, paid)

/-- `colada.rs:1257` `settle_maintenance_fee_best_effort_for_crank`: the same charge with no
    margin check; fails only (with `Unauthorized`, before any mutation) on an unused slot. -/
def settle_maintenance_fee_best_effort_for_crank (M : Nat) (e : RiskEngine) (idx now_slot : Nat) :
    Result (RiskEngine × Nat) :=
  if idx ≥ M ∨ !is_used M e idx then .error .Unauthorized
  else
    let dt := u64_sat_sub now_slot (acct e idx).last_fee_slot
    if dt = 0 then .ok (e, 0)
    else .ok (charge_maintenance_fee e idx now_slot dt)

/-- `colada.rs:1310` `settle_warmup_to_capital_for_crank`: run `settle_warmup_to_capital` and
    ignore its error (`let _ =`), KEEPING whatever it mutated before failing. -/
def settle_warmup_to_capital_for_crank (settle_warmup_to_capital : RiskEngine → Nat → StResult Unit)
    (e : RiskEngine) (idx : Nat) : RiskEngine :=
  (settle_warmup_to_capital e idx).1

/-- `colada.rs:1319` `pay_fee_debt_from_capital`: sweep capital into insurance to pay down a
    negative fee-credit balance (no new fee, no slot change). -/
def pay_fee_debt_from_capital (e : RiskEngine) (idx : Nat) : RiskEngine :=
  if (acct e idx).fee_credits < 0 ∧ (acct e idx).capital ≠ 0 then
    let owed := neg_i128_to_u128 (acct e idx).fee_credits
    let current_cap := (acct e idx).capital
    let pay := min owed current_cap
    if pay > 0 then
      let e := set_capital e idx (u128_sat_sub current_cap pay)
      let e := { e with insurance_fund :=
        { balance := u128_sat_add e.insurance_fund.balance pay
          fee_revenue := u128_sat_add e.insurance_fund.fee_revenue pay } }
      setAcct e idx
        { acct e idx with fee_credits := i128_sat_add (acct e idx).fee_credits (u128_as_i128 pay) }
    else e
  else e

/-- Sequence two state-carrying steps (`a?; b`), keeping the state on error. -/
def StResult.bind {α β : Type} (r : StResult α) (f : RiskEngine → α → StResult β) : StResult β :=
  match r.2 with
  | .ok a => f r.1 a
  | .error err => (r.1, .error err)

/-- Lift an error-only result whose failures happen before any mutation. -/
def StResult.ofResult {α : Type} (e : RiskEngine) (r : Result (RiskEngine × α)) : StResult α :=
  match r with
  | .ok (e', a) => (e', .ok a)
  | .error err => (e, .error err)

/-- `colada.rs:1340` `touch_account_for_force_realize`: settle funding, mark to oracle and fees
    (no margin check). Each step's error propagates (`?`, including on the fee step despite its
    `let _ =`), and the state reached so far is kept: the crank calls it with `.is_ok()`. -/
def touch_account_for_force_realize (M : Nat)
    (touch_account : RiskEngine → Nat → StResult Unit)
    (settle_mark_to_oracle : RiskEngine → Nat → Nat → StResult Unit)
    (e : RiskEngine) (idx now_slot oracle_price : Nat) : StResult Unit :=
  (touch_account e idx).bind fun e _ =>
  (settle_mark_to_oracle e idx oracle_price).bind fun e _ =>
  (StResult.ofResult e (settle_maintenance_fee_best_effort_for_crank M e idx now_slot)).bind
    fun e _ => (e, .ok ())

/-- `colada.rs:1355` `avail_gross_of`: positive PnL not reserved for pending withdrawals. -/
def avail_gross_of (e : RiskEngine) (idx : Nat) : Nat :=
  u128_sat_sub (clamp_pos_i128 (acct e idx).pnl) (acct e idx).reserved_pnl

/-- `colada.rs:1362` `touch_account_for_liquidation`: settle funding, best-effort mark (and
    restart the warmup slope if available profit grew), then fees with no margin check. The
    crank calls it with `let _ =`, so the state reached before an error is kept. -/
def touch_account_for_liquidation (M : Nat)
    (touch_account : RiskEngine → Nat → StResult Unit)
    (settle_mark_to_oracle_best_effort : RiskEngine → Nat → Nat → StResult Unit)
    (update_warmup_slope : RiskEngine → Nat → StResult Unit)
    (e : RiskEngine) (idx now_slot oracle_price : Nat) : StResult Unit :=
  (touch_account e idx).bind fun e _ =>
  let old_avail_gross := avail_gross_of e idx
  (settle_mark_to_oracle_best_effort e idx oracle_price).bind fun e _ =>
  (if avail_gross_of e idx > old_avail_gross then update_warmup_slope e idx else (e, .ok ())).bind
    fun e _ =>
  (StResult.ofResult e (settle_maintenance_fee_best_effort_for_crank M e idx now_slot)).bind
    fun e _ => (e, .ok ())

/-- `colada.rs:1385` `set_owner`: install `owner` (non-zero). An unowned account accepts only
    `caller = owner`; an owned one only its current owner as caller. -/
def set_owner (M : Nat) (e : RiskEngine) (idx : Nat) (caller owner : Bytes32) : Result RiskEngine :=
  if idx ≥ M ∨ !is_used M e idx then .error .Unauthorized
  else if owner = ZERO32 then .error .Unauthorized
  else
    let current_owner := (acct e idx).owner
    let unowned := current_owner = ZERO32
    let authorized := if unowned then caller = owner else caller = current_owner
    if ¬ authorized then .error .Unauthorized
    else .ok (setAcct e idx { acct e idx with owner := owner })

/-- `colada.rs:1407` `set_reserved_pnl`: reserve part of the positive PnL
    (`InsufficientBalance` if more than the positive PnL). -/
def set_reserved_pnl (M : Nat) (e : RiskEngine) (idx reserved_pnl : Nat) : Result RiskEngine :=
  if idx ≥ M ∨ !is_used M e idx then .error .Unauthorized
  else if reserved_pnl > clamp_pos_i128 (acct e idx).pnl then .error .InsufficientBalance
  else .ok (setAcct e idx { acct e idx with reserved_pnl := reserved_pnl })

/-- `colada.rs:1426` `deposit_fee_credits`: the wrapper has moved `amount` tokens into the vault;
    they are booked to the insurance fund at once and credited to the account as prepaid fees.
    Checks, in order: used slot (`Unauthorized`), credit fits `i128` (`Overflow`), inflow fits
    (`Overflow`), clock monotonic (`Unauthorized`). -/
def deposit_fee_credits (M : Nat) (e : RiskEngine) (idx amount now_slot : Nat) : Result RiskEngine :=
  if idx ≥ M ∨ !is_used M e idx then .error .Unauthorized
  else
    match (i128_try_from_u128 amount).bind (i128_checked_add (acct e idx).fee_credits) with
    | none => .error .Overflow
    | some new_credits =>
      match check_inflow e amount amount 0 0 with
      | .error err => .error err
      | .ok () =>
        match set_current_slot_monotonic e now_slot with
        | .error err => .error err
        | .ok e =>
          let e := { e with
            vault := u128_sat_add e.vault amount
            insurance_fund :=
              { balance := u128_sat_add e.insurance_fund.balance amount
                fee_revenue := u128_sat_add e.insurance_fund.fee_revenue amount } }
          .ok (setAcct e idx { acct e idx with fee_credits := new_credits })

/-- `colada.rs:1455` `add_fee_credits` (compiled only with `test`, `feature = "test"` or
    `kani`): add credits with no vault or insurance booking (`amount as i128` wraps). -/
def add_fee_credits (M : Nat) (e : RiskEngine) (idx amount : Nat) : Result RiskEngine :=
  if idx ≥ M ∨ !is_used M e idx then .error .Unauthorized
  else .ok (setAcct e idx
    { acct e idx with fee_credits := i128_sat_add (acct e idx).fee_credits (u128_as_i128 amount) })

/-- `colada.rs:1468` `set_risk_reduction_threshold` (admin, unchecked). -/
def set_risk_reduction_threshold (e : RiskEngine) (new_threshold : Nat) : RiskEngine :=
  { e with params := { e.params with risk_reduction_threshold := new_threshold } }

/-- `colada.rs:1474` `risk_reduction_threshold`. -/
def risk_reduction_threshold (e : RiskEngine) : Nat := e.params.risk_reduction_threshold

/-- `colada.rs:1546` `free_slot`: wipe the slot, clear its bit and push it on the free list. -/
def free_slot (e : RiskEngine) (idx : Nat) : RiskEngine :=
  let e := setAcct e idx empty_account
  let e := clear_used e idx
  let e := { e with next_free := e.next_free.setIfInBounds idx e.free_head }
  let e := { e with free_head := idx }
  { e with num_used_accounts := u16_sat_sub e.num_used_accounts 1 }

/-- `colada.rs:1489` `close_account`: fully settle the account, forgive leftover fee debt, and
    pay out its capital from the vault, freeing the slot. Checks in order: clock monotonic
    (`Unauthorized`), used slot (`AccountNotFound`), `touch_account_full`'s errors, open
    position (`Undercollateralized`), positive PnL (`PnlNotWarmedUp`), negative PnL
    (`Undercollateralized`), capital > vault (`InsufficientBalance`). Returns the capital. -/
def close_account (M : Nat)
    (touch_account_full : RiskEngine → Nat → Nat → Nat → Result RiskEngine)
    (e : RiskEngine) (idx now_slot oracle_price : Nat) : Result (RiskEngine × Nat) :=
  match set_current_slot_monotonic e now_slot with
  | .error err => .error err
  | .ok e =>
    if idx ≥ M ∨ !is_used M e idx then .error .AccountNotFound
    else
      match touch_account_full e idx now_slot oracle_price with
      | .error err => .error err
      | .ok e =>
        if (acct e idx).position_size ≠ 0 then .error .Undercollateralized
        else
          let e := if (acct e idx).fee_credits < 0 then
            setAcct e idx { acct e idx with fee_credits := 0 } else e
          let account := acct e idx
          if account.pnl > 0 then .error .PnlNotWarmedUp
          else if account.pnl < 0 then .error .Undercollateralized
          else
            let capital := account.capital
            if capital > e.vault then .error .InsufficientBalance
            else
              let e := { e with vault := u128_sat_sub e.vault capital }
              let e := set_capital e idx 0
              let e := free_slot e idx
              .ok (e, capital)

/-- The state after a call whose error is swallowed (`let _ = …`): the new state on success,
    the old one on error. -/
def swallowState {α : Type} (r : Result (RiskEngine × α)) (e : RiskEngine) : RiskEngine :=
  match r with
  | .ok (e', _) => e'
  | .error _ => e

/-- `colada.rs:1620–1628` (inside `garbage_collect_dust`): a dust slot about to be freed gets
    its funding index snapped to the global one and its negative PnL written off. -/
def gc_snap_and_writeoff (e : RiskEngine) (idx : Nat) : RiskEngine :=
  let e := if (acct e idx).funding_index ≠ e.funding_index_qpb_e6 then
    setAcct e idx { acct e idx with funding_index := e.funding_index_qpb_e6 } else e
  if (acct e idx).pnl < 0 then set_pnl e idx 0 else e

/-- One iteration of the `garbage_collect_dust` scan (`colada.rs:1578–1634`) on slot `idx`:
    returns the new state and whether the slot is queued for freeing. -/
def gc_visit (M : Nat) (e : RiskEngine) (idx : Nat) : RiskEngine × Bool :=
  let block := idx >>> 6
  let bit := idx &&& 63
  if e.used.getD block 0 &&& u64_bit bit = 0 then (e, false)
  else if (acct e idx).is_lp then (e, false)
  else
    let e := swallowState (settle_maintenance_fee_best_effort_for_crank M e idx e.current_slot) e
    let a := acct e idx
    if a.position_size ≠ 0 ∨ a.capital ≠ 0 ∨ a.reserved_pnl ≠ 0 ∨ a.pnl > 0 ∨ a.fee_credits > 0 then
      (e, false)
    else (gc_snap_and_writeoff e idx, true)

/-- The scan loop of `garbage_collect_dust` over `offsets`, stopping once
    `GC_CLOSE_BUDGET` slots are queued (the check at the top of each iteration). -/
def gc_scan (M start : Nat) : List Nat → RiskEngine → List Nat → RiskEngine × List Nat
  | [], e, q => (e, q)
  | offset :: rest, e, q =>
    if q.length ≥ GC_CLOSE_BUDGET then (e, q)
    else
      let idx := (start + offset) &&& ACCOUNT_IDX_MASK M
      let (e, queued) := gc_visit M e idx
      gc_scan M start rest e (if queued then q ++ [idx] else q)

/-- `colada.rs:1568` `garbage_collect_dust`: scan up to `min(256, MAX_ACCOUNTS)` slots from the
    GC cursor, charge fees best-effort, write off negative PnL of empty non-LP accounts and free
    at most 32 of them. The cursor advances by the full scan length even when the budget stops
    the scan early. Returns the state and the number freed. -/
def garbage_collect_dust (M : Nat) (e : RiskEngine) : RiskEngine × Nat :=
  let max_scan := min ACCOUNTS_PER_CRANK M
  let start := e.gc_cursor
  let (e, to_free) := gc_scan M start (List.range max_scan) e []
  let e := { e with gc_cursor := usize_as_u16 ((start + max_scan) &&& ACCOUNT_IDX_MASK M) }
  let e := to_free.foldl free_slot e
  (e, to_free.length)

end ColadaEngine.Percolator
