/-
  The keeper crank (`percolator/src/colada.rs:1649–1903`): staleness gates, the force-realize
  switch, and `keeper_crank`, which accrues funding, stores the next rate, then visits up to
  `ACCOUNTS_PER_CRANK` used slots from `crank_cursor` (fees, funding, warmup, liquidation or
  force-realize, LP max tracking), detects the end of a full sweep and garbage-collects dust.
-/
import ColadaEngine.Percolator.Liquidation

namespace ColadaEngine.Percolator

open KeeperLocal

/-! ## KeeperLocal copies (owned by other modules; replaced at the merge) -/

namespace KeeperLocal

/-- `colada.rs:1310` `settle_warmup_to_capital_for_crank`: `settle_warmup_to_capital` with its
    error ignored (it fails before any write, so the state is unchanged on error). -/
def settle_warmup_to_capital_for_crank (M : Nat) (e : RiskEngine) (idx : Nat) : RiskEngine :=
  match settle_warmup_to_capital M e idx with
  | .ok e' => e'
  | .error _ => e

/-- `colada.rs:1546` `free_slot`: blank the slot, clear its bit, push it on the free list. -/
def free_slot (e : RiskEngine) (idx : Nat) : RiskEngine :=
  let e := setAcct e idx empty_account
  let e := clear_used e idx
  let e := { e with next_free := e.next_free.setIfInBounds idx e.free_head }
  { e with free_head := idx, num_used_accounts := u16_sat_sub e.num_used_accounts 1 }

/-- `self.used[block]`: panics past the end of the bitmap. -/
def usedWord (block : Nat) : EngM Nat := do
  match (← get).used[block]? with
  | some w => pure w
  | none => panicM

/-- `self.accounts[idx]`: panics past the end of the slab. -/
def accountAt (idx : Nat) : EngM Account := do
  match (← get).accounts[idx]? with
  | some a => pure a
  | none => panicM

/-- Is the dust predicate of `colada.rs:1605–1621` met (flat, no capital, no reserve, no
    profit, no prepaid fee credits)? -/
def isDust (a : Account) : Bool :=
  a.position_size == 0 && a.capital == 0 && a.reserved_pnl == 0 && !(a.pnl > 0) &&
    !(a.fee_credits > 0)

/-- The scan of `garbage_collect_dust` over `offsets`, collecting at most `GC_CLOSE_BUDGET`
    slots (`colada.rs:1578–1634`). -/
def gc_scan (M start : Nat) : List Nat → List Nat → EngM (List Nat)
  | [], acc => pure acc
  | offset :: rest, acc => do
    if acc.length ≥ GC_CLOSE_BUDGET then return acc
    let idx := (start + offset) &&& ACCOUNT_IDX_MASK M
    let w ← usedWord (idx >>> 6)
    if w &&& u64_bit (idx &&& 63) = 0 then return ← gc_scan M start rest acc
    if (← accountAt idx).is_lp then return ← gc_scan M start rest acc
    let e ← get
    match settle_maintenance_fee_best_effort_for_crank M e idx e.current_slot with
    | .ok (e', _) => set e'
    | .error _ => pure ()
    let a ← accountAt idx
    if !isDust a then return ← gc_scan M start rest acc
    let e ← get
    if (acct e idx).funding_index ≠ e.funding_index_qpb_e6 then
      set (setAcct e idx { acct e idx with funding_index := e.funding_index_qpb_e6 })
    let e ← get
    if (acct e idx).pnl < 0 then set (set_pnl e idx 0)
    gc_scan M start rest (acc ++ [idx])

/-- `colada.rs:1568` `garbage_collect_dust`: scan `min(ACCOUNTS_PER_CRANK, MAX_ACCOUNTS)` slots
    from `gc_cursor` (LP accounts skipped), settle fees best-effort, write off the negative PnL
    of dust accounts and free up to `GC_CLOSE_BUDGET` of them; returns how many. -/
def garbage_collect_dust (M : Nat) : EngM Nat := do
  let max_scan := min ACCOUNTS_PER_CRANK M
  let start := (← get).gc_cursor
  let to_free ← gc_scan M start (List.range max_scan) []
  modify (fun e => { e with gc_cursor := usize_as_u16 ((start + max_scan) &&& ACCOUNT_IDX_MASK M) })
  modify (fun e => to_free.foldl free_slot e)
  return to_free.length

end KeeperLocal

/-! ## Staleness gates (`colada.rs:1652–1679`) -/

/-- `colada.rs:1654` `require_fresh_crank`: `Unauthorized` when the last crank is more than
    `max_crank_staleness_slots` old. -/
def require_fresh_crank (e : RiskEngine) (now_slot : Nat) : Result Unit :=
  if u64_sat_sub now_slot e.last_crank_slot > e.max_crank_staleness_slots then .error .Unauthorized
  else .ok ()

/-- `colada.rs:1665` `require_recent_full_sweep`: `Unauthorized` when the current sweep started
    more than `max_crank_staleness_slots` ago. -/
def require_recent_full_sweep (e : RiskEngine) (now_slot : Nat) : Result Unit :=
  if u64_sat_sub now_slot e.last_full_sweep_start_slot > e.max_crank_staleness_slots then
    .error .Unauthorized
  else .ok ()

/-- `colada.rs:1676` `force_realize_active`: insurance at or below the risk-reduction threshold. -/
def force_realize_active (e : RiskEngine) : Bool :=
  decide (e.insurance_fund.balance ≤ e.params.risk_reduction_threshold)

/-! ## `keeper_crank` (`colada.rs:1703`) -/

/-- The loop variables of `keeper_crank` (`colada.rs:1752–1763`). -/
structure CrankLoop where
  /-- `usize` -/
  idx : Nat
  /-- `usize` -/
  slots_scanned : Nat
  /-- `u16` -/
  accounts_processed : Nat
  /-- `u16` -/
  liq_budget : Nat
  /-- `u16` -/
  force_realize_budget : Nat
  /-- `u32` -/
  num_liquidations : Nat
  /-- `u16` -/
  num_liq_errors : Nat
  /-- `u16` -/
  force_realize_closed : Nat
  /-- `u16` -/
  force_realize_errors : Nat
  /-- `bool` -/
  sweep_complete : Bool
  deriving DecidableEq, Repr

/-- One visit of an occupied slot (`colada.rs:1773–1858`). -/
def crank_visit (M idx now_slot oracle_price : Nat) (fra : Bool) (s : CrankLoop) :
    EngM CrankLoop := do
  let mut s := { s with accounts_processed := s.accounts_processed + 1 }
  let _ ← tryR (fee_best_effortM M idx now_slot)
  let _ ← tryR (liftStep (fun e => touch_account M e idx))
  modify (fun e => settle_warmup_to_capital_for_crank M e idx)
  if !fra && s.liq_budget > 0 then
    if (← accountAt idx).position_size ≠ 0 then
      match ← tryR (liquidate_at_oracle M idx now_slot oracle_price) with
      | .ok true =>
        let n ← strict (chkU 32 (s.num_liquidations + 1))
        s := { s with num_liquidations := n, liq_budget := u16_sat_sub s.liq_budget 1 }
      | .ok false => pure ()
      | .error _ =>
        let n ← strict (chkU 16 (s.num_liq_errors + 1))
        s := { s with num_liq_errors := n }
    let a ← accountAt idx
    if a.position_size ≠ 0 then
      let e ← get
      let equity := account_equity_mtm_at_oracle e a oracle_price
      let abs_pos := i128_unsigned_abs a.position_size
      let is_dust := decide (abs_pos < e.params.min_liquidation_abs)
      let below_maintenance := !is_above_maintenance_margin_mtm e a oracle_price
      if equity = 0 ∨ (is_dust && below_maintenance) then
        let _ ← tryR (touch_account_for_liquidation M idx now_slot oracle_price)
        let _ ← tryR (oracle_close_position_core M idx oracle_price)
        modify (fun e => { e with
          lifetime_force_realize_closes := u64_sat_add e.lifetime_force_realize_closes 1 })
  if fra && s.force_realize_budget > 0 then
    if (← accountAt idx).position_size ≠ 0 then
      match ← tryR (touch_account_for_force_realize M idx now_slot oracle_price) with
      | .ok () =>
        match ← tryR (oracle_close_position_core M idx oracle_price) with
        | .ok _ =>
          let n ← strict (chkU 16 (s.force_realize_closed + 1))
          s := { s with force_realize_closed := n,
                        force_realize_budget := u16_sat_sub s.force_realize_budget 1 }
          modify (fun e => { e with
            lifetime_force_realize_closes := u64_sat_add e.lifetime_force_realize_closes 1 })
        | .error _ =>
          let n ← strict (chkU 16 (s.force_realize_errors + 1))
          s := { s with force_realize_errors := n }
      | .error _ =>
        let n ← strict (chkU 16 (s.force_realize_errors + 1))
        s := { s with force_realize_errors := n }
  let a ← accountAt idx
  if a.is_lp then
    modify (fun e => { e with lp_max_abs_sweep := max e.lp_max_abs_sweep (i128_unsigned_abs a.position_size) })
  return s

/-- The `while` loop of `keeper_crank` (`colada.rs:1765–1876`), with `fuel ≥ MAX_ACCOUNTS`
    iterations available (the loop runs at most `MAX_ACCOUNTS` times). -/
def crank_loop (M now_slot oracle_price : Nat) (fra : Bool) : Nat → CrankLoop → EngM CrankLoop
  | 0, s => pure s
  | fuel + 1, s => do
    if !(s.accounts_processed < ACCOUNTS_PER_CRANK ∧ s.slots_scanned < M) then return s
    let mut s := { s with slots_scanned := s.slots_scanned + 1 }
    let idx := s.idx
    let w ← usedWord (idx >>> 6)
    if w &&& u64_bit (idx &&& 63) ≠ 0 then
      s ← crank_visit M idx now_slot oracle_price fra s
    let idx' := (idx + 1) &&& ACCOUNT_IDX_MASK M
    s := { s with idx := idx' }
    if idx' = (← get).sweep_start_idx ∧ s.slots_scanned > 0 then
      return { s with sweep_complete := true }
    crank_loop M now_slot oracle_price fra fuel s

/-- `colada.rs:1703` `keeper_crank`: the permissionless maintenance entry point (see the module
    header). `Overflow` for an oracle outside `(0, MAX_ORACLE_PRICE]`, `Unauthorized` for a
    clock going back; funding errors propagate; per-account errors are counted, not returned. -/
def keeper_crank (M caller_idx now_slot oracle_price : Nat) (funding_rate : Int)
    (_allow_panic : Bool) : EngM CrankOutcome := do
  if oracle_price = 0 ∨ oracle_price > MAX_ORACLE_PRICE then throwR .Overflow
  liftStep (fun e => set_current_slot_monotonic e now_slot)
  let e ← get
  if e.crank_cursor = e.sweep_start_idx then
    set { e with last_full_sweep_start_slot := now_slot, lp_max_abs_sweep := 0 }
  liftStep (fun e => accrue_funding e now_slot oracle_price)
  liftStep (fun e => set_funding_rate_for_next_interval e funding_rate)
  let e ← get
  let advanced := decide (now_slot > e.last_crank_slot)
  if advanced then set { e with last_crank_slot := now_slot }
  let caller_settle_ok ←
    if caller_idx < M ∧ is_used M (← get) caller_idx then do
      let r ← tryR (fee_best_effortM M caller_idx now_slot)
      pure (match r with | .ok _ => true | .error _ => false)
    else pure true
  let fra := force_realize_active (← get)
  let s0 : CrankLoop :=
    { idx := (← get).crank_cursor, slots_scanned := 0, accounts_processed := 0,
      liq_budget := LIQ_BUDGET_PER_CRANK, force_realize_budget := FORCE_REALIZE_BUDGET_PER_CRANK,
      num_liquidations := 0, num_liq_errors := 0, force_realize_closed := 0,
      force_realize_errors := 0, sweep_complete := false }
  let s ← crank_loop M now_slot oracle_price fra M s0
  modify (fun e => { e with crank_cursor := usize_as_u16 s.idx })
  if s.sweep_complete then
    modify (fun e => { e with last_full_sweep_completed_slot := now_slot,
                              lp_max_abs := e.lp_max_abs_sweep,
                              sweep_start_idx := e.crank_cursor })
  let num_gc_closed ← garbage_collect_dust M
  let e ← get
  return { advanced := advanced, slots_forgiven := 0, caller_settle_ok := caller_settle_ok,
           force_realize_needed := force_realize_active e, panic_needed := false,
           num_liquidations := s.num_liquidations, num_liq_errors := s.num_liq_errors,
           num_gc_closed := num_gc_closed, force_realize_closed := s.force_realize_closed,
           force_realize_errors := s.force_realize_errors, last_cursor := e.crank_cursor,
           sweep_complete := s.sweep_complete }

-- The names these helpers had before the merge (`Local.*`), kept as aliases.
namespace Local
export KeeperLocal (settle_warmup_to_capital_for_crank free_slot usedWord accountAt isDust gc_scan garbage_collect_dust)
end Local

end ColadaEngine.Percolator
