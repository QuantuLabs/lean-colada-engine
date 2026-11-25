/-
  `percolator/src/colada.rs` lines 3587–3692 (Utilities): `check_conservation`, `advance_slot`.

  This file also holds, in `namespace ColadaEngine.Percolator.Local`, faithful copies of the
  engine functions OUTSIDE lines 2676–3692 that the deposit / withdrawal / trading / utilities
  sections call. Each copy carries its Rust line. They are to be replaced by the definitions of
  the modules that own those lines (same Rust, so they must agree).

  Conventions: `M` is `MAX_ACCOUNTS`; an engine method `fn f(&mut self, …) -> Result<T>` is a
  function `RiskEngine → … → Result (RiskEngine × T)` (or `Result RiskEngine` for `T = ()`);
  when the Rust returns `Err` after mutating, the model returns the error only (Solana rolls the
  whole transaction back).
-/
import ColadaEngine.Percolator.Types

namespace ColadaEngine.Percolator.Local
open ColadaEngine.Percolator

/-! ## Indexing (`self.accounts[i]`)

The Rust indexes the slab only at indices that passed `is_used` (hence `< MAX_ACCOUNTS`), so an
out-of-bounds index never reaches these accessors on a reachable path. -/

/-- `self.accounts[i]`. -/
def acc (e : RiskEngine) (i : Nat) : Account := e.accounts[i]?.getD empty_account

/-- `self.accounts[i] = a`. -/
def setAcc (e : RiskEngine) (i : Nat) (a : Account) : RiskEngine :=
  { e with accounts := e.accounts.setIfInBounds i a }

/-- `self.accounts[i].<field> = …` for any set of fields. -/
def modAcc (e : RiskEngine) (i : Nat) (f : Account → Account) : RiskEngine :=
  setAcc e i (f (acc e i))

/-- `.ok_or(err)?`. -/
def okOr {α : Type} (o : Option α) (err : RiskError) : Result α :=
  match o with
  | some v => .ok v
  | none => .error err

/-- `if x > 0 { x as u128 } else { 0 }` on an `i128` (exact: a positive `i128` fits `u128`). -/
def posPart (x : Int) : Nat := if x > 0 then x.toNat else 0

/-- `AvailGross` of an account, the inline block repeated in `touch_account_full` and
    `execute_trade`: `if pnl > 0 { (pnl as u128).saturating_sub(reserved_pnl as u128) } else 0`. -/
def availGross (a : Account) : Nat :=
  if a.pnl > 0 then u128_sat_sub a.pnl.toNat a.reserved_pnl else 0

/-! ## Local copies (lines 701–1675) -/

/-- `colada.rs:701` `validate_exec_price_deviation`: the execution price may deviate from the
    oracle by at most `max_exec_deviation_bps`. `oracle_price = 0` would panic on the division in
    Rust; every caller rejects a zero oracle price first (`execute_trade`, line 2999). -/
def validate_exec_price_deviation (e : RiskEngine) (oracle_price exec_price : Nat) :
    Result Unit :=
  let diff := u64_abs_diff oracle_price exec_price
  let deviation_bps := mul_u128 diff 10000 / oracle_price
  if deviation_bps > e.params.max_exec_deviation_bps then .error .InvalidMatchingEngine
  else .ok ()

/-- `colada.rs:711` `set_current_slot_monotonic`: the engine clock never goes backwards. -/
def set_current_slot_monotonic (e : RiskEngine) (now_slot : Nat) : Result RiskEngine :=
  if now_slot < e.current_slot then .error .Unauthorized
  else .ok { e with current_slot := now_slot }

/-- `colada.rs:720` `warmup_cap_for`: how much positive PnL may have matured after `elapsed`. -/
def warmup_cap_for (e : RiskEngine) (avail_gross slope elapsed_slots : Nat) : Nat :=
  if avail_gross = 0 then 0
  else
    let period := e.params.warmup_period_slots
    if period = 0 ∨ elapsed_slots ≥ period then avail_gross
    else min avail_gross (mul_u128 slope elapsed_slots)

/-- `colada.rs:836` `is_used`: the occupancy bit of slot `idx` (false at or above `M`). -/
def is_used (M : Nat) (e : RiskEngine) (idx : Nat) : Bool :=
  if idx ≥ M then false
  else ((e.used.getD (idx / 64) 0) >>> (idx % 64)) % 2 == 1

/-- `colada.rs:872` `for_each_used`: the visiting order — words ascending, bits ascending, slots
    at or above `M` skipped — is the ascending list of used slots below `M`. -/
def usedIndices (M : Nat) (e : RiskEngine) : List Nat :=
  (List.range M).filter (is_used M e)

/-- `colada.rs:894` `set_pnl`: write an account's PnL and keep `pnl_pos_tot` (Σ positive PnL). -/
def set_pnl (e : RiskEngine) (idx : Nat) (new_pnl : Int) : RiskEngine :=
  let old := (acc e idx).pnl
  let old_pos := posPart old
  let new_pos := posPart new_pnl
  let e := { e with pnl_pos_tot := u128_sat_sub (u128_sat_add e.pnl_pos_tot new_pos) old_pos }
  modAcc e idx (fun a => { a with pnl := new_pnl })

/-- `colada.rs:909` `set_capital`: write an account's capital and keep `c_tot` (Σ capital). -/
def set_capital (e : RiskEngine) (idx : Nat) (new_capital : Nat) : RiskEngine :=
  let old := (acc e idx).capital
  let c_tot :=
    if new_capital ≥ old then u128_sat_add e.c_tot (new_capital - old)
    else u128_sat_sub e.c_tot (old - new_capital)
  let e := { e with c_tot := c_tot }
  modAcc e idx (fun a => { a with capital := new_capital })

/-- `colada.rs:959` `signed_residual`: `vault − (c_tot + insurance)` as (sign, magnitude). -/
def signed_residual (vault c_tot insurance : Nat) : Bool × Nat :=
  let obligations := u128_sat_add c_tot insurance
  if vault ≥ obligations then (true, vault - obligations) else (false, obligations - vault)

/-- `colada.rs:938` `haircut_ratio`: the share `min(Residual, PNL_pos_tot) / PNL_pos_tot` of
    positive PnL that the vault can actually back. -/
def haircut_ratio (e : RiskEngine) : Nat × Nat :=
  if e.pnl_pos_tot = 0 then (1, 1)
  else
    let r := signed_residual e.vault e.c_tot e.insurance_fund.balance
    let residual_u := if r.1 then r.2 else 0
    (min residual_u e.pnl_pos_tot, e.pnl_pos_tot)

/-- `colada.rs:971` `effective_pos_pnl`: positive PnL after the haircut, floored. -/
def effective_pos_pnl (e : RiskEngine) (pnl : Int) : Nat :=
  if pnl ≤ 0 then 0
  else
    let h := haircut_ratio e
    if h.2 = 0 then pnl.toNat else mul_u128 pnl.toNat h.1 / h.2

/-- `colada.rs:1030` `check_inflow`: refuse an inflow that would overflow the vault, the
    insurance balance or revenue, `c_tot`, or the account's capital. -/
def check_inflow (e : RiskEngine) (amount to_insurance to_capital capital : Nat) : Result Unit :=
  let ok := (u128_checked_add e.vault amount).isSome &&
    (u128_checked_add e.insurance_fund.balance to_insurance).isSome &&
    (u128_checked_add e.insurance_fund.fee_revenue to_insurance).isSome &&
    (u128_checked_add e.c_tot to_capital).isSome &&
    (u128_checked_add capital to_capital).isSome
  if ok then .ok () else .error .Overflow

/-- Insurance receives `pay` (`self.insurance_fund.balance + pay` and `fee_revenue + pay`,
    saturating `U128` additions), as written in `settle_maintenance_fee`,
    `pay_fee_debt_from_capital` and `deposit`. -/
def creditInsurance (e : RiskEngine) (pay : Nat) : RiskEngine :=
  { e with insurance_fund :=
      { balance := u128_sat_add e.insurance_fund.balance pay
        fee_revenue := u128_sat_add e.insurance_fund.fee_revenue pay } }

/-- `colada.rs:1319` `pay_fee_debt_from_capital`: sweep capital into insurance to pay the
    account's maintenance-fee debt (negative `fee_credits`). -/
def pay_fee_debt_from_capital (e : RiskEngine) (idx : Nat) : RiskEngine :=
  let a := acc e idx
  if a.fee_credits < 0 ∧ a.capital ≠ 0 then
    let owed := neg_i128_to_u128 a.fee_credits
    let current_cap := a.capital
    let pay := min owed current_cap
    if pay > 0 then
      let e := set_capital e idx (u128_sat_sub current_cap pay)
      let e := creditInsurance e pay
      modAcc e idx (fun a => { a with fee_credits := i128_sat_add a.fee_credits (u128_as_i128 pay) })
    else e
  else e

/-- `colada.rs:1654` `require_fresh_crank`: refuse when the last crank is too old. -/
def require_fresh_crank (e : RiskEngine) (now_slot : Nat) : Result Unit :=
  if u64_sat_sub now_slot e.last_crank_slot > e.max_crank_staleness_slots then .error .Unauthorized
  else .ok ()

/-- `colada.rs:1665` `require_recent_full_sweep`: refuse when the last full sweep started too
    long ago. -/
def require_recent_full_sweep (e : RiskEngine) (now_slot : Nat) : Result Unit :=
  if u64_sat_sub now_slot e.last_full_sweep_start_slot > e.max_crank_staleness_slots then
    .error .Unauthorized
  else .ok ()

/-! ## Local copies (lines 1910–2604) -/

/-- `colada.rs:1910` `mark_pnl_for_position`: the PnL of closing `pos` (bought at `entry`) at
    `oracle`, truncated toward zero. `saturating_abs_i128(pos) as u128 as i128` is exact (the
    saturated absolute value is at most `i128::MAX`). -/
def mark_pnl_for_position (pos : Int) (entry oracle : Nat) : Result Int :=
  if pos = 0 then .ok 0
  else
    let abs_pos := saturating_abs_i128 pos
    let diff : Int :=
      if pos > 0 then i128_sat_sub oracle entry else i128_sat_sub entry oracle
    match i128_checked_mul diff abs_pos with
    | none => .error .Overflow
    | some p => okOr (i128_checked_div p 1000000) .Overflow

/-- `colada.rs:2354` `update_warmup_slope`: restart the warmup clock with slope
    `AvailGross / warmup_period_slots`. The `debug_assert!` is `cfg(any(test, kani))` only. -/
def update_warmup_slope (M : Nat) (e : RiskEngine) (idx : Nat) : Result RiskEngine :=
  if !is_used M e idx then .error .AccountNotFound
  else
    let a := acc e idx
    let positive_pnl := clamp_pos_i128 a.pnl
    let avail_gross := sub_u128 positive_pnl a.reserved_pnl
    let slope :=
      if e.params.warmup_period_slots > 0 then avail_gross / e.params.warmup_period_slots
      else avail_gross
    let cs := e.current_slot
    .ok (modAcc e idx fun a => { a with warmup_slope_per_step := slope,
                                         warmup_started_at_slot := cs })

/-- `colada.rs:2486–2517`: the funding payment `position × ΔF / 10^6`, rounded up when the
    account pays and truncated when it receives, booked into PnL (only when `ΔF ≠ 0` and the
    account has a position). -/
def fundingPayStep (e : RiskEngine) (idx : Nat) (delta_f : Int) : Result RiskEngine :=
  if delta_f ≠ 0 ∧ (acc e idx).position_size ≠ 0 then do
    let raw ← okOr (i128_checked_mul (acc e idx).position_size delta_f) .Overflow
    let payment ←
      if raw > 0 then do
        let r ← okOr (i128_checked_add raw 999999) .Overflow
        okOr (i128_checked_div r 1000000) .Overflow
      else okOr (i128_checked_div raw 1000000) .Overflow
    let new_pnl ← okOr (i128_checked_sub (acc e idx).pnl payment) .Overflow
    pure (set_pnl e idx new_pnl)
  else pure e

/-- `if grew { self.update_warmup_slope(idx)?; }`: the conditional warmup restart written inline
    in `touch_account_full` (2624) and `execute_trade` (3112, 3115, 3433, 3436). -/
def restartWarmupIf (M : Nat) (e : RiskEngine) (idx : Nat) (grew : Bool) : Result RiskEngine :=
  if grew then update_warmup_slope M e idx else .ok e

/-- `colada.rs:2479` `settle_account_funding`: charge (round up) or credit (truncate) the
    funding accrued since the account's snapshot, then take the new snapshot. -/
def settle_account_funding (e : RiskEngine) (idx : Nat) : Result RiskEngine := do
  let global_fi := e.funding_index_qpb_e6
  let delta_f ← okOr (i128_checked_sub global_fi (acc e idx).funding_index) .Overflow
  let e ← fundingPayStep e idx delta_f
  pure (modAcc e idx fun a => { a with funding_index := global_fi })

/-- `colada.rs:2523` `touch_account`: settle funding for a used account. -/
def touch_account (M : Nat) (e : RiskEngine) (idx : Nat) : Result RiskEngine :=
  if !is_used M e idx then .error .AccountNotFound else settle_account_funding e idx

/-- `colada.rs:2539` `settle_mark_to_oracle`: realise the mark PnL into `pnl` and move the
    entry price to the oracle price. -/
def settle_mark_to_oracle (M : Nat) (e : RiskEngine) (idx oracle_price : Nat) :
    Result RiskEngine :=
  if idx ≥ M || !is_used M e idx then .error .AccountNotFound
  else if (acc e idx).position_size = 0 then
    .ok (modAcc e idx fun a => { a with entry_price := oracle_price })
  else do
    let mark ←
      mark_pnl_for_position (acc e idx).position_size (acc e idx).entry_price oracle_price
    let new_pnl ← okOr (i128_checked_add (acc e idx).pnl mark) .Overflow
    let e := set_pnl e idx new_pnl
    pure (modAcc e idx fun a => { a with entry_price := oracle_price })

end ColadaEngine.Percolator.Local

namespace ColadaEngine.Percolator
open Local

/-! ## `check_conservation` (`colada.rs:3601`) -/

/-- Accumulator of the closure passed to `for_each_used` in `check_conservation`
    (`total_capital`, `total_pnl_pos`, `net_pnl`, `net_mark`, `mark_ok`, `per_account_ok`). -/
structure ConservationAcc where
  total_capital : Nat := 0
  total_pnl_pos : Nat := 0
  net_pnl : Int := 0
  net_mark : Int := 0
  mark_ok : Bool := true
  per_account_ok : Bool := true
  deriving DecidableEq, Repr

/-- `colada.rs:3612–3653`: the body of the closure for one used account. `i128::saturating_div`
    by the constant `1_000_000` cannot hit a zero divisor. -/
def conservationStep (global_index : Int) (oracle_price : Nat) (s : ConservationAcc)
    (a : Account) : ConservationAcc :=
  let per_ok := s.per_account_ok && a.has_valid_kind
  let total_capital := add_u128 s.total_capital a.capital
  let pnl_pos := clamp_pos_i128 a.pnl
  let total_pnl_pos := add_u128 s.total_pnl_pos pnl_pos
  let per_ok := per_ok && !(a.reserved_pnl > pnl_pos)
  let (settled_pnl, net_mark, mark_ok) :=
    if a.position_size ≠ 0 then
      let delta_f := i128_sat_sub global_index a.funding_index
      let settled :=
        if delta_f ≠ 0 then
          let raw := i128_sat_mul a.position_size delta_f
          let payment :=
            if raw > 0 then satI 128 ((i128_sat_add raw 999999).tdiv 1000000)
            else satI 128 (raw.tdiv 1000000)
          i128_sat_sub a.pnl payment
        else a.pnl
      match mark_pnl_for_position a.position_size a.entry_price oracle_price with
      | .ok mark => (settled, i128_sat_add s.net_mark mark, s.mark_ok)
      | .error _ => (settled, s.net_mark, false)
    else (a.pnl, s.net_mark, s.mark_ok)
  { total_capital, total_pnl_pos, net_pnl := i128_sat_add s.net_pnl settled_pnl, net_mark,
    mark_ok, per_account_ok := per_ok }

/-- `colada.rs:3601` `check_conservation`: the aggregates `c_tot` and `pnl_pos_tot` equal their
    sums, the vault covers capital plus insurance, and it covers capital plus insurance plus every
    account's settled-and-marked PnL with a surplus of at most `MAX_ROUNDING_SLACK`. -/
def check_conservation (M : Nat) (e : RiskEngine) (oracle_price : Nat) : Bool :=
  let s := (usedIndices M e).foldl
    (fun s i => conservationStep e.funding_index_qpb_e6 oracle_price s (acc e i)) {}
  if !s.mark_ok then false
  else if !s.per_account_ok || e.c_tot ≠ s.total_capital || e.pnl_pos_tot ≠ s.total_pnl_pos then
    false
  else if !(e.vault ≥ u128_sat_add s.total_capital e.insurance_fund.balance) then false
  else
    let total_pnl := i128_sat_add s.net_pnl s.net_mark
    let base := add_u128 s.total_capital e.insurance_fund.balance
    let expected :=
      if total_pnl ≥ 0 then add_u128 base total_pnl.toNat
      else u128_sat_sub base (neg_i128_to_u128 total_pnl)
    let actual := e.vault
    if actual < expected then false
    else actual - expected ≤ MAX_ROUNDING_SLACK M

/-! ## `advance_slot` (`colada.rs:3689`) -/

/-- `colada.rs:3689` `advance_slot`: move the engine clock forward (saturating `u64`). -/
def advance_slot (e : RiskEngine) (slots : Nat) : RiskEngine :=
  { e with current_slot := u64_sat_add e.current_slot slots }

end ColadaEngine.Percolator
