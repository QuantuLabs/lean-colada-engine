/-
  Funding (`percolator/src/colada.rs:2394–2532`): the global O(1) funding index, the rate for
  the next interval, and the lazy per-account settlement run by `touch_account`.
-/
import ColadaEngine.Percolator.Warmup

namespace ColadaEngine.Percolator

open KeeperLocal

/-- `colada.rs:2419` the longest interval (slots) `accrue_funding` accepts with a nonzero rate. -/
def FUNDING_MAX_DT : Nat := 31536000

/-- The index increment `price × rate × dt / 10_000` with the Rust checks: `i128` products,
    truncating division. `none` = the `Overflow` of `colada.rs:2432–2438`. -/
def funding_delta (price rate dt : Int) : Option Int := do
  let a ← i128_checked_mul price rate
  let b ← i128_checked_mul a dt
  i128_checked_div b 10000

/-- `colada.rs:2400` `accrue_funding`: advance the global funding index by
    `oracle × stored rate × elapsed slots / 10_000` and move `last_funding_slot` to `now_slot`.
    Checks, in the Rust order: clock going back (`Unauthorized`); nothing elapsed (no-op);
    oracle out of `(0, MAX_ORACLE_PRICE]` (`Overflow`); stored rate above the cap (`Overflow`);
    more than `31_536_000` slots elapsed (no-op catch-up with a zero rate, else `Overflow`);
    `i128` overflow (`Overflow`). Every failure happens before any write. -/
def accrue_funding (e : RiskEngine) (now_slot oracle_price : Nat) : Result RiskEngine :=
  if now_slot < e.last_funding_slot then .error .Unauthorized
  else
    let dt := u64_sat_sub now_slot e.last_funding_slot
    if dt = 0 then .ok e
    else if oracle_price = 0 ∨ oracle_price > MAX_ORACLE_PRICE then .error .Overflow
    else
      let funding_rate := e.funding_rate_bps_per_slot_last
      match validate_funding_rate e funding_rate with
      | .error err => .error err
      | .ok () =>
        if dt > FUNDING_MAX_DT then
          if funding_rate = 0 then .ok { e with last_funding_slot := now_slot }
          else .error .Overflow
        else
          match funding_delta oracle_price funding_rate dt with
          | none => .error .Overflow
          | some delta =>
            match i128_checked_add e.funding_index_qpb_e6 delta with
            | none => .error .Overflow
            | some fi => .ok { e with funding_index_qpb_e6 := fi, last_funding_slot := now_slot }

/-- `colada.rs:2457` `set_funding_rate_for_next_interval`: store the rate that the next
    `accrue_funding` will charge (`Overflow` above the cap, before the write). -/
def set_funding_rate_for_next_interval (e : RiskEngine) (new_rate : Int) : Result RiskEngine :=
  match validate_funding_rate e new_rate with
  | .error err => .error err
  | .ok () => .ok { e with funding_rate_bps_per_slot_last := new_rate }

/-- `colada.rs:2467` `accrue_funding_with_rate`: accrue with the stored rate, then store the
    new one. A failure of the second step leaves the accrual in place (Rust `?` after a write);
    as a public entry point the runtime rolls both back. -/
def accrue_funding_with_rate (e : RiskEngine) (now_slot oracle_price : Nat) (rate : Int) :
    Except RiskError RiskEngine × RiskEngine :=
  match accrue_funding e now_slot oracle_price with
  | .error err => (.error err, e)
  | .ok e1 =>
    match set_funding_rate_for_next_interval e1 rate with
    | .error err => (.error err, e1)
    | .ok e2 => (.ok e2, e2)

/-- The funding payment of a position `pos` for an index move `delta_f`, `colada.rs:2492–2506`:
    `ceil(pos × ΔF / 10^6)` computed as `(raw + 999_999) / 10^6` when the account pays
    (`raw > 0`) and as a truncating `raw / 10^6` when it receives. `none` = `Overflow`. -/
def funding_payment (pos delta_f : Int) : Option Int := do
  let raw ← i128_checked_mul pos delta_f
  if raw > 0 then
    let r ← i128_checked_add raw 999999
    i128_checked_div r 1000000
  else i128_checked_div raw 1000000

/-- `colada.rs:2479` `settle_account_funding`: charge (or credit) the account's position for
    the global index move since its snapshot, then snapshot the index. Every failure
    (`Overflow`) happens before any write. -/
def settle_account_funding (e : RiskEngine) (idx : Nat) : Result RiskEngine :=
  let global_fi := e.funding_index_qpb_e6
  let a := acct e idx
  match i128_checked_sub global_fi a.funding_index with
  | none => .error .Overflow
  | some delta_f =>
    let r : Result RiskEngine :=
      if delta_f ≠ 0 ∧ a.position_size ≠ 0 then
        match funding_payment a.position_size delta_f with
        | none => .error .Overflow
        | some payment =>
          match i128_checked_sub (acct e idx).pnl payment with
          | none => .error .Overflow
          | some new_pnl => .ok (set_pnl e idx new_pnl)
      else .ok e
    match r with
    | .error err => .error err
    | .ok e => .ok (setAcct e idx { acct e idx with funding_index := global_fi })

/-- `colada.rs:2523` `touch_account`: settle funding of a used account (`AccountNotFound`
    otherwise, before any write). -/
def touch_account (M : Nat) (e : RiskEngine) (idx : Nat) : Result RiskEngine :=
  if !is_used M e idx then .error .AccountNotFound
  else settle_account_funding e idx

/-! ## Spot checks against values computed by hand from the Rust -/

-- 10^6 price × 5 bps × 3 slots / 10^4 = 1500
example : funding_delta 1000000 5 3 = some 1500 := by decide
-- a price of 20 (0.00002 quote per base at 6 decimals) at the maximum 100 bps per slot:
-- accrued slot by slot the index never moves; accrued over 5 slots at once it moves by 1
example : funding_delta 20 100 1 = some 0 := by decide
example : funding_delta 20 100 5 = some 1 := by decide
-- truncation toward zero: −7 × 1 × 1 / 10^4 → 0, not −1
example : funding_delta 7 (-1) 1 = some 0 := by decide
-- the account pays: ceil(3 × 1 / 10^6) = 1; it receives: trunc(−3 / 10^6) = 0
example : funding_payment 3 1 = some 1 := by decide
example : funding_payment (-3) 1 = some 0 := by decide
example : funding_payment 2000000 (-1) = some (-2) := by decide
example : funding_payment I128_MAX 1 = none := by decide

end ColadaEngine.Percolator
