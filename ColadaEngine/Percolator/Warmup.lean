/-
  Warmup of positive PnL (`percolator/src/colada.rs:2324–2392`) and the state-machine base
  shared by the keeper, liquidation and funding modules: a monad that keeps the partially
  mutated state when a Rust function returns `Err` (a caller that swallows the error with
  `let _ =` or `match` continues from that state), and a fault for Rust panics.

  The section `ColadaEngine.Percolator.KeeperLocal` holds faithful copies of functions outside this
  module's range (`colada.rs:693–1000`, `1190–1380`, `2892–2945`, `3490–3555`) that the range
  calls. They are replaced at the merge by the definitions of the modules that own them.
-/
import ColadaEngine.Percolator.Types

namespace ColadaEngine.Percolator

/-! ## Faults and the engine monad -/

/-- How a Rust call ends when it does not return `Ok`: an `Err(RiskError)` value, or a panic
    (out-of-bounds index, or a plain `+` / `-` overflowing with `overflow-checks = true`).
    A panic aborts the whole transaction and cannot be swallowed by `let _ =`. -/
inductive Fault where
  | err (e : RiskError)
  | panic
  deriving DecidableEq, Repr

/-- A `&mut self` engine method: on `Err` the state is the one Rust holds at the `return Err`
    (mutations made before the failing check are kept), which is what a swallowing caller sees. -/
abbrev EngM := ExceptT Fault (StateM RiskEngine)

/-- Run an engine method: its result and the state it leaves. -/
def EngM.exec {α : Type} (m : EngM α) (e : RiskEngine) : Except Fault α × RiskEngine :=
  (m.run).run e

/-- A public entry point as the runtime sees it: on any fault the state is rolled back. -/
def EngM.toplevel {α : Type} (m : EngM α) (e : RiskEngine) : Except Fault (α × RiskEngine) :=
  match m.exec e with
  | (.ok a, s) => .ok (a, s)
  | (.error f, _) => .error f

/-- `return Err(err)`. -/
def throwR {α : Type} (err : RiskError) : EngM α := throw (.err err)

/-- A Rust panic. -/
def panicM {α : Type} : EngM α := throw .panic

/-- Lift a `Result` (the error case keeps the state unchanged). -/
def liftR {α : Type} : Result α → EngM α
  | .ok a => pure a
  | .error err => throwR err

/-- Lift a pure state transition that either fails before mutating or succeeds. -/
def liftStep (f : RiskEngine → Result RiskEngine) : EngM Unit := do
  let e ← get
  match f e with
  | .ok e' => set e'
  | .error err => throwR err

/-- `let r = self.f(...)` where the caller inspects or discards `r`: an `Err` becomes a value
    (state kept as the callee left it), a panic still propagates. -/
def tryR {α : Type} (m : EngM α) : EngM (Except RiskError α) :=
  tryCatch (m >>= fun a => pure (.ok a)) fun
    | .err err => pure (.error err)
    | .panic => panicM

/-- `.ok_or(err)?` on an `Option`. -/
def someOr {α : Type} (o : Option α) (err : RiskError) : EngM α :=
  match o with
  | some a => pure a
  | none => throwR err

/-- A plain Rust `+`/`-` on a machine word (`none` = overflow panic). -/
def strict {α : Type} (o : Option α) : EngM α :=
  match o with
  | some a => pure a
  | none => panicM

/-! ## KeeperLocal copies (owned by other modules; replaced at the merge) -/

namespace KeeperLocal

/-- The account in slot `idx` (`self.accounts[idx]`; `empty_account` past the end, where Rust
    would panic — every caller in this range has checked `idx < MAX_ACCOUNTS` first). -/
def acct (e : RiskEngine) (idx : Nat) : Account := e.accounts.getD idx default

/-- Replace the account in slot `idx` (no-op past the end). -/
def setAcct (e : RiskEngine) (idx : Nat) (a : Account) : RiskEngine :=
  { e with accounts := e.accounts.setIfInBounds idx a }

/-- `colada.rs:836` `is_used`: bit `idx` of the occupancy bitmap; `false` from `MAX_ACCOUNTS`. -/
def is_used (M : Nat) (e : RiskEngine) (idx : Nat) : Bool :=
  if idx ≥ M then false
  else ((e.used.getD (idx >>> 6) 0) >>> (idx &&& 63)) &&& 1 == 1

/-- `colada.rs:850` `clear_used`: clear bit `idx` of the bitmap. -/
def clear_used (e : RiskEngine) (idx : Nat) : RiskEngine :=
  { e with used := e.used.modify (idx >>> 6) (fun w => w &&& u64_not (u64_bit (idx &&& 63))) }

/-- `colada.rs:894` `set_pnl`: write an account's PnL and move `pnl_pos_tot` by the change of
    its positive part (saturating add, then saturating sub). -/
def set_pnl (e : RiskEngine) (idx : Nat) (new_pnl : Int) : RiskEngine :=
  let old := (acct e idx).pnl
  let old_pos : Nat := if old > 0 then old.toNat else 0
  let new_pos : Nat := if new_pnl > 0 then new_pnl.toNat else 0
  let e := { e with pnl_pos_tot := u128_sat_sub (u128_sat_add e.pnl_pos_tot new_pos) old_pos }
  setAcct e idx { acct e idx with pnl := new_pnl }

/-- `colada.rs:909` `set_capital`: write an account's capital and move `c_tot` by the change
    (saturating in both directions). -/
def set_capital (e : RiskEngine) (idx : Nat) (new_capital : Nat) : RiskEngine :=
  let old := (acct e idx).capital
  let c := if new_capital ≥ old then u128_sat_add e.c_tot (new_capital - old)
           else u128_sat_sub e.c_tot (old - new_capital)
  let e := { e with c_tot := c }
  setAcct e idx { acct e idx with capital := new_capital }

/-- `colada.rs:953` `signed_residual`: `vault − (c_tot + insurance)` as (sign, magnitude). -/
def signed_residual (vault c_tot insurance : Nat) : Bool × Nat :=
  let obligations := u128_sat_add c_tot insurance
  if vault ≥ obligations then (true, vault - obligations) else (false, obligations - vault)

/-- `colada.rs:938` `haircut_ratio`: the fraction of positive PnL the vault surplus over
    capital and insurance can pay; `(1, 1)` when nobody has profit. -/
def haircut_ratio (e : RiskEngine) : Nat × Nat :=
  if e.pnl_pos_tot = 0 then (1, 1)
  else
    let (solvent, residual) := signed_residual e.vault e.c_tot e.insurance_fund.balance
    let residual_u := if solvent then residual else 0
    (min residual_u e.pnl_pos_tot, e.pnl_pos_tot)

/-- `colada.rs:971` `effective_pos_pnl`: positive PnL after the haircut. -/
def effective_pos_pnl (e : RiskEngine) (pnl : Int) : Nat :=
  if pnl ≤ 0 then 0
  else
    let pos_pnl := pnl.toNat
    let (h_num, h_den) := haircut_ratio e
    if h_den = 0 then pos_pnl else mul_u128 pos_pnl h_num / h_den

/-- `colada.rs:685` `effective_max_funding_rate_bps_per_slot`: the configured cap, never above
    the absolute cap of 100 bps per slot. -/
def effective_max_funding_rate_bps_per_slot (e : RiskEngine) : Nat :=
  min e.params.max_funding_rate_bps_per_slot ABSOLUTE_MAX_FUNDING_RATE_BPS_PER_SLOT

/-- `colada.rs:693` `validate_funding_rate`: `Overflow` for a rate above the cap in magnitude. -/
def validate_funding_rate (e : RiskEngine) (rate : Int) : Result Unit :=
  if i64_unsigned_abs rate > effective_max_funding_rate_bps_per_slot e then .error .Overflow
  else .ok ()

/-- `colada.rs:711` `set_current_slot_monotonic`: the engine clock never goes back. -/
def set_current_slot_monotonic (e : RiskEngine) (now_slot : Nat) : Result RiskEngine :=
  if now_slot < e.current_slot then .error .Unauthorized
  else .ok { e with current_slot := now_slot }

/-- `colada.rs:720` `warmup_cap_for`: how much of `avail_gross` has vested after
    `elapsed_slots` at `slope` per slot; everything once the warmup period has elapsed. -/
def warmup_cap_for (e : RiskEngine) (avail_gross slope elapsed_slots : Nat) : Nat :=
  if avail_gross = 0 then 0
  else
    let period := e.params.warmup_period_slots
    if period = 0 ∨ elapsed_slots ≥ period then avail_gross
    else min avail_gross (mul_u128 slope elapsed_slots)

/-- `colada.rs:1319` `pay_fee_debt_from_capital`: sweep capital into insurance up to the
    account's fee debt. -/
def pay_fee_debt_from_capital (e : RiskEngine) (idx : Nat) : RiskEngine :=
  let a := acct e idx
  if a.fee_credits < 0 ∧ a.capital ≠ 0 then
    let owed := neg_i128_to_u128 a.fee_credits
    let current_cap := a.capital
    let pay := min owed current_cap
    if pay > 0 then
      let e := set_capital e idx (u128_sat_sub current_cap pay)
      let e := { e with insurance_fund :=
        { balance := u128_sat_add e.insurance_fund.balance pay,
          fee_revenue := u128_sat_add e.insurance_fund.fee_revenue pay } }
      setAcct e idx { acct e idx with fee_credits := i128_sat_add (acct e idx).fee_credits
                                                       (u128_as_i128 pay) }
    else e
  else e

/-- `colada.rs:3490` `settle_warmup_to_capital`: a loss is paid from capital at once (the part
    capital cannot cover is written off); vested profit converts to capital at the haircut.
    Fails only, and before any write, on an unused slot. -/
def settle_warmup_to_capital (M : Nat) (e : RiskEngine) (idx : Nat) : Result RiskEngine :=
  if !is_used M e idx then .error .AccountNotFound
  else
    -- §6.1 loss settlement
    let pnl := (acct e idx).pnl
    let e :=
      if pnl < 0 then
        let need := neg_i128_to_u128 pnl
        let capital := (acct e idx).capital
        let pay := min need capital
        let e := if pay > 0 then
            let e := set_capital e idx (capital - pay)
            set_pnl e idx (i128_sat_add pnl (u128_as_i128 pay))
          else e
        if (acct e idx).pnl < 0 then set_pnl e idx 0 else e
      else e
    -- §6.2 profit conversion
    let pnl := (acct e idx).pnl
    if pnl > 0 then
      let positive_pnl := pnl.toNat
      let reserved := (acct e idx).reserved_pnl
      let avail_gross := u128_sat_sub positive_pnl reserved
      let started_at := (acct e idx).warmup_started_at_slot
      let elapsed := u64_sat_sub e.current_slot started_at
      let slope := (acct e idx).warmup_slope_per_step
      let cap := warmup_cap_for e avail_gross slope elapsed
      let x := min avail_gross cap
      let e :=
        if x > 0 then
          let (h_num, h_den) := haircut_ratio e
          let y := if h_den = 0 then x else mul_u128 x h_num / h_den
          let e := set_pnl e idx (pnl - x)
          let e := set_capital e idx (add_u128 (acct e idx).capital y)
          pay_fee_debt_from_capital e idx
        else e
      let e := setAcct e idx { acct e idx with warmup_started_at_slot := e.current_slot }
      let new_pnl := (acct e idx).pnl
      let new_avail := if new_pnl > 0 then u128_sat_sub new_pnl.toNat (acct e idx).reserved_pnl
                       else 0
      let slope := if e.params.warmup_period_slots > 0 then new_avail / e.params.warmup_period_slots
                   else new_avail
      .ok (setAcct e idx { acct e idx with warmup_slope_per_step := slope })
    else .ok e

end KeeperLocal

open KeeperLocal

/-! ## Warmup (`colada.rs:2324–2392`) -/

/-- `colada.rs:2328` `withdrawable_pnl`: the part of an account's unreserved positive PnL that
    has vested by `current_slot`. -/
def withdrawable_pnl (e : RiskEngine) (a : Account) : Nat :=
  let positive_pnl := clamp_pos_i128 a.pnl
  let available_pnl := sub_u128 positive_pnl a.reserved_pnl
  let elapsed_slots := u64_sat_sub e.current_slot a.warmup_started_at_slot
  let warmed_up_cap := warmup_cap_for e available_pnl a.warmup_slope_per_step elapsed_slots
  min available_pnl warmed_up_cap

/-- `colada.rs:2354` `update_warmup_slope`: restart the vesting clock at `current_slot` with
    slope `floor(available positive PnL / warmup period)`. `AccountNotFound` on an unused slot
    (before any write). The `debug_assert!` at `colada.rs:2373` (test/kani builds only) checks
    `slope > 0 ∨ avail_gross < period`, which holds for every input (`floor(a/p) = 0 ↔ a < p`). -/
def update_warmup_slope (M : Nat) (e : RiskEngine) (idx : Nat) : Result RiskEngine :=
  if !is_used M e idx then .error .AccountNotFound
  else
    let a := acct e idx
    let positive_pnl := clamp_pos_i128 a.pnl
    let avail_gross := sub_u128 positive_pnl a.reserved_pnl
    let slope := if e.params.warmup_period_slots > 0 then avail_gross / e.params.warmup_period_slots
                 else avail_gross
    .ok (setAcct e idx { a with warmup_slope_per_step := slope,
                                warmup_started_at_slot := e.current_slot })

-- The names these helpers had before the merge (`Local.*`), kept as aliases.
namespace Local
export KeeperLocal (acct setAcct clear_used effective_max_funding_rate_bps_per_slot validate_funding_rate settle_warmup_to_capital)
end Local

end ColadaEngine.Percolator
