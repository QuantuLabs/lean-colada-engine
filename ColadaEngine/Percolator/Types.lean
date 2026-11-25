/-
  Constants, data structures and error type of `percolator/src/colada.rs`, field for field in
  the Rust order. Machine words become `Nat` / `Int`; the range of every field is stated by the
  well-formedness predicates `Account.WF`, `RiskParams.WF`, `RiskEngine.WF`.

  `MAX_ACCOUNTS` is a compile-time constant selected by Cargo features; here every function
  that reads it takes it as its first explicit argument `M` (one of `MAX_ACCOUNTS_KANI`,
  `MAX_ACCOUNTS_TEST`, `MAX_ACCOUNTS_PROD`).
-/
import ColadaEngine.Percolator.Arith

namespace ColadaEngine.Percolator

/-! ## Constants (`colada.rs:24–67`) -/

/-- `colada.rs:27` `MAX_ACCOUNTS` under `cfg(kani)`. -/
def MAX_ACCOUNTS_KANI : Nat := 4
/-- `colada.rs:30` `MAX_ACCOUNTS` under `feature = "test"` (and not kani). -/
def MAX_ACCOUNTS_TEST : Nat := 64
/-- `colada.rs:33` `MAX_ACCOUNTS` in production (neither kani nor `test`). -/
def MAX_ACCOUNTS_PROD : Nat := 4096

/-- The build configuration that selects `MAX_ACCOUNTS` (`cfg(kani)` wins over `test`). -/
inductive Build where
  | kani
  | test
  | prod
  deriving DecidableEq, Repr

/-- `MAX_ACCOUNTS` for a build configuration. -/
def Build.maxAccounts : Build → Nat
  | .kani => MAX_ACCOUNTS_KANI
  | .test => MAX_ACCOUNTS_TEST
  | .prod => MAX_ACCOUNTS_PROD

/-- `colada.rs:36` `BITMAP_WORDS = (MAX_ACCOUNTS + 63) / 64`. -/
def BITMAP_WORDS (M : Nat) : Nat := (M + 63) / 64
/-- `colada.rs:37` `MAX_ROUNDING_SLACK = MAX_ACCOUNTS as u128`. -/
def MAX_ROUNDING_SLACK (M : Nat) : Nat := M
/-- `colada.rs:39` `ACCOUNT_IDX_MASK = MAX_ACCOUNTS - 1`. -/
def ACCOUNT_IDX_MASK (M : Nat) : Nat := M - 1
/-- `colada.rs:40` the compile-time assertion `MAX_ACCOUNTS.is_power_of_two()`. -/
def MaxAccountsOk (M : Nat) : Prop := ∃ k, M = 2 ^ k ∧ M ≤ 2 ^ 16

/-- `colada.rs:44` `ABSOLUTE_MAX_FUNDING_RATE_BPS_PER_SLOT`. -/
def ABSOLUTE_MAX_FUNDING_RATE_BPS_PER_SLOT : Nat := 100
/-- `colada.rs:48` `GC_CLOSE_BUDGET` (u32). -/
def GC_CLOSE_BUDGET : Nat := 32
/-- `colada.rs:52` `ACCOUNTS_PER_CRANK` (u16). -/
def ACCOUNTS_PER_CRANK : Nat := 256
/-- `colada.rs:56` `LIQ_BUDGET_PER_CRANK` (u16). -/
def LIQ_BUDGET_PER_CRANK : Nat := 120
/-- `colada.rs:60` `FORCE_REALIZE_BUDGET_PER_CRANK` (u16). -/
def FORCE_REALIZE_BUDGET_PER_CRANK : Nat := 32
/-- `colada.rs:64` `MAX_ORACLE_PRICE` (u64): `10^15`. -/
def MAX_ORACLE_PRICE : Nat := 1000000000000000
/-- `colada.rs:69` `MAX_POSITION_ABS` (u128): `10^20`. -/
def MAX_POSITION_ABS : Nat := 100000000000000000000

/-! ## Byte arrays -/

/-- `[u8; 32]` (program ids, context accounts, owner keys). -/
abbrev Bytes32 := Array Nat

/-- `[0u8; 32]`. -/
def ZERO32 : Bytes32 := Array.replicate 32 0

/-- A `[u8; 32]`: exactly 32 bytes. -/
def Bytes32.WF (b : Bytes32) : Prop := b.size = 32 ∧ ∀ x ∈ b, x < 2 ^ 8

/-! ## `AccountKind` (`colada.rs:84`) -/

/-- `colada.rs:84` `AccountKind`, `#[repr(u8)]`. -/
inductive AccountKind where
  | User
  | LP
  deriving DecidableEq, Repr

/-- `colada.rs:91` `AccountKind::as_u8`. -/
def AccountKind.as_u8 : AccountKind → Nat
  | .User => 0
  | .LP => 1

/-! ## `Account` (`colada.rs:106`) -/

/-- `colada.rs:106` `Account`: one slot of the slab (user or LP). -/
structure Account where
  /-- `u64`: unique id, never recycled. -/
  account_id : Nat
  /-- `U128`: deposited capital. -/
  capital : Nat
  /-- `u8`: 0 = User, 1 = LP; other bytes are representable but invalid. -/
  kind : Nat
  /-- `I128`: realized PnL. -/
  pnl : Int
  /-- `u64`: PnL reserved for pending withdrawals. -/
  reserved_pnl : Nat
  /-- `u64`: slot at which warmup started. -/
  warmup_started_at_slot : Nat
  /-- `U128`: linear vesting rate per slot. -/
  warmup_slope_per_step : Nat
  /-- `I128`: position (+ long, − short). -/
  position_size : Int
  /-- `u64`: last mark price at which the position was settled. -/
  entry_price : Nat
  /-- `I128`: funding index snapshot. -/
  funding_index : Int
  /-- `[u8; 32]`: matcher program (zero for users). -/
  matcher_program : Bytes32
  /-- `[u8; 32]`: matcher context (zero for users). -/
  matcher_context : Bytes32
  /-- `[u8; 32]`: owner key. -/
  owner : Bytes32
  /-- `I128`: prepaid maintenance-fee credits (negative = fee debt). -/
  fee_credits : Int
  /-- `u64`: last slot at which maintenance fees were settled. -/
  last_fee_slot : Nat
  deriving DecidableEq, Repr

/-- Every field of an account is within its Rust width. -/
def Account.WF (a : Account) : Prop :=
  InU 64 a.account_id ∧ InU 128 a.capital ∧ InU 8 a.kind ∧ InI 128 a.pnl ∧
  InU 64 a.reserved_pnl ∧ InU 64 a.warmup_started_at_slot ∧ InU 128 a.warmup_slope_per_step ∧
  InI 128 a.position_size ∧ InU 64 a.entry_price ∧ InI 128 a.funding_index ∧
  a.matcher_program.WF ∧ a.matcher_context.WF ∧ a.owner.WF ∧ InI 128 a.fee_credits ∧
  InU 64 a.last_fee_slot

/-- `colada.rs:171` `Account::is_lp`. -/
def Account.is_lp (a : Account) : Bool := a.kind == AccountKind.LP.as_u8
/-- `colada.rs:176` `Account::is_user`. -/
def Account.is_user (a : Account) : Bool := a.kind == AccountKind.User.as_u8
/-- `colada.rs:181` `Account::has_valid_kind`. -/
def Account.has_valid_kind (a : Account) : Bool := a.is_user || a.is_lp

/-- `colada.rs:187` `empty_account`: the all-zero slot (kind byte 0 = User). -/
def empty_account : Account where
  account_id := 0
  capital := 0
  kind := AccountKind.User.as_u8
  pnl := 0
  reserved_pnl := 0
  warmup_started_at_slot := 0
  warmup_slope_per_step := 0
  position_size := 0
  entry_price := 0
  funding_index := 0
  matcher_program := ZERO32
  matcher_context := ZERO32
  owner := ZERO32
  fee_credits := 0
  last_fee_slot := 0

instance : Inhabited Account := ⟨empty_account⟩

/-! ## `InsuranceFund`, `ClosedOutcome` -/

/-- `colada.rs:209` `InsuranceFund`. -/
structure InsuranceFund where
  /-- `U128`: insurance balance. -/
  balance : Nat
  /-- `U128`: accumulated fee revenue (telemetry; never decreases). -/
  fee_revenue : Nat
  deriving DecidableEq, Repr

def InsuranceFund.WF (f : InsuranceFund) : Prop := InU 128 f.balance ∧ InU 128 f.fee_revenue

/-- `colada.rs:219` `ClosedOutcome`. -/
structure ClosedOutcome where
  /-- `u128` -/
  abs_pos : Nat
  /-- `i128` -/
  mark_pnl : Int
  /-- `u128` -/
  cap_before : Nat
  /-- `u128` -/
  cap_after : Nat
  /-- `bool` -/
  position_was_closed : Bool
  deriving DecidableEq, Repr

def ClosedOutcome.WF (o : ClosedOutcome) : Prop :=
  InU 128 o.abs_pos ∧ InI 128 o.mark_pnl ∧ InU 128 o.cap_before ∧ InU 128 o.cap_after

/-! ## `RiskParams` (`colada.rs:235`) -/

/-- `colada.rs:235` `RiskParams`. -/
structure RiskParams where
  /-- `u64` -/
  warmup_period_slots : Nat
  /-- `u64` -/
  maintenance_margin_bps : Nat
  /-- `u64` -/
  initial_margin_bps : Nat
  /-- `u64` -/
  trading_fee_bps : Nat
  /-- `u64` -/
  max_accounts : Nat
  /-- `u64` -/
  max_exec_deviation_bps : Nat
  /-- `U128` -/
  new_account_fee : Nat
  /-- `U128` -/
  risk_reduction_threshold : Nat
  /-- `U128` -/
  maintenance_fee_per_slot : Nat
  /-- `u64` -/
  max_crank_staleness_slots : Nat
  /-- `u64` -/
  max_funding_rate_bps_per_slot : Nat
  /-- `u64` -/
  liquidation_fee_bps : Nat
  /-- `U128` -/
  liquidation_fee_cap : Nat
  /-- `u64` -/
  liquidation_buffer_bps : Nat
  /-- `U128` -/
  min_liquidation_abs : Nat
  deriving DecidableEq, Repr

def RiskParams.WF (p : RiskParams) : Prop :=
  InU 64 p.warmup_period_slots ∧ InU 64 p.maintenance_margin_bps ∧ InU 64 p.initial_margin_bps ∧
  InU 64 p.trading_fee_bps ∧ InU 64 p.max_accounts ∧ InU 64 p.max_exec_deviation_bps ∧
  InU 128 p.new_account_fee ∧ InU 128 p.risk_reduction_threshold ∧
  InU 128 p.maintenance_fee_per_slot ∧ InU 64 p.max_crank_staleness_slots ∧
  InU 64 p.max_funding_rate_bps_per_slot ∧ InU 64 p.liquidation_fee_bps ∧
  InU 128 p.liquidation_fee_cap ∧ InU 64 p.liquidation_buffer_bps ∧
  InU 128 p.min_liquidation_abs

/-! ## `RiskEngine` (`colada.rs:315`) -/

/-- `colada.rs:315` `RiskEngine`: the whole market state (one Solana account). -/
structure RiskEngine where
  /-- `U128`: tokens held by the vault. -/
  vault : Nat
  /-- `InsuranceFund` -/
  insurance_fund : InsuranceFund
  /-- `RiskParams` -/
  params : RiskParams
  /-- `u64` -/
  current_slot : Nat
  /-- `I128`: global funding index (quote per base, 1e6). -/
  funding_index_qpb_e6 : Int
  /-- `u64` -/
  last_funding_slot : Nat
  /-- `i64` -/
  funding_rate_bps_per_slot_last : Int
  /-- `u64` -/
  last_crank_slot : Nat
  /-- `u64` -/
  max_crank_staleness_slots : Nat
  /-- `U128`: Σ |position_size| (maintained incrementally). -/
  total_open_interest : Nat
  /-- `U128`: Σ capital (maintained incrementally). -/
  c_tot : Nat
  /-- `U128`: Σ max(pnl, 0) (maintained incrementally). -/
  pnl_pos_tot : Nat
  /-- `u16` -/
  liq_cursor : Nat
  /-- `u16` -/
  gc_cursor : Nat
  /-- `u64` -/
  last_full_sweep_start_slot : Nat
  /-- `u64` -/
  last_full_sweep_completed_slot : Nat
  /-- `u16` -/
  crank_cursor : Nat
  /-- `u16` -/
  sweep_start_idx : Nat
  /-- `u64` -/
  lifetime_liquidations : Nat
  /-- `u64` -/
  lifetime_force_realize_closes : Nat
  /-- `I128`: Σ position_size over LP accounts. -/
  net_lp_pos : Int
  /-- `U128`: Σ |position_size| over LP accounts. -/
  lp_sum_abs : Nat
  /-- `U128`: monotone upper bound of max |position_size| over LP accounts. -/
  lp_max_abs : Nat
  /-- `U128` -/
  lp_max_abs_sweep : Nat
  /-- `[u64; BITMAP_WORDS]`: occupancy bitmap. -/
  used : Array Nat
  /-- `u16` -/
  num_used_accounts : Nat
  /-- `u64` -/
  next_account_id : Nat
  /-- `u16`: free-list head, `u16::MAX` = empty. -/
  free_head : Nat
  /-- `[u16; MAX_ACCOUNTS]`: free-list links. -/
  next_free : Array Nat
  /-- `[Account; MAX_ACCOUNTS]`: the slab. -/
  accounts : Array Account
  deriving DecidableEq, Repr

/-- Every field of the engine is within its Rust width and the arrays have their Rust lengths
    for `MAX_ACCOUNTS = M`. -/
def RiskEngine.WF (M : Nat) (e : RiskEngine) : Prop :=
  InU 128 e.vault ∧ e.insurance_fund.WF ∧ e.params.WF ∧ InU 64 e.current_slot ∧
  InI 128 e.funding_index_qpb_e6 ∧ InU 64 e.last_funding_slot ∧
  InI 64 e.funding_rate_bps_per_slot_last ∧ InU 64 e.last_crank_slot ∧
  InU 64 e.max_crank_staleness_slots ∧ InU 128 e.total_open_interest ∧ InU 128 e.c_tot ∧
  InU 128 e.pnl_pos_tot ∧ InU 16 e.liq_cursor ∧ InU 16 e.gc_cursor ∧
  InU 64 e.last_full_sweep_start_slot ∧ InU 64 e.last_full_sweep_completed_slot ∧
  InU 16 e.crank_cursor ∧ InU 16 e.sweep_start_idx ∧ InU 64 e.lifetime_liquidations ∧
  InU 64 e.lifetime_force_realize_closes ∧ InI 128 e.net_lp_pos ∧ InU 128 e.lp_sum_abs ∧
  InU 128 e.lp_max_abs ∧ InU 128 e.lp_max_abs_sweep ∧
  e.used.size = BITMAP_WORDS M ∧ (∀ w ∈ e.used, InU 64 w) ∧
  InU 16 e.num_used_accounts ∧ InU 64 e.next_account_id ∧ InU 16 e.free_head ∧
  e.next_free.size = M ∧ (∀ n ∈ e.next_free, InU 16 n) ∧
  e.accounts.size = M ∧ (∀ a ∈ e.accounts, a.WF)

/-! ## `RiskError` (`colada.rs:430`) -/

/-- `colada.rs:430` `RiskError`, same variants in the same order. -/
inductive RiskError where
  | InsufficientBalance
  | Undercollateralized
  | Unauthorized
  | InvalidMatchingEngine
  | PnlNotWarmedUp
  | Overflow
  | AccountNotFound
  | NotAnLPAccount
  | PositionSizeMismatch
  | AccountKindMismatch
  deriving DecidableEq, Repr

/-- `colada.rs:462` `Result<T> = core::result::Result<T, RiskError>`. -/
abbrev Result (α : Type) := Except RiskError α

/-- `colada.rs:525` `div_u128`: `Overflow` on a zero divisor, else the floor quotient. -/
def div_u128 (a b : Nat) : Result Nat :=
  if b = 0 then .error .Overflow else .ok (a / b)

/-- A result paired with the engine state reached when the function returned. Used for the
    functions whose errors some Rust caller swallows (`let _ = …`, `.is_ok()`): there the
    mutations made before the failing check are NOT rolled back, so the model must keep them. -/
abbrev StResult (α : Type) := RiskEngine × Result α

/-- The error-only view of a state-carrying result (what a caller that propagates with `?`
    observes: on `Err` the runtime rolls the whole instruction back). -/
def StResult.toResult {α : Type} (r : StResult α) : Except RiskError (RiskEngine × α) :=
  match r.2 with
  | .ok a => .ok (r.1, a)
  | .error err => .error err

example : div_u128 7 0 = .error .Overflow := rfl
example : div_u128 7 2 = .ok 3 := rfl

/-! ## `CrankOutcome` (`colada.rs:466`) -/

/-- `colada.rs:466` `CrankOutcome`. -/
structure CrankOutcome where
  /-- `bool` -/
  advanced : Bool
  /-- `u64` -/
  slots_forgiven : Nat
  /-- `bool` -/
  caller_settle_ok : Bool
  /-- `bool` -/
  force_realize_needed : Bool
  /-- `bool` -/
  panic_needed : Bool
  /-- `u32` -/
  num_liquidations : Nat
  /-- `u16` -/
  num_liq_errors : Nat
  /-- `u32` -/
  num_gc_closed : Nat
  /-- `u16` -/
  force_realize_closed : Nat
  /-- `u16` -/
  force_realize_errors : Nat
  /-- `u16` -/
  last_cursor : Nat
  /-- `bool` -/
  sweep_complete : Bool
  deriving DecidableEq, Repr

def CrankOutcome.WF (o : CrankOutcome) : Prop :=
  InU 64 o.slots_forgiven ∧ InU 32 o.num_liquidations ∧ InU 16 o.num_liq_errors ∧
  InU 32 o.num_gc_closed ∧ InU 16 o.force_realize_closed ∧ InU 16 o.force_realize_errors ∧
  InU 16 o.last_cursor

/-! ## Matching engine (`colada.rs:592–647`) -/

/-- `colada.rs:594` `TradeExecution`. -/
structure TradeExecution where
  /-- `u64` -/
  price : Nat
  /-- `i128` -/
  size : Int
  deriving DecidableEq, Repr

def TradeExecution.WF (t : TradeExecution) : Prop := InU 64 t.price ∧ InI 128 t.size

/-- `colada.rs:607` the `MatchingEngine` trait, as its one method `execute_match`:
    `(lp_program, lp_context, lp_account_id, oracle_price, size) → Result<TradeExecution>`. -/
abbrev MatchingEngine :=
  Bytes32 → Bytes32 → Nat → Nat → Int → Result TradeExecution

/-- `colada.rs:632` `NoOpMatcher`: fills the requested size at the oracle price. -/
def NoOpMatcher : MatchingEngine :=
  fun _ _ _ oracle_price size => .ok { price := oracle_price, size := size }

deriving instance Inhabited for InsuranceFund, RiskParams, RiskEngine, ClosedOutcome,
  CrankOutcome, TradeExecution, RiskError

end ColadaEngine.Percolator
