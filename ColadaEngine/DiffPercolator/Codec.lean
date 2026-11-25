/-
  JSON codec between the trace format of `docs/TRACES.md` and the Lean model of
  `ColadaEngine/Percolator/Types.lean`: decode `RiskParams`, the engine state `S` and the
  arguments; flatten a model state into `field = value` pairs for a field-by-field comparison.
-/
import Lean.Data.Json
import ColadaEngine.Percolator.Accounts

namespace ColadaEngine.DiffPercolator

open Lean ColadaEngine.Percolator

/-- A decoding step: `Except` with a message naming what could not be read. -/
abbrev D := Except String

def jget (j : Json) (k : String) : D Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"missing field {k}"

def jnat (j : Json) : D Nat := do
  let s ← j.getStr?
  match s.toNat? with
  | some n => pure n
  | none => throw s!"not a natural number: {s}"

def jint (j : Json) : D Int := do
  let s ← j.getStr?
  match s.toInt? with
  | some n => pure n
  | none => throw s!"not an integer: {s}"

def jbool (j : Json) : D Bool :=
  match j with
  | .bool b => pure b
  | _ => throw s!"not a bool: {j.compress}"

def fnat (j : Json) (k : String) : D Nat := do jnat (← jget j k)
def fint (j : Json) (k : String) : D Int := do jint (← jget j k)
def fbool (j : Json) (k : String) : D Bool := do jbool (← jget j k)

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- `[u8; 32]`: one lowercase hex string of 64 characters. -/
def jbytes (j : Json) : D Bytes32 := do
  let s ← j.getStr?
  let cs := s.toList.toArray
  if cs.size ≠ 64 then throw s!"not 32 bytes: {s}"
  let mut out : Array Nat := #[]
  for i in [0:32] do
    match hexVal cs[2 * i]!, hexVal cs[2 * i + 1]! with
    | some h, some l => out := out.push (16 * h + l)
    | _, _ => throw s!"not hex: {s}"
  pure out

def fbytes (j : Json) (k : String) : D Bytes32 := do jbytes (← jget j k)

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '?'

def bytesHex (b : Bytes32) : String :=
  String.mk (b.toList.flatMap fun x => [hexDigit (x / 16), hexDigit (x % 16)])

def decodeParams (j : Json) : D RiskParams := do
  pure { warmup_period_slots := ← fnat j "warmup_period_slots"
         maintenance_margin_bps := ← fnat j "maintenance_margin_bps"
         initial_margin_bps := ← fnat j "initial_margin_bps"
         trading_fee_bps := ← fnat j "trading_fee_bps"
         max_accounts := ← fnat j "max_accounts"
         max_exec_deviation_bps := ← fnat j "max_exec_deviation_bps"
         new_account_fee := ← fnat j "new_account_fee"
         risk_reduction_threshold := ← fnat j "risk_reduction_threshold"
         maintenance_fee_per_slot := ← fnat j "maintenance_fee_per_slot"
         max_crank_staleness_slots := ← fnat j "max_crank_staleness_slots"
         max_funding_rate_bps_per_slot := ← fnat j "max_funding_rate_bps_per_slot"
         liquidation_fee_bps := ← fnat j "liquidation_fee_bps"
         liquidation_fee_cap := ← fnat j "liquidation_fee_cap"
         liquidation_buffer_bps := ← fnat j "liquidation_buffer_bps"
         min_liquidation_abs := ← fnat j "min_liquidation_abs" }

def decodeAccount (j : Json) : D Account := do
  pure { account_id := ← fnat j "account_id"
         capital := ← fnat j "capital"
         kind := ← fnat j "kind"
         pnl := ← fint j "pnl"
         reserved_pnl := ← fnat j "reserved_pnl"
         warmup_started_at_slot := ← fnat j "warmup_started_at_slot"
         warmup_slope_per_step := ← fnat j "warmup_slope_per_step"
         position_size := ← fint j "position_size"
         entry_price := ← fnat j "entry_price"
         funding_index := ← fint j "funding_index"
         matcher_program := ← fbytes j "matcher_program"
         matcher_context := ← fbytes j "matcher_context"
         owner := ← fbytes j "owner"
         fee_credits := ← fint j "fee_credits"
         last_fee_slot := ← fnat j "last_fee_slot" }

/-- The all-zero engine on which `init_in_place` runs (every byte zero, so every account is the
    empty account and every free-list link is 0). -/
def zeroEngine (M : Nat) : RiskEngine :=
  { vault := 0, insurance_fund := { balance := 0, fee_revenue := 0 }
    params := { warmup_period_slots := 0, maintenance_margin_bps := 0, initial_margin_bps := 0,
                trading_fee_bps := 0, max_accounts := 0, max_exec_deviation_bps := 0,
                new_account_fee := 0, risk_reduction_threshold := 0,
                maintenance_fee_per_slot := 0, max_crank_staleness_slots := 0,
                max_funding_rate_bps_per_slot := 0, liquidation_fee_bps := 0,
                liquidation_fee_cap := 0, liquidation_buffer_bps := 0, min_liquidation_abs := 0 }
    current_slot := 0, funding_index_qpb_e6 := 0, last_funding_slot := 0,
    funding_rate_bps_per_slot_last := 0, last_crank_slot := 0, max_crank_staleness_slots := 0,
    total_open_interest := 0, c_tot := 0, pnl_pos_tot := 0, liq_cursor := 0, gc_cursor := 0,
    last_full_sweep_start_slot := 0, last_full_sweep_completed_slot := 0, crank_cursor := 0,
    sweep_start_idx := 0, lifetime_liquidations := 0, lifetime_force_realize_closes := 0,
    net_lp_pos := 0, lp_sum_abs := 0, lp_max_abs := 0, lp_max_abs_sweep := 0,
    used := Array.replicate (BITMAP_WORDS M) 0, num_used_accounts := 0, next_account_id := 0,
    free_head := 0, next_free := Array.replicate M 0,
    accounts := Array.replicate M empty_account }

/-- Decode a Rust state `S` (sparse `next_free` and `accounts`) into the model, for
    `MAX_ACCOUNTS = M`. -/
def decodeState (M : Nat) (j : Json) : D RiskEngine := do
  let ins ← jget j "insurance_fund"
  let usedJ ← (← jget j "used").getArr?
  let used ← usedJ.mapM jnat
  let mut nf := initial_next_free M
  for p in ← (← jget j "next_free").getArr? do
    let pa ← p.getArr?
    if pa.size ≠ 2 then throw "next_free entry is not a pair"
    let i ← jnat pa[0]!
    let v ← jnat pa[1]!
    if i ≥ M then throw s!"next_free index {i} out of range"
    nf := nf.set! i v
  let mut accs := Array.replicate M empty_account
  for aj in ← (← jget j "accounts").getArr? do
    let i ← fnat aj "idx"
    if i ≥ M then throw s!"account index {i} out of range"
    accs := accs.set! i (← decodeAccount aj)
  pure { vault := ← fnat j "vault"
         insurance_fund := { balance := ← fnat ins "balance", fee_revenue := ← fnat ins "fee_revenue" }
         params := ← decodeParams (← jget j "params")
         current_slot := ← fnat j "current_slot"
         funding_index_qpb_e6 := ← fint j "funding_index_qpb_e6"
         last_funding_slot := ← fnat j "last_funding_slot"
         funding_rate_bps_per_slot_last := ← fint j "funding_rate_bps_per_slot_last"
         last_crank_slot := ← fnat j "last_crank_slot"
         max_crank_staleness_slots := ← fnat j "max_crank_staleness_slots"
         total_open_interest := ← fnat j "total_open_interest"
         c_tot := ← fnat j "c_tot"
         pnl_pos_tot := ← fnat j "pnl_pos_tot"
         liq_cursor := ← fnat j "liq_cursor"
         gc_cursor := ← fnat j "gc_cursor"
         last_full_sweep_start_slot := ← fnat j "last_full_sweep_start_slot"
         last_full_sweep_completed_slot := ← fnat j "last_full_sweep_completed_slot"
         crank_cursor := ← fnat j "crank_cursor"
         sweep_start_idx := ← fnat j "sweep_start_idx"
         lifetime_liquidations := ← fnat j "lifetime_liquidations"
         lifetime_force_realize_closes := ← fnat j "lifetime_force_realize_closes"
         net_lp_pos := ← fint j "net_lp_pos"
         lp_sum_abs := ← fnat j "lp_sum_abs"
         lp_max_abs := ← fnat j "lp_max_abs"
         lp_max_abs_sweep := ← fnat j "lp_max_abs_sweep"
         used := used
         num_used_accounts := ← fnat j "num_used_accounts"
         next_account_id := ← fnat j "next_account_id"
         free_head := ← fnat j "free_head"
         next_free := nf
         accounts := accs }

def flatParams (p : RiskParams) : List (String × String) :=
  [("warmup_period_slots", toString p.warmup_period_slots),
   ("maintenance_margin_bps", toString p.maintenance_margin_bps),
   ("initial_margin_bps", toString p.initial_margin_bps),
   ("trading_fee_bps", toString p.trading_fee_bps),
   ("max_accounts", toString p.max_accounts),
   ("max_exec_deviation_bps", toString p.max_exec_deviation_bps),
   ("new_account_fee", toString p.new_account_fee),
   ("risk_reduction_threshold", toString p.risk_reduction_threshold),
   ("maintenance_fee_per_slot", toString p.maintenance_fee_per_slot),
   ("max_crank_staleness_slots", toString p.max_crank_staleness_slots),
   ("max_funding_rate_bps_per_slot", toString p.max_funding_rate_bps_per_slot),
   ("liquidation_fee_bps", toString p.liquidation_fee_bps),
   ("liquidation_fee_cap", toString p.liquidation_fee_cap),
   ("liquidation_buffer_bps", toString p.liquidation_buffer_bps),
   ("min_liquidation_abs", toString p.min_liquidation_abs)]

def flatAccount (a : Account) : List (String × String) :=
  [("account_id", toString a.account_id), ("capital", toString a.capital),
   ("kind", toString a.kind), ("pnl", toString a.pnl),
   ("reserved_pnl", toString a.reserved_pnl),
   ("warmup_started_at_slot", toString a.warmup_started_at_slot),
   ("warmup_slope_per_step", toString a.warmup_slope_per_step),
   ("position_size", toString a.position_size), ("entry_price", toString a.entry_price),
   ("funding_index", toString a.funding_index),
   ("matcher_program", bytesHex a.matcher_program),
   ("matcher_context", bytesHex a.matcher_context), ("owner", bytesHex a.owner),
   ("fee_credits", toString a.fee_credits), ("last_fee_slot", toString a.last_fee_slot)]

/-- Every field of the engine as `path = value` (accounts and free-list links slot by slot, so
    two states of the same `MAX_ACCOUNTS` flatten to the same paths in the same order). -/
def flatState (e : RiskEngine) : Array (String × String) := Id.run do
  let mut out : Array (String × String) := #[
    ("vault", toString e.vault),
    ("insurance_fund.balance", toString e.insurance_fund.balance),
    ("insurance_fund.fee_revenue", toString e.insurance_fund.fee_revenue)]
  for (k, v) in flatParams e.params do out := out.push ("params." ++ k, v)
  out := out ++ #[
    ("current_slot", toString e.current_slot),
    ("funding_index_qpb_e6", toString e.funding_index_qpb_e6),
    ("last_funding_slot", toString e.last_funding_slot),
    ("funding_rate_bps_per_slot_last", toString e.funding_rate_bps_per_slot_last),
    ("last_crank_slot", toString e.last_crank_slot),
    ("max_crank_staleness_slots", toString e.max_crank_staleness_slots),
    ("total_open_interest", toString e.total_open_interest),
    ("c_tot", toString e.c_tot), ("pnl_pos_tot", toString e.pnl_pos_tot),
    ("liq_cursor", toString e.liq_cursor), ("gc_cursor", toString e.gc_cursor),
    ("last_full_sweep_start_slot", toString e.last_full_sweep_start_slot),
    ("last_full_sweep_completed_slot", toString e.last_full_sweep_completed_slot),
    ("crank_cursor", toString e.crank_cursor), ("sweep_start_idx", toString e.sweep_start_idx),
    ("lifetime_liquidations", toString e.lifetime_liquidations),
    ("lifetime_force_realize_closes", toString e.lifetime_force_realize_closes),
    ("net_lp_pos", toString e.net_lp_pos), ("lp_sum_abs", toString e.lp_sum_abs),
    ("lp_max_abs", toString e.lp_max_abs), ("lp_max_abs_sweep", toString e.lp_max_abs_sweep),
    ("used.len", toString e.used.size)]
  for i in [0:e.used.size] do out := out.push (s!"used[{i}]", toString e.used[i]!)
  out := out ++ #[("num_used_accounts", toString e.num_used_accounts),
    ("next_account_id", toString e.next_account_id), ("free_head", toString e.free_head),
    ("next_free.len", toString e.next_free.size)]
  for i in [0:e.next_free.size] do out := out.push (s!"next_free[{i}]", toString e.next_free[i]!)
  out := out.push ("accounts.len", toString e.accounts.size)
  for i in [0:e.accounts.size] do
    for (k, v) in flatAccount e.accounts[i]! do out := out.push (s!"accounts[{i}].{k}", v)
  return out

/-- The differing fields of two states: `(path, model value, rust value)`. -/
def diffStates (model rust : RiskEngine) : Array (String × String × String) := Id.run do
  let a := flatState model
  let b := flatState rust
  let mut out := #[]
  for i in [0:max a.size b.size] do
    let (ka, va) := a.getD i ("<missing>", "<missing>")
    let (kb, vb) := b.getD i ("<missing>", "<missing>")
    if ka ≠ kb then out := out.push (ka ++ " / " ++ kb, va, vb)
    else if va ≠ vb then out := out.push (ka, va, vb)
  return out

def errName : RiskError → String
  | .InsufficientBalance => "InsufficientBalance"
  | .Undercollateralized => "Undercollateralized"
  | .Unauthorized => "Unauthorized"
  | .InvalidMatchingEngine => "InvalidMatchingEngine"
  | .PnlNotWarmedUp => "PnlNotWarmedUp"
  | .Overflow => "Overflow"
  | .AccountNotFound => "AccountNotFound"
  | .NotAnLPAccount => "NotAnLPAccount"
  | .PositionSizeMismatch => "PositionSizeMismatch"
  | .AccountKindMismatch => "AccountKindMismatch"

def errOfName : String → Option RiskError
  | "InsufficientBalance" => some .InsufficientBalance
  | "Undercollateralized" => some .Undercollateralized
  | "Unauthorized" => some .Unauthorized
  | "InvalidMatchingEngine" => some .InvalidMatchingEngine
  | "PnlNotWarmedUp" => some .PnlNotWarmedUp
  | "Overflow" => some .Overflow
  | "AccountNotFound" => some .AccountNotFound
  | "NotAnLPAccount" => some .NotAnLPAccount
  | "PositionSizeMismatch" => some .PositionSizeMismatch
  | "AccountKindMismatch" => some .AccountKindMismatch
  | _ => none

/-- An outcome as the trace writes it: `{"ok": V}`, `{"err": "Variant"}`, `{"panic": msg}`. -/
inductive Outcome where
  | ok (v : Json)
  | err (name : String)
  | panic

def Outcome.render : Outcome → String
  | .ok v => "{\"ok\":" ++ v.compress ++ "}"
  | .err n => "{\"err\":\"" ++ n ++ "\"}"
  | .panic => "{\"panic\"}"

def decodeOutcome (j : Json) : D Outcome :=
  match j.getObjVal? "ok", j.getObjVal? "err", j.getObjVal? "panic" with
  | .ok v, _, _ => pure (.ok v)
  | _, .ok (.str n), _ => pure (.err n)
  | _, _, .ok _ => pure .panic
  | _, _, _ => throw s!"bad outcome {j.compress}"

/-- Same outcome (a panic matches any panic message). -/
def Outcome.same : Outcome → Outcome → Bool
  | .ok a, .ok b => a.compress == b.compress
  | .err a, .err b => a == b
  | .panic, .panic => true
  | _, _ => false

def jsNat (n : Nat) : Json := .str (toString n)
def jsInt (n : Int) : Json := .str (toString n)

/-- What a model operation produced: its outcome and, on `ok`, the new state. -/
structure Applied where
  out : Outcome
  state : Option RiskEngine
  /-- On `err` / `panic`: whether the model had changed the state before failing (only for the
      operations whose model exposes that state), compared with `rolled_back_state_differed`. -/
  failDiffered : Option Bool := none

def okWith (e : RiskEngine) (v : Json) : Applied := { out := .ok v, state := some e }
def errWith (err : RiskError) : Applied := { out := .err (errName err), state := none }

def ofResult {α : Type} (r : Result α) (f : α → RiskEngine × Json) : Applied :=
  match r with
  | .ok a => let (e, v) := f a; okWith e v
  | .error err => errWith err

def unitR (r : Result RiskEngine) : Applied := ofResult r fun e => (e, .null)

/-- Step 0: `new` (panics when `sanitize_params` asserts) or `init_in_place` on a zero engine. -/
def applyInit (M : Nat) (op : String) (a : Json) : D Applied := do
  let p ← decodeParams (← jget a "params")
  match op with
  | "new" =>
    match RiskEngine.new M p with
    | some e => pure (okWith e .null)
    | none => pure { out := .panic, state := none }
  | "init_in_place" => pure (unitR (init_in_place M (zeroEngine M) p))
  | _ => throw s!"bad step 0 op {op}"

end ColadaEngine.DiffPercolator
