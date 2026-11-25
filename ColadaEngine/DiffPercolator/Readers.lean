/-
  Vector files of the pure readers of `colada.rs` (`percolator.RiskEngine.*`,
  `percolator.Account.*`, `percolator.AccountKind.*`): `self` lists only the fields the reader
  reads, by Rust path; every other field is irrelevant and is left at zero.
-/
import ColadaEngine.DiffPercolator.Ops

namespace ColadaEngine.DiffPercolator

open Lean ColadaEngine.Percolator

/-- Set one engine field named by its Rust path (only the paths the vector files use). -/
def setEngineField (e : RiskEngine) (k : String) (v : Json) : D RiskEngine := do
  let p := e.params
  match k with
  | "vault" => pure { e with vault := ← jnat v }
  | "c_tot" => pure { e with c_tot := ← jnat v }
  | "pnl_pos_tot" => pure { e with pnl_pos_tot := ← jnat v }
  | "insurance_fund.balance" => pure { e with insurance_fund := { e.insurance_fund with balance := ← jnat v } }
  | "current_slot" => pure { e with current_slot := ← jnat v }
  | "last_crank_slot" => pure { e with last_crank_slot := ← jnat v }
  | "max_crank_staleness_slots" => pure { e with max_crank_staleness_slots := ← jnat v }
  | "last_full_sweep_start_slot" => pure { e with last_full_sweep_start_slot := ← jnat v }
  | "used" => pure { e with used := ← (← v.getArr?).mapM jnat }
  | "params.maintenance_margin_bps" => pure { e with params := { p with maintenance_margin_bps := ← jnat v } }
  | "params.liquidation_buffer_bps" => pure { e with params := { p with liquidation_buffer_bps := ← jnat v } }
  | "params.min_liquidation_abs" => pure { e with params := { p with min_liquidation_abs := ← jnat v } }
  | "params.warmup_period_slots" => pure { e with params := { p with warmup_period_slots := ← jnat v } }
  | "params.risk_reduction_threshold" =>
    pure { e with params := { p with risk_reduction_threshold := ← jnat v } }
  | _ => throw s!"unknown engine field {k}"

def setAccountField (a : Account) (k : String) (v : Json) : D Account := do
  match k with
  | "capital" => pure { a with capital := ← jnat v }
  | "pnl" => pure { a with pnl := ← jint v }
  | "position_size" => pure { a with position_size := ← jint v }
  | "entry_price" => pure { a with entry_price := ← jnat v }
  | "fee_credits" => pure { a with fee_credits := ← jint v }
  | "reserved_pnl" => pure { a with reserved_pnl := ← jnat v }
  | "warmup_started_at_slot" => pure { a with warmup_started_at_slot := ← jnat v }
  | "warmup_slope_per_step" => pure { a with warmup_slope_per_step := ← jnat v }
  | "kind" => pure { a with kind := ← jnat v }
  | _ => throw s!"unknown account field {k}"

def objFields (j : Json) : D (List (String × Json)) := do
  match j with
  | .obj kvs => pure (kvs.toArray.toList.map fun ⟨k, v⟩ => (k, v))
  | _ => throw s!"not an object: {j.compress}"

def engineFrom (M : Nat) (j : Json) : D RiskEngine := do
  (← objFields (← jget j "self")).foldlM (fun e (k, v) => setEngineField e k v) (zeroEngine M)

def accountFrom (j : Json) : D Account := do
  (← objFields (← jget j "account")).foldlM (fun a (k, v) => setAccountField a k v) empty_account

def paramsJ (p : RiskParams) : Json := Json.mkObj ((flatParams p).map fun (k, v) => (k, .str v))

/-- `init_in_place {params, nonzero}`: the all-zero engine with one checked field set non-zero. -/
def initEngine (M : Nat) (nz : Json) : D RiskEngine := do
  let e := zeroEngine M
  if nz.isNull then return e
  let i ← fnat nz "index"
  match ← (← jget nz "field").getStr? with
  | "vault" => pure { e with vault := 1 }
  | "insurance_fund.balance" => pure { e with insurance_fund := { e.insurance_fund with balance := 1 } }
  | "insurance_fund.fee_revenue" => pure { e with insurance_fund := { e.insurance_fund with fee_revenue := 1 } }
  | "current_slot" => pure { e with current_slot := 1 }
  | "funding_index_qpb_e6" => pure { e with funding_index_qpb_e6 := -1 }
  | "last_funding_slot" => pure { e with last_funding_slot := 1 }
  | "funding_rate_bps_per_slot_last" => pure { e with funding_rate_bps_per_slot_last := -1 }
  | "last_crank_slot" => pure { e with last_crank_slot := 1 }
  | "total_open_interest" => pure { e with total_open_interest := 1 }
  | "c_tot" => pure { e with c_tot := 1 }
  | "pnl_pos_tot" => pure { e with pnl_pos_tot := 1 }
  | "num_used_accounts" => pure { e with num_used_accounts := 1 }
  | "next_account_id" => pure { e with next_account_id := 1 }
  | "free_head" => pure { e with free_head := 1 }
  | "used" =>
    let w := e.used.size
    pure { e with used := e.used.set! (i % w) (2 ^ (i % 64)) }
  | "next_free" => pure { e with next_free := e.next_free.set! i 1 }
  | f => throw s!"unknown nonzero field {f}"

def unitOutcome (r : Result Unit) : Outcome :=
  match r with | .ok () => .ok .null | .error err => .err (errName err)

/-- Model evaluator for a reader vector file (`M` = the file's `max_accounts`, 64 here). -/
def evalReader (M : Nat) (fn : String) (j : Json) : D (Option Outcome) := do
  match fn with
  | "RiskEngine.account_equity" => pure (some (.ok (jsNat (account_equity (← accountFrom j)))))
  | "RiskEngine.account_equity_mtm_at_oracle" =>
    pure (some (.ok (jsNat (account_equity_mtm_at_oracle (← engineFrom M j) (← accountFrom j)
      (← fnat j "oracle_price")))))
  | "RiskEngine.effective_equity" =>
    pure (some (.ok (jsNat (effective_equity (← engineFrom M j) (← accountFrom j)))))
  | "RiskEngine.effective_pos_pnl" =>
    pure (some (.ok (jsNat (effective_pos_pnl (← engineFrom M j) (← fint j "pnl")))))
  | "RiskEngine.haircut_ratio" =>
    let (n, d) := haircut_ratio (← engineFrom M j)
    pure (some (.ok (.arr #[jsNat n, jsNat d])))
  | "RiskEngine.is_above_maintenance_margin_mtm" =>
    pure (some (.ok (.bool (is_above_maintenance_margin_mtm (← engineFrom M j) (← accountFrom j)
      (← fnat j "oracle_price")))))
  | "RiskEngine.is_above_margin_bps_mtm" =>
    pure (some (.ok (.bool (is_above_margin_bps_mtm (← engineFrom M j) (← accountFrom j)
      (← fnat j "oracle_price") (← fnat j "bps")))))
  | "RiskEngine.is_used" => pure (some (.ok (.bool (is_used M (← engineFrom M j) (← fnat j "idx")))))
  | "RiskEngine.mark_pnl_for_position" =>
    pure (some (match Local.mark_pnl_for_position (← fint j "pos") (← fnat j "entry") (← fnat j "oracle") with
      | .ok v => .ok (jsInt v)
      | .error err => .err (errName err)))
  | "RiskEngine.require_fresh_crank" =>
    pure (some (unitOutcome (Local.require_fresh_crank (← engineFrom M j) (← fnat j "now_slot"))))
  | "RiskEngine.require_recent_full_sweep" =>
    pure (some (unitOutcome (Local.require_recent_full_sweep (← engineFrom M j) (← fnat j "now_slot"))))
  | "RiskEngine.risk_reduction_threshold" =>
    pure (some (.ok (jsNat (risk_reduction_threshold (← engineFrom M j)))))
  | "RiskEngine.signed_residual" =>
    let (b, n) := signed_residual (← fnat j "vault") (← fnat j "c_tot") (← fnat j "insurance")
    pure (some (.ok (.arr #[.bool b, jsNat n])))
  | "RiskEngine.new" =>
    match RiskEngine.new M (← decodeParams (← jget j "params")) with
    | some e => pure (some (.ok (Json.mkObj [("params", paramsJ e.params),
        ("max_crank_staleness_slots", jsNat e.max_crank_staleness_slots)])))
    | none => pure (some .panic)
  | "RiskEngine.init_in_place" =>
    let e ← initEngine M (← jget j "nonzero")
    match init_in_place M e (← decodeParams (← jget j "params")) with
    | .ok e => pure (some (.ok (Json.mkObj [("params", paramsJ e.params),
        ("max_crank_staleness_slots", jsNat e.max_crank_staleness_slots)])))
    | .error err => pure (some (.err (errName err)))
  | "Account.is_lp" => pure (some (.ok (.bool ({ empty_account with kind := ← fnat j "kind" }).is_lp)))
  | "Account.is_user" => pure (some (.ok (.bool ({ empty_account with kind := ← fnat j "kind" }).is_user)))
  | "Account.has_valid_kind" =>
    pure (some (.ok (.bool ({ empty_account with kind := ← fnat j "kind" }).has_valid_kind)))
  | "AccountKind.as_u8" =>
    match ← (← jget j "self").getStr? with
    | "User" => pure (some (.ok (jsNat AccountKind.User.as_u8)))
    | "LP" => pure (some (.ok (jsNat AccountKind.LP.as_u8)))
    | k => throw s!"unknown kind {k}"
  | _ => pure none

/-- The reader evaluator for a vector file name (`MAX_ACCOUNTS = 64`, the default build). -/
def readerEvaluator (name : String) : Option (Json → D (Option (Outcome × Outcome))) :=
  if !name.startsWith "percolator." then none else
  let fn : String := ((name.drop "percolator.".length).dropRight ".jsonl".length).toString
  match evalReader MAX_ACCOUNTS_TEST fn .null with
  | .ok none => none
  | _ => some fun j => do
    match ← evalReader MAX_ACCOUNTS_TEST fn j with
    | some o => pure (some (o, o))
    | none => pure none

end ColadaEngine.DiffPercolator
