/-
  Inputs of the reader vector files: `self` names only the engine fields the reader reads, by
  Rust path, and `account` only the account fields; every other field is zero.
-/
import ColadaEngine.DiffPercolator.Codec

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

/-- Wrap a model reader evaluator as a vector-file evaluator (`MAX_ACCOUNTS = 64`, the default
    build); both members of the pair are the model. -/
def readerFileEvaluator (ev : Nat → String → Json → D (Option Outcome)) (name : String) :
    Option (Json → D (Option (Outcome × Outcome))) :=
  if !name.startsWith "percolator." then none else
  let fn : String := ((name.drop "percolator.".length).dropRight ".jsonl".length).toString
  match ev MAX_ACCOUNTS_TEST fn .null with
  | .ok none => none
  | _ => some fun j => do
    match ← ev MAX_ACCOUNTS_TEST fn j with
    | some o => pure (some (o, o))
    | none => pure none

end ColadaEngine.DiffPercolator
