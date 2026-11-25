/-
  Dispatch of the `wt/h` ops (keeper crank, liquidation, warmup, funding) to their own model
  (`Warmup`, `Funding`, `Liquidation`, `Crank`). These modules cannot be imported together with
  `Fees` (`touch_account_for_force_realize`) or `Utilities` (the `KeeperLocal` helpers), so this
  dispatch is run by `scripts/trace-check.sh` through the interpreter (`lean --run`) instead of
  being linked into `tracecheck`.
-/
import ColadaEngine.DiffPercolator.Replay
import ColadaEngine.DiffPercolator.ReaderInput
import ColadaEngine.Percolator.Crank

namespace ColadaEngine.DiffPercolator

open Lean ColadaEngine.Percolator

def crankJ (o : CrankOutcome) : Json :=
  Json.mkObj [("advanced", .bool o.advanced), ("slots_forgiven", jsNat o.slots_forgiven),
    ("caller_settle_ok", .bool o.caller_settle_ok),
    ("force_realize_needed", .bool o.force_realize_needed), ("panic_needed", .bool o.panic_needed),
    ("num_liquidations", jsNat o.num_liquidations), ("num_liq_errors", jsNat o.num_liq_errors),
    ("num_gc_closed", jsNat o.num_gc_closed), ("force_realize_closed", jsNat o.force_realize_closed),
    ("force_realize_errors", jsNat o.force_realize_errors), ("last_cursor", jsNat o.last_cursor),
    ("sweep_complete", .bool o.sweep_complete)]

/-- A public `&mut self` entry point in `EngM`: on any fault the runtime rolls back. -/
def ofEngM {α : Type} (m : EngM α) (e : RiskEngine) (f : α → Json) : Applied :=
  match m.exec e with
  | (.ok a, e) => okWith e (f a)
  | (.error (.err err), e') => { errWith err with failDiffered := some (decide (e' ≠ e)) }
  | (.error .panic, e') => { out := .panic, state := none, failDiffered := some (decide (e' ≠ e)) }

def applyOpH (M : Nat) (e : RiskEngine) (op : String) (a : Json) : D (Option Applied) := do
  match op with
  | "keeper_crank" =>
    pure (some <| ofEngM (keeper_crank M (← fnat a "caller_idx") (← fnat a "now_slot")
      (← fnat a "oracle_price") (← fint a "funding_rate_bps_per_slot") (← fbool a "allow_panic")) e crankJ)
  | "liquidate_at_oracle" =>
    pure (some <| ofEngM (liquidate_at_oracle M (← fnat a "idx") (← fnat a "now_slot")
      (← fnat a "oracle_price")) e .bool)
  | "update_warmup_slope" => pure (some <| unitR (update_warmup_slope M e (← fnat a "idx")))
  | "accrue_funding" =>
    pure (some <| unitR (accrue_funding e (← fnat a "now_slot") (← fnat a "oracle_price")))
  | "set_funding_rate_for_next_interval" =>
    pure (some <| unitR (set_funding_rate_for_next_interval e (← fint a "new_rate_bps_per_slot")))
  | "accrue_funding_with_rate" =>
    -- a public entry point: the state kept on a failure of the second step is rolled back
    let (r, e') := accrue_funding_with_rate e (← fnat a "now_slot") (← fnat a "oracle_price")
      (← fint a "funding_rate_bps_per_slot")
    pure (some <| match r with
      | .ok e2 => okWith e2 .null
      | .error err => { errWith err with failDiffered := some (decide (e' ≠ e)) })
  | "touch_account" => pure (some <| unitR (touch_account M e (← fnat a "idx")))
  | "settle_mark_to_oracle" =>
    pure (some <| unitR (settle_mark_to_oracle M e (← fnat a "idx") (← fnat a "oracle_price")))
  | "touch_account_full" =>
    pure (some <| ofEngM (touch_account_full M (← fnat a "idx") (← fnat a "now_slot")
      (← fnat a "oracle_price")) e fun () => .null)
  | _ => pure none

def applyViewH (_M : Nat) (e : RiskEngine) (op : String) (a : Json) : D (Option Outcome) := do
  let ac (k : String) : D Account := do pure (e.accounts.getD (← fnat a k) default)
  let unitOut (r : Result Unit) : Outcome :=
    match r with | .ok () => .ok .null | .error err => .err (errName err)
  match op with
  | "view.withdrawable_pnl" => pure (some (.ok (jsNat (withdrawable_pnl e (← ac "idx")))))
  | "view.compute_liquidation_close_amount" =>
    let (n, full) := compute_liquidation_close_amount e (← ac "idx") (← fnat a "oracle_price")
    pure (some (.ok (.arr #[jsNat n, .bool full])))
  | "view.require_fresh_crank" => pure (some (unitOut (require_fresh_crank e (← fnat a "now_slot"))))
  | "view.require_recent_full_sweep" =>
    pure (some (unitOut (require_recent_full_sweep e (← fnat a "now_slot"))))
  | _ => pure none

/-- The `wt/h` readers with a vector file. -/
def evalReaderH (M : Nat) (fn : String) (j : Json) : D (Option Outcome) := do
  match fn with
  | "RiskEngine.withdrawable_pnl" =>
    pure (some (.ok (jsNat (withdrawable_pnl (← engineFrom M j) (← accountFrom j)))))
  | "RiskEngine.compute_liquidation_close_amount" =>
    let (n, full) := compute_liquidation_close_amount (← engineFrom M j) (← accountFrom j)
      (← fnat j "oracle_price")
    pure (some (.ok (.arr #[jsNat n, .bool full])))
  | _ => pure none

/-- The `wt/h` dispatch. -/
def dispatchH : Dispatch :=
  { op := applyOpH, view := applyViewH, owner := fun _ => "wt/h" }

end ColadaEngine.DiffPercolator
