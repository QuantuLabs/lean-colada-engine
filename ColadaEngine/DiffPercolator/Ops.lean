/-
  Dispatch of a trace step to the model operation that specifies it.

  Imported model: `wt/g` (`Accounts`, `Fees`: state, accounts, fees) and `wt/i` (`Vault`,
  `Trading`, `Utilities`: deposits, withdrawals, trading, utilities). The `wt/h` modules
  (`Warmup`, `Funding`, `Liquidation`, `Crank`) cannot be imported in the same environment:
  `Liquidation.touch_account_for_force_realize` is also defined by `Fees`, and the
  `Local` helpers of `Warmup` (`is_used`, `set_pnl`, …) are also defined by `Utilities`.
  Their ops are reported `not_wired` until the names are disjoint.
-/
import ColadaEngine.DiffPercolator.Codec
import ColadaEngine.Percolator.Fees
import ColadaEngine.Percolator.Vault

namespace ColadaEngine.DiffPercolator

open Lean ColadaEngine.Percolator

/-- The 30 mutating ops of `docs/TRACES.md`. -/
def allOps : List String :=
  ["init_in_place", "set_pnl", "set_capital", "recompute_aggregates", "add_user", "add_lp",
   "settle_maintenance_fee", "set_owner", "set_reserved_pnl", "deposit_fee_credits",
   "add_fee_credits", "set_risk_reduction_threshold", "close_account", "garbage_collect_dust",
   "keeper_crank", "liquidate_at_oracle", "update_warmup_slope", "accrue_funding",
   "set_funding_rate_for_next_interval", "accrue_funding_with_rate", "touch_account",
   "settle_mark_to_oracle", "touch_account_full", "deposit", "withdraw", "execute_trade",
   "settle_loss_only", "settle_warmup_to_capital", "top_up_insurance_fund", "advance_slot"]

/-- Which model branch owns each op (for attributing a divergence). -/
def owner (op : String) : String :=
  if ["init_in_place", "new", "set_pnl", "set_capital", "recompute_aggregates", "add_user",
      "add_lp", "settle_maintenance_fee", "set_owner", "set_reserved_pnl",
      "deposit_fee_credits", "add_fee_credits", "set_risk_reduction_threshold",
      "close_account", "garbage_collect_dust"].contains op then "wt/g"
  else if ["keeper_crank", "liquidate_at_oracle", "accrue_funding",
      "set_funding_rate_for_next_interval", "accrue_funding_with_rate"].contains op then "wt/h"
  else if ["update_warmup_slope", "touch_account", "settle_mark_to_oracle",
      "touch_account_full"].contains op then "wt/h (run: wt/i Local copy)"
  else "wt/i"

/-- What a model operation produced: its outcome and, on `ok`, the new state. -/
structure Applied where
  out : Outcome
  state : Option RiskEngine

def okWith (e : RiskEngine) (v : Json) : Applied := { out := .ok v, state := some e }
def errWith (err : RiskError) : Applied := { out := .err (errName err), state := none }

def ofResult {α : Type} (r : Result α) (f : α → RiskEngine × Json) : Applied :=
  match r with
  | .ok a => let (e, v) := f a; okWith e v
  | .error err => errWith err

def unitR (r : Result RiskEngine) : Applied := ofResult r fun e => (e, .null)

/-- The scripted matcher: returns the step's `fill`, whatever its arguments. -/
def scriptedMatcher (fill : Json) : D MatchingEngine := do
  match fill.getObjVal? "ok", fill.getObjVal? "err" with
  | .ok x, _ =>
    let t : TradeExecution := { price := ← fnat x "price", size := ← fint x "size" }
    pure fun _ _ _ _ _ => .ok t
  | _, .ok (.str n) =>
    match errOfName n with
    | some err => pure fun _ _ _ _ _ => .error err
    | none => throw s!"unknown matcher error {n}"
  | _, _ => throw s!"bad fill {fill.compress}"

/-- Apply the model of `op` with `args` to `e` (`MAX_ACCOUNTS = M`). `.error` = decode failure;
    `none` = op not wired. -/
def applyOp (M : Nat) (e : RiskEngine) (op : String) (a : Json) : D (Option Applied) := do
  match op with
  | "init_in_place" => pure (some <| unitR (init_in_place M e (← decodeParams (← jget a "params"))))
  | "set_pnl" =>
    let idx ← fnat a "idx"
    -- `colada.rs` indexes `self.accounts[idx]`: out of bounds panics.
    if idx ≥ M then pure (some { out := .panic, state := none })
    else pure (some <| okWith (set_pnl e idx (← fint a "new_pnl")) .null)
  | "set_capital" =>
    let idx ← fnat a "idx"
    if idx ≥ M then pure (some { out := .panic, state := none })
    else pure (some <| okWith (set_capital e idx (← fnat a "new_capital")) .null)
  | "recompute_aggregates" => pure (some <| okWith (recompute_aggregates M e) .null)
  | "add_user" => pure (some <| ofResult (add_user e (← fnat a "fee_payment")) fun (e, i) => (e, jsNat i))
  | "add_lp" =>
    pure (some <| ofResult (add_lp e (← fbytes a "matching_engine_program")
      (← fbytes a "matching_engine_context") (← fnat a "fee_payment")) fun (e, i) => (e, jsNat i))
  | "settle_maintenance_fee" =>
    pure (some <| ofResult (settle_maintenance_fee M is_above_maintenance_margin_mtm e (← fnat a "idx")
      (← fnat a "now_slot") (← fnat a "oracle_price")) fun (e, p) => (e, jsNat p))
  | "set_owner" =>
    pure (some <| unitR (set_owner M e (← fnat a "idx") (← fbytes a "caller") (← fbytes a "owner")))
  | "set_reserved_pnl" =>
    pure (some <| unitR (set_reserved_pnl M e (← fnat a "idx") (← fnat a "reserved_pnl")))
  | "deposit_fee_credits" =>
    pure (some <| unitR (deposit_fee_credits M e (← fnat a "idx") (← fnat a "amount") (← fnat a "now_slot")))
  | "add_fee_credits" =>
    pure (some <| unitR (add_fee_credits M e (← fnat a "idx") (← fnat a "amount")))
  | "set_risk_reduction_threshold" =>
    pure (some <| okWith (set_risk_reduction_threshold e (← fnat a "new_threshold")) .null)
  | "close_account" =>
    pure (some <| ofResult (close_account M (Local.touch_account_full M) e (← fnat a "idx")
      (← fnat a "now_slot") (← fnat a "oracle_price")) fun (e, c) => (e, jsNat c))
  | "garbage_collect_dust" =>
    let (e, n) := garbage_collect_dust M e
    pure (some <| okWith e (jsNat n))
  | "update_warmup_slope" => pure (some <| unitR (Local.update_warmup_slope M e (← fnat a "idx")))
  | "touch_account" => pure (some <| unitR (Local.touch_account M e (← fnat a "idx")))
  | "settle_mark_to_oracle" =>
    pure (some <| unitR (Local.settle_mark_to_oracle M e (← fnat a "idx") (← fnat a "oracle_price")))
  | "touch_account_full" =>
    pure (some <| unitR (Local.touch_account_full M e (← fnat a "idx") (← fnat a "now_slot")
      (← fnat a "oracle_price")))
  | "deposit" =>
    pure (some <| unitR (deposit M e (← fnat a "idx") (← fnat a "amount") (← fnat a "now_slot")))
  | "withdraw" =>
    pure (some <| unitR (withdraw M e (← fnat a "idx") (← fnat a "amount") (← fnat a "now_slot")
      (← fnat a "oracle_price")))
  | "execute_trade" =>
    let m ← scriptedMatcher (← jget a "fill")
    pure (some <| unitR (execute_trade M m e (← fnat a "lp_idx") (← fnat a "user_idx")
      (← fnat a "now_slot") (← fnat a "oracle_price") (← fint a "size")))
  | "settle_loss_only" => pure (some <| unitR (settle_loss_only M e (← fnat a "idx")))
  | "settle_warmup_to_capital" => pure (some <| unitR (settle_warmup_to_capital M e (← fnat a "idx")))
  | "top_up_insurance_fund" =>
    pure (some <| ofResult (top_up_insurance_fund e (← fnat a "amount")) fun (e, b) => (e, .bool b))
  | "advance_slot" => pure (some <| okWith (advance_slot e (← fnat a "slots")) .null)
  | _ => pure none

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

/-- A `view.*` reader on the current state: its outcome, or `none` if not wired
    (`withdrawable_pnl`, `compute_liquidation_close_amount` live in `wt/h`). -/
def applyView (M : Nat) (e : RiskEngine) (op : String) (a : Json) : D (Option Outcome) := do
  let ac (k : String) : D Account := do pure (acct e (← fnat a k))
  let unitOut (r : Result Unit) : Outcome :=
    match r with | .ok () => .ok .null | .error err => .err (errName err)
  match op with
  | "view.is_used" => pure (some (.ok (.bool (is_used M e (← fnat a "idx")))))
  | "view.haircut_ratio" =>
    let (n, d) := haircut_ratio e
    pure (some (.ok (.arr #[jsNat n, jsNat d])))
  | "view.effective_pos_pnl" => pure (some (.ok (jsNat (effective_pos_pnl e (← fint a "pnl")))))
  | "view.effective_equity" => pure (some (.ok (jsNat (effective_equity e (← ac "idx")))))
  | "view.account_equity" => pure (some (.ok (jsNat (account_equity (← ac "idx")))))
  | "view.account_equity_mtm_at_oracle" =>
    pure (some (.ok (jsNat (account_equity_mtm_at_oracle e (← ac "idx") (← fnat a "oracle_price")))))
  | "view.is_above_margin_bps_mtm" =>
    pure (some (.ok (.bool (is_above_margin_bps_mtm e (← ac "idx") (← fnat a "oracle_price")
      (← fnat a "bps")))))
  | "view.is_above_maintenance_margin_mtm" =>
    pure (some (.ok (.bool (is_above_maintenance_margin_mtm e (← ac "idx") (← fnat a "oracle_price")))))
  | "view.require_fresh_crank" => pure (some (unitOut (Local.require_fresh_crank e (← fnat a "now_slot"))))
  | "view.require_recent_full_sweep" =>
    pure (some (unitOut (Local.require_recent_full_sweep e (← fnat a "now_slot"))))
  | "view.risk_reduction_threshold" => pure (some (.ok (jsNat (risk_reduction_threshold e))))
  | "view.check_conservation" =>
    pure (some (.ok (.bool (check_conservation M e (← fnat a "oracle_price")))))
  | _ => pure none

end ColadaEngine.DiffPercolator
