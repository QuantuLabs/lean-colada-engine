/-
  Vector files of the pure readers of `colada.rs` (`percolator.RiskEngine.*`,
  `percolator.Account.*`, `percolator.AccountKind.*`): `self` lists only the fields the reader
  reads, by Rust path; every other field is irrelevant and is left at zero.
-/
import ColadaEngine.DiffPercolator.Ops
import ColadaEngine.DiffPercolator.ReaderInput

namespace ColadaEngine.DiffPercolator

open Lean ColadaEngine.Percolator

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

/-- The reader evaluator for a vector file name. -/
def readerEvaluator : String → Option (Json → D (Option (Outcome × Outcome))) :=
  readerFileEvaluator evalReader

end ColadaEngine.DiffPercolator
