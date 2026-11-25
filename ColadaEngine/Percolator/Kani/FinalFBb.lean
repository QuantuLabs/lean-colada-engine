/-
  `percolator/tests/kani.rs` harness 60 (`proof_lq3a_profit_routes_through_adl`, kani.rs:2967):
  the open-interest, dust and primary-conservation assertions together, for every engine state.
-/
import ColadaEngine.Percolator.Kani.FinalFB
import ColadaEngine.Percolator.Kani.Part2Q4

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFB

/-- **Harness 60**, open interest, dust and primary conservation: on every `Ok(true)`
    liquidation, open interest strictly decreases, the position left is zero or at least
    `min_liquidation_abs`, the vault is unchanged and still covers `c_tot + insurance` — the
    liquidation neither creates money nor leaves an untradeable dust position. Preconditions (the
    harness asserts `check_conservation` before the call, which implies them; `RiskEngine.WF` is
    the engine's field typing): `RiskEngine.WF M e`, `idx < M`, `c_tot + insurance ≤ vault`, the
    account's capital is part of `c_tot` and its positive PnL part of `pnl_pos_tot`. -/
theorem kani60_liquidation_oi_dust_conservation (M idx now o : Nat) (e e' : RiskEngine)
    (hwf : RiskEngine.WF M e) (hi : idx < M) (hc : Cons e)
    (hcap : (acct e idx).capital ≤ e.c_tot)
    (hppt : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot)
    (h : (liquidate_at_oracle M idx now o).exec e = (.ok true, e')) :
    e'.total_open_interest < e.total_open_interest ∧
    ((acct e' idx).position_size = 0 ∨
      e'.params.min_liquidation_abs ≤ (acct e' idx).position_size.natAbs) ∧
    Cons e' ∧ e'.vault = e.vault :=
  ⟨liquidate_at_oracle_oi_decreases M idx now o e e' h,
   KaniQ5.liquidate_at_oracle_no_dust M idx now o e e' h,
   kani59_liquidation_conservation M idx now o e hwf hi hc hcap hppt _ _ h⟩

end KaniFB

end ColadaEngine.Percolator
