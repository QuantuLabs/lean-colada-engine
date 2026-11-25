/-
  Kani harnesses 44 `proof_keeper_crank_advances_slot_monotonically` (kani.rs:2285), 45
  `proof_keeper_crank_best_effort_settle` (kani.rs:2338) and 62
  `proof_keeper_crank_best_effort_liquidation` (kani.rs:3096): the crank's `result.is_ok()`.
  The error half is `keeper_crank_no_risk_error` (FinalFA3); the no-panic half is
  `keeper_crank_NP` (Proofs/CrankNP3).
-/
import ColadaEngine.Percolator.Proofs.CrankNP3
import ColadaEngine.Percolator.Kani.FinalFA3

namespace ColadaEngine.Percolator.Kani.FinalFK
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.CrankNP
set_option autoImplicit false

/-- **Harnesses 44, 45, 62, `result.is_ok()`.** On every engine in the harnesses' situation the
    permissionless keeper crank succeeds: it neither returns an `Err` nor panics, whatever the
    accounts hold (an undercollateralized caller, an underwater position to liquidate, dust),
    and it leaves a well-formed engine with unchanged parameters. No account can block it.
    Hypotheses, with where Rust guarantees each:
    `hMk` `MAX_ACCOUNTS` is a power of two at most `2^16` (the compile-time assertion,
    colada.rs:41); `h` every field within its Rust width (`RiskEngine.WF`, the types);
    `hcur` the crank cursor is a slot of the slab (`RiskEngine::new` sets 0, every later write is
    masked: `keeper_crank_cursor`); `hb` `liquidation_fee_bps ≤ 10_000` (`sanitize_params`,
    colada.rs:662; the harnesses' `test_params` use 50); `hn`, `hr` the slot is a `u64`, the rate
    an `i64` (argument types); `ho` a valid oracle (they pass 10^6); `hcs`, `hlf` the clock does
    not go back (the harnesses go forward); `hr0` no stored funding rate (`RiskEngine::new`);
    `hrate` the new rate within the cap (they pass 0). -/
theorem keeper_crank_is_ok (M caller now o : Nat) (rate : Int) (ap : Bool) (hMk : MaxAccountsOk M)
    (e : RiskEngine) (h : RiskEngine.WF M e) (hcur : e.crank_cursor < M)
    (hb : e.params.liquidation_fee_bps ≤ 10000) (hn : InU 64 now) (hr : InI 64 rate)
    (ho : ¬(o = 0 ∨ o > MAX_ORACLE_PRICE))
    (hcs : e.current_slot ≤ now) (hlf : e.last_funding_slot ≤ now)
    (hr0 : e.funding_rate_bps_per_slot_last = 0)
    (hrate : i64_unsigned_abs rate ≤ KeeperLocal.effective_max_funding_rate_bps_per_slot e) :
    ∀ r e', (keeper_crank M caller now o rate ap).exec e = (r, e') →
      ∃ out, r = .ok out ∧ RiskEngine.WF M e' ∧ e'.params = e.params := by
  intro r e' hx
  have hnp := keeper_crank_NP M caller now o rate ap hMk e h hcur hb hn hr r e' hx
  have hne := FinalFA3.keeper_crank_no_risk_error M caller now o rate ap e ho hcs hlf hr0 hrate
    h.2.2.2.2.1
  cases r with
  | ok out => exact ⟨out, rfl, hnp.2.2, hnp.2.1⟩
  | error f =>
    cases f with
    | err x => exact absurd hx (hne x e')
    | panic => exact absurd rfl hnp.1

end ColadaEngine.Percolator.Kani.FinalFK
