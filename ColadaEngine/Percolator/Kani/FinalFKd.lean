/-
  Kani harness 72 `crank_bounds_respected` (kani.rs:3614), every assertion.
-/
import ColadaEngine.Percolator.Kani.FinalFKc
import ColadaEngine.Percolator.Kani.FinalFK
import ColadaEngine.Percolator.Kani.Part2Q5b

namespace ColadaEngine.Percolator.Kani.FinalFK
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal
set_option autoImplicit false

/-- **Harness 72, every assertion.** On a well-formed engine whose crank cursor and sweep start
    are slots, the keeper crank succeeds (`keeper_crank_is_ok`), reports at most 120
    liquidations and at most 32 freed dust slots, moves the cursor or completes a sweep, reports
    the stored cursor, and, on a slab of at most 256 slots (the harness's `MAX_ACCOUNTS = 4`),
    completes a sweep stamped at the current slot. Hypotheses: those of `keeper_crank_is_ok`
    (the harness's fresh engine: `RiskEngine::new(test_params())`, one user, `0 < now < 10_000`,
    oracle 10^6, rate 0), plus `hS` the sweep start is a slot (`RiskEngine::new` sets 0) and
    `hM256` the slab size of the Kani build. -/
theorem kani72_crank_bounds (M caller now o : Nat) (rate : Int) (ap : Bool) (hMk : MaxAccountsOk M)
    (hM256 : M ≤ ACCOUNTS_PER_CRANK)
    (e : RiskEngine) (h : RiskEngine.WF M e) (hcur : e.crank_cursor < M) (hS : e.sweep_start_idx < M)
    (hb : e.params.liquidation_fee_bps ≤ 10000) (hn : InU 64 now) (hr : InI 64 rate)
    (ho : ¬(o = 0 ∨ o > MAX_ORACLE_PRICE))
    (hcs : e.current_slot ≤ now) (hlf : e.last_funding_slot ≤ now)
    (hr0 : e.funding_rate_bps_per_slot_last = 0)
    (hrate : i64_unsigned_abs rate ≤ KeeperLocal.effective_max_funding_rate_bps_per_slot e) :
    ∃ out e', (keeper_crank M caller now o rate ap).exec e = (.ok out, e') ∧
      out.num_liquidations ≤ LIQ_BUDGET_PER_CRANK ∧ out.num_gc_closed ≤ GC_CLOSE_BUDGET ∧
      (e'.crank_cursor ≠ e.crank_cursor ∨ out.sweep_complete = true) ∧
      out.last_cursor = e'.crank_cursor ∧ out.sweep_complete = true ∧
      e'.last_full_sweep_completed_slot = now := by
  cases hx : (keeper_crank M caller now o rate ap).exec e with
  | mk r e' =>
    obtain ⟨out, rfl, -, -⟩ := keeper_crank_is_ok M caller now o rate ap hMk e h hcur hb hn hr ho
      hcs hlf hr0 hrate r e' hx
    have hp := KaniFK.keeper_crank_progress M caller now o rate ap hMk e hcur hS out e' hx
    have hsc := hp.2 hM256
    exact ⟨out, e', rfl, keeper_crank_liq_budget M caller now o rate ap e out e' hx,
      keeper_crank_gc_budget M caller now o rate ap e out e' hx, hp.1,
      KaniQ5.keeper_crank_last_cursor M caller now o rate ap e e' out hx, hsc,
      KaniQ5.keeper_crank_sweep_stamp M caller now o rate ap e e' out hx hsc⟩

end ColadaEngine.Percolator.Kani.FinalFK
