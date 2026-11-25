/-
  LEAN-FQ2: `keeper_crank` keeps `CanonInv` from a budget on the starting engine; the only
  hypothesis about the visit is `CloseSteps` (the liquidation and close calls).
-/
import ColadaEngine.Percolator.Proofs.CrankFull5

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ2
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.FQ

theorem startBudget_same0 {M B o now : Nat} {e e' : RiskEngine} (h : StartBudget M B o now e)
    (hs : Same0 e e') : StartBudget M B o now e' := by
  obtain ⟨⟨⟨hA, hU, -⟩, hF⟩, hL, hR⟩ := hs
  refine ⟨h.1, fun i hi => ?_⟩
  have hi' : is_used M e i = true := by rw [is_used_congr hU] at hi; exact hi
  have hai : acct e' i = acct e i := by unfold acct; rw [hA]
  have hm : accrualMax e' now o = accrualMax e now o := by unfold accrualMax; rw [hL, hR]
  rw [hai, hF, hm]; exact h.2 i hi'

theorem crankBudget_sameF {M B o : Nat} {e e' : RiskEngine} (h : CrankBudget M B o e)
    (hs : SameF e e') : CrankBudget M B o e' := by
  obtain ⟨⟨hA, hU, -⟩, hF⟩ := hs
  refine ⟨h.1, fun i hi => ?_⟩
  have hi' : is_used M e i = true := by rw [is_used_congr hU] at hi; exact hi
  have hai : acct e' i = acct e i := by unfold acct; rw [hA]
  rw [hai, hF]; exact h.2 i hi'

/-- **`keeper_crank` keeps the canonical invariant from a budget on the starting engine**, for
    every `MAX_ACCOUNTS` (a power of two up to `u16::MAX`), state, caller, slot, oracle price and
    funding rate: if every used account of the engine the caller passes in holds no reserved PnL,
    a position within `MAX_POSITION_ABS`, an entry within `MAX_ORACLE_PRICE`, and a PnL that, with
    all the funding and mark the call can add to it, stays within `B` where
    `(MAX_ACCOUNTS + 1) × B ≤ 2^127` (`StartBudget`), then every successful crank whose sweep does
    not complete in the call leaves the vault, the aggregates and every account consistent
    (`CanonInv`). Proven, not assumed: the prologue (clock, sweep start, funding accrual within
    `accrualMax`, next rate, crank slot), both maintenance fees, every visit's funding and warmup
    settlement (no saturation of `pnl_pos_tot` anywhere in the call), the counters, the cursors, the
    LP sweep maximum and the dust collection. Hypothesis: `CloseSteps` (the liquidation and close
    calls keep `CanonInv ∧ CrankBudget` on every non-panic exit). -/
theorem keeper_crank_canon_budget {M B caller now o : Nat} {rate : Int} {ap : Bool}
    (hpow : ∃ k, M = 2 ^ k) (hM16 : M ≤ U16_MAX) (hcs : CloseSteps M B now o)
    {E : RiskEngine} (hinv : CanonInv M E) (hst : StartBudget M B o now E) :
    OkR (keeper_crank M caller now o rate ap) E
      (fun out E' => out.sweep_complete = false → CanonInv M E') :=
  keeper_crank_canon2 (StartBudget M B o now) (CrankBudget M B o) hpow hM16
    (fun _ _ h hs => startBudget_same0 h hs)
    (fun _ _ _ h ha => accrue_budget h ha)
    (fun _ _ h hs => crankBudget_sameF h hs)
    (fun _ _ _ _ hc hr hu hf => budget_fee hc hr hu hf)
    (fun _ hc hr => by have := budget_room hc hr; unfold U128_MAX; omega)
    (fun _ _ _ _ hc hr => crank_visit_budget hcs ⟨hc, hr⟩)
    hinv hst

end ColadaEngine.Percolator.FQ2
