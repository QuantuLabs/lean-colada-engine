/-
  LEAN-FQ: `keeper_crank` keeps `CanonInv`, from the contracts of the steps a visit runs.
-/
import ColadaEngine.Percolator.Proofs.CrankCanon5

namespace ColadaEngine.Percolator.FQ
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal

/-- **A successful crank leaves the engine canonical**, for every `MAX_ACCOUNTS` (a power of two
    up to `u16::MAX`), state, caller, slot, oracle price and funding rate. Every account's money
    is accounted for in the totals after the crank whenever it was before, provided the room
    predicate `CrankRoom` holds on the input, the sweep does not complete in this call, and each
    step a visit runs keeps `CanonInv ∧ CrankRoom` (`VI`) for every slot: the settlement prefix
    (`hpre`), the liquidation (`hliq`), and the dust and force-realize closes (`htl`, `htf`,
    `hclose`), each on every exit that does not panic. The prologue, the caller's fee, the visit's
    best-effort fee, the counters, the cursors and the dust collection are proven, not assumed. -/
theorem keeper_crank_canon_steps {M caller now o : Nat} {rate : Int} {ap : Bool}
    (hpow : ∃ k, M = 2 ^ k) (hM16 : M ≤ U16_MAX)
    (hpre : ∀ idx E1 E2, VI M E1 → (E2 = E1 ∨ touch_account M E1 idx = .ok E2) →
      VI M (KeeperLocal.settle_warmup_to_capital_for_crank M E2 idx))
    (hliq : ∀ idx E, VI M E → NPS (liquidate_at_oracle M idx now o) E (VI M))
    (htl : ∀ idx E, VI M E → NPS (KeeperLocal.touch_account_for_liquidation M idx now o) E (VI M))
    (htf : ∀ idx E, VI M E → NPS (KeeperLocal.touch_account_for_force_realize M idx now o) E (VI M))
    (hclose : ∀ idx E, VI M E → NPS (oracle_close_position_core M idx o) E (VI M))
    {E E' : RiskEngine} {out : CrankOutcome} (hinv : CanonInv M E) (hR : CrankRoom M E)
    (h : (keeper_crank M caller now o rate ap).exec E = (.ok out, E'))
    (hsw : out.sweep_complete = false) : CanonInv M E' :=
  keeper_crank_canon_room hpow hM16
    (fun _ idx _ _ he hr =>
      crank_visit_VI (hpre idx) (hliq idx) (htl idx) (htf idx) (hclose idx) ⟨he, hr⟩)
    hinv hR h hsw

end ColadaEngine.Percolator.FQ
