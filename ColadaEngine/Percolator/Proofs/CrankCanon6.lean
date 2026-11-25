/-
  LEAN-FQ: `keeper_crank` keeps `CanonInv`, from the contracts of the steps a visit runs.
-/
import ColadaEngine.Percolator.Proofs.CrankCanon5

namespace ColadaEngine.Percolator.FQ
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal

/-- **A successful crank leaves the engine canonical whenever its steps keep an invariant**, for
    every `MAX_ACCOUNTS` (a power of two up to `u16::MAX`), state, caller, slot, oracle price and
    funding rate, and every predicate `R` that ignores the fields the crank's bookkeeping writes
    (`hRs`), is kept by the maintenance fee (`hRfee`) and bounds `pnl_pos_tot` by `u128::MAX`
    (`hRP`): if the settlement prefix (`hpre`), the liquidation (`hliq`) and the dust and
    force-realize closes (`htl`, `htf`, `hclose`) keep `CanonInv ∧ R` for every slot — the last
    four on every exit that does not panic — then every successful crank whose sweep does not
    complete in the call leaves `CanonInv`. The prologue, both maintenance fees, the counters, the
    cursors, the LP sweep maximum and the dust collection are proven, not assumed. -/
theorem keeper_crank_canon_steps {M caller now o : Nat} {rate : Int} {ap : Bool}
    (R : RiskEngine → Prop) (hpow : ∃ k, M = 2 ^ k) (hM16 : M ≤ U16_MAX)
    (hRs : ∀ e e', R e → Same e e' → R e')
    (hRfee : ∀ i e e' p, CanonInv M e → R e → is_used M e i = true →
      Percolator.settle_maintenance_fee_best_effort_for_crank M e i now = .ok (e', p) → R e')
    (hRP : ∀ e, R e → e.pnl_pos_tot ≤ U128_MAX)
    (hpre : ∀ idx E1 E2, CrankI M R E1 → (E2 = E1 ∨ touch_account M E1 idx = .ok E2) →
      CrankI M R (KeeperLocal.settle_warmup_to_capital_for_crank M E2 idx))
    (hliq : ∀ idx E, CrankI M R E → NPS (liquidate_at_oracle M idx now o) E (CrankI M R))
    (htl : ∀ idx E, CrankI M R E →
      NPS (KeeperLocal.touch_account_for_liquidation M idx now o) E (CrankI M R))
    (htf : ∀ idx E, CrankI M R E →
      NPS (KeeperLocal.touch_account_for_force_realize M idx now o) E (CrankI M R))
    (hclose : ∀ idx E, CrankI M R E → NPS (oracle_close_position_core M idx o) E (CrankI M R))
    {E E' : RiskEngine} {out : CrankOutcome} (hinv : CanonInv M E) (hR : R E)
    (h : (keeper_crank M caller now o rate ap).exec E = (.ok out, E'))
    (hsw : out.sweep_complete = false) : CanonInv M E' :=
  keeper_crank_canon R hpow hM16 hRs hRfee hRP
    (fun _ idx _ e he hr => crank_visit_keeps (CrankI M R)
      (fun _ hE => NPS_fee_R R hRfee hE)
      (fun _ _ hE => crankI_same hRs hE
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (fun _ _ hE => crankI_same hRs hE
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (hpre idx) (hliq idx) (htl idx) (htf idx) (hclose idx) ⟨he, hr⟩)
    hinv hR out E' h hsw

end ColadaEngine.Percolator.FQ
