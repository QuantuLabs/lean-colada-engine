/-
  Fund.9, Fund.10 and Crank.3 of `percolator/spec.md` on the executable `keeper_crank`
  (`Percolator/Crank.lean`, `colada.rs:1703`), from the funding frame of
  `SpecMapSB2xA.lean`. The clause map is `docs/SPEC_MAP_SB.md`.
-/
import ColadaEngine.Percolator.Proofs.SpecMapSB2xA
import ColadaEngine.Percolator.Proofs.CrankCanon5

namespace ColadaEngine.Percolator.SB2x
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.FQ
set_option autoImplicit false

/-- An `AllPost` statement covers the successful runs. -/
theorem allpost_okS {α : Type} (m : EngM α) (E : RiskEngine) (Q : RiskEngine → Prop) (h : AllPost m E Q) :
    OkS m E Q := fun a E' hx => h _ _ hx

/-- **Fund.9, Fund.10, Crank.3.** Whatever the caller, slot, oracle and new rate, every
    successful `keeper_crank` (`colada.rs:1703`) leaves the global funding index and its slot
    exactly where `accrue_funding` (`colada.rs:2400`) puts them from the input state, which
    charges the elapsed interval at the rate stored BEFORE the call
    (`funding_rate_bps_per_slot_last`), and leaves the caller's rate stored for the next
    interval. Nothing after the accrual (rate store, caller fee, visits, liquidations, closes,
    dust collection) moves the index, so every account settled during the crank pays or receives
    funding at the old rate; a keeper cannot apply a new rate retroactively. No hypothesis. -/
theorem keeper_crank_funding (M caller now o : Nat) (rate : Int) (ap : Bool) (E : RiskEngine) :
    OkS (keeper_crank M caller now o rate ap) E (fun E' => ∃ E1, accrue_funding E now o = .ok E1 ∧
      E'.funding_index_qpb_e6 = E1.funding_index_qpb_e6 ∧ E'.last_funding_slot = E1.last_funding_slot ∧
      E'.funding_rate_bps_per_slot_last = rate) := by
  unfold keeper_crank
  dsimp only
  refine OkS_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · intro a E' hx; rw [exec_bind] at hx; cases hx
  refine OkS_bind _ _ _ _ ?_
  intro _ E1 h1
  have k1 := f_set_slot _ _ _ (liftStep_exec_ok _ _ _ _ h1)
  have p1 : E1.params = E.params := by
    have := liftStep_exec_ok _ _ _ _ h1
    unfold KeeperLocal.set_current_slot_monotonic at this; split at this
    · cases this
    · cases this; rfl
  refine OkS_get_bind _ _ _ ?_
  refine OkS_ite _ _ _ _ _ (fun _ => OkS_bind _ _ _ _ (fun _ E1b h1b => ?_)) (fun _ => ?_)
  all_goals try (rw [exec_set] at h1b; cases h1b)
  all_goals
    refine OkS_bind _ _ _ _ ?_
    intro _ E2 h2
    have a2 := liftStep_exec_ok _ _ _ _ h2
    refine OkS_bind _ _ _ _ ?_
    intro _ E3 h3
    have a3 := liftStep_exec_ok _ _ _ _ h3
    have hfr : FR E3 = (rate, E2.funding_index_qpb_e6, E2.last_funding_slot) := by
      unfold set_funding_rate_for_next_interval at a3; split at a3
      · cases a3
      · cases a3; rfl
    have hacc : (accrue_funding E now o).map FR = Except.ok (FR E2) := by
      rw [← (show Except.map FR (Except.ok E2) = Except.ok (FR E2) from rfl), ← a2]
      exact accrue_FR E _ (by exact k1.symm) (by exact p1.symm) now o
    refine allpost_okS _ _ _ (AllPost_weaken _ _ (fun e' => FR e' = FR E3) _ ?_ ?_)
    · generalize hV : FR E3 = V
      repeat' kf_step
    · intro e' he'
      cases hE : accrue_funding E now o with
      | error err => rw [hE] at hacc; cases hacc
      | ok Ea =>
        rw [hE] at hacc
        simp only [Except.map, Except.ok.injEq, FR, Prod.mk.injEq] at hacc
        refine ⟨Ea, rfl, ?_⟩
        rw [hfr] at he'
        simp only [FR, Prod.mk.injEq] at he'
        exact ⟨he'.2.1.trans hacc.2.1.symm, he'.2.2.trans hacc.2.2.symm, he'.1⟩

/-- **Crank.3, "for the next interval only".** Two successful cranks from the same state that
    differ only in the new rate leave the same global funding index and accrual slot: the rate a
    keeper passes changes no account's funding for the interval that just ended. No
    hypothesis. -/
theorem keeper_crank_rate_next_interval_only {M caller now o : Nat} {r1 r2 : Int} {ap : Bool}
    {E E1 E2 : RiskEngine} {out1 out2 : CrankOutcome}
    (h1 : (keeper_crank M caller now o r1 ap).exec E = (.ok out1, E1))
    (h2 : (keeper_crank M caller now o r2 ap).exec E = (.ok out2, E2)) :
    E1.funding_index_qpb_e6 = E2.funding_index_qpb_e6 ∧ E1.last_funding_slot = E2.last_funding_slot ∧
      E1.funding_rate_bps_per_slot_last = r1 ∧ E2.funding_rate_bps_per_slot_last = r2 := by
  obtain ⟨A1, hA1, f1, l1, q1⟩ := keeper_crank_funding M caller now o r1 ap E _ _ h1
  obtain ⟨A2, hA2, f2, l2, q2⟩ := keeper_crank_funding M caller now o r2 ap E _ _ h2
  rw [hA1] at hA2; cases hA2
  exact ⟨f1.trans f2.symm, l1.trans l2.symm, q1, q2⟩

end ColadaEngine.Percolator.SB2x
