/-
  LEAN-FQ2: `keeper_crank` from a starting budget, both outcomes of the sweep: when the sweep does
  not complete, `CanonInv`; when it completes, `lp_max_abs = lp_max_abs_sweep` (the value the
  completion step writes) and every other clause of `CanonInv` (`CanonInvLpFree`).
-/
import ColadaEngine.Percolator.Proofs.CrankFull7

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ2
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.FQ

/-- **Every clause of `CanonInv` except the LP maximum** (`∀ used LP i, |position i| ≤ lp_max_abs`,
    the only clause that reads `lp_max_abs`): the invariant holds once `lp_max_abs` is given some
    value. -/
def CanonInvLpFree (M : Nat) (e : RiskEngine) : Prop := ∃ L, CanonInv M { e with lp_max_abs := L }

/-- What the crank guarantees on its final state, by the outcome of the sweep. -/
def CrankPost (M : Nat) (out : CrankOutcome) (E' : RiskEngine) : Prop :=
  (out.sweep_complete = false → CanonInv M E') ∧
    (out.sweep_complete = true → E'.lp_max_abs = E'.lp_max_abs_sweep ∧ CanonInvLpFree M E')

theorem OkR_tail_post {M : Nat} {sc : Bool} {E7 : RiskEngine} (f : RiskEngine → CrankOutcome)
    (hf : ∀ e, (f e).sweep_complete = sc)
    (h1 : sc = false → CanonInv M E7)
    (h2 : sc = true → E7.lp_max_abs = E7.lp_max_abs_sweep ∧ CanonInvLpFree M E7) :
    OkR (get >>= fun e => pure (f e)) E7 (CrankPost M) := by
  refine OkR_get_bind _ _ _ ?_
  refine OkR_pure _ _ _ ?_
  exact ⟨fun h => h1 (by rw [← hf E7]; exact h), fun h => h2 (by rw [← hf E7]; exact h)⟩

set_option hygiene false in
macro "kq3_step" : tactic => `(tactic| first
  | (with_reducible refine OkR_throw_bind _ _ _ _)
  | (with_reducible refine OkR_ite _ _ _ _ _ (fun hcnd => ?_) (fun hcnd => ?_))
  | (with_reducible refine OkR_get_bind _ _ _ ?_)
  | (with_reducible refine OkR_pure_bind _ _ _ _ ?_)
  | (with_reducible refine OkR_liftStep_bind _ _ _ _ (fun e1 h1 => ?_)
     first
      | have hI1 : CrankI M R0 e1 := crankI_slot hR0s (by assumption) h1
      | have hI1 : CrankI M R e1 := crankI_acc hacc (by assumption) h1
      | have hI1 : CrankI M R e1 := crankI_rate hRs (by assumption) h1)
  | (refine OkR_set_bind_P (P := CrankI M R)
       (fun hI => ⟨canon_same hI.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl⟩, hRs _ _ hI.2 ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩⟩) (by assumption) (fun hI1 => ?_))
  | (refine OkR_set_bind_P (P := CrankI M R0)
       (fun hI => ⟨canon_same hI.1 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl⟩, hR0s _ _ hI.2 ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl⟩⟩) (by assumption) (fun hI1 => ?_))
  | (with_reducible refine OkR_fee_bind_I (hRfee caller) (by assumption) (by simpa [keeper_is_used_copy_eq] using hcnd.2) (fun r E1 hI1 => ?_))
  | (show OkR (crank_loop _ _ _ _ _ _ >>= _) _ _
     refine OkR_bind _ _ _ _ (fun s Es hs => ?_)
     have hIs : CrankI M R Es := crank_loop_keeps M now o _ (CrankI M R)
       (fun idx s E hE => hvisit _ idx s E hE.1 hE.2) M _ _ (by assumption) s Es hs
     have hc := crank_loop_sweep_idx_lt _ _ _ _ hMk _ _ _ _ rfl rfl hs
     refine OkR_modify_bind _ _ _ _ ?_
     have hcur := cursor_canon hIs.1 hc
     have hPc : ({ Es with crank_cursor := usize_as_u16 s.idx } : RiskEngine).pnl_pos_tot ≤ U128_MAX :=
       hRP Es hIs.1 hIs.2
     refine OkR_ite _ _ _ _ _ (fun hsw => ?_) (fun hsw => ?_)
     · refine OkR_modify_bind _ _ _ _ ?_
       refine OkR_bind _ _ _ _ (fun n E7 h7 => ?_)
       have hpost := sweep_done_post hcur hpow hM16 hPc rfl h7
       exact OkR_tail_post _ (fun _ => rfl) (fun hf => absurd (hsw.symm.trans (show s.sweep_complete = false from hf)) (by decide))
         (fun _ => And.intro hpost.1 (Exists.intro _ hpost.2))
     · refine OkR_bind _ _ _ _ (fun n E7 h7 => ?_)
       have hE7 := gc_canon hcur hpow hM16 hPc n E7 h7
       exact OkR_tail_post _ (fun _ => rfl) (fun _ => hE7) (fun ht => absurd (show s.sweep_complete = true from ht) hsw)))

/-- `keeper_crank`, both outcomes of the sweep, under the hypotheses of `keeper_crank_canon2`. -/
theorem keeper_crank_post {M caller now o : Nat} {rate : Int} {ap : Bool} (R0 R : RiskEngine → Prop)
    (hpow : ∃ k, M = 2 ^ k) (hM16 : M ≤ U16_MAX)
    (hR0s : ∀ e e', R0 e → Same0 e e' → R0 e')
    (hacc : ∀ e e1, CanonInv M e → R0 e → accrue_funding e now o = .ok e1 → R e1)
    (hRs : ∀ e e', R e → SameF e e' → R e')
    (hRfee : ∀ i e e' p, CanonInv M e → R e → is_used M e i = true →
      Percolator.settle_maintenance_fee_best_effort_for_crank M e i now = .ok (e', p) → R e')
    (hRP : ∀ e, CanonInv M e → R e → e.pnl_pos_tot ≤ U128_MAX)
    (hvisit : ∀ fra idx s e, CanonInv M e → R e →
      OkS (crank_visit M idx now o fra s) e (fun e' => CanonInv M e' ∧ R e'))
    {E : RiskEngine} (hinv : CanonInv M E) (hR0 : R0 E) :
    OkR (keeper_crank M caller now o rate ap) E (CrankPost M) := by
  have hI0 : CrankI M R0 E := ⟨hinv, hR0⟩
  have hMk : MaxAccountsOk M := by
    obtain ⟨k, hk⟩ := hpow; exact ⟨k, hk, by unfold U16_MAX at hM16; omega⟩
  unfold keeper_crank
  simp only
  repeat' kq3_step

/-- **`keeper_crank` from a budget on the starting engine, both outcomes of the sweep**, for every
    `MAX_ACCOUNTS` (a power of two up to `u16::MAX`), state, caller, slot, oracle price and funding
    rate, with the liquidation and close calls (`CloseSteps`) as the only hypothesis about the
    visit: a successful crank whose sweep does not complete leaves `CanonInv`; one whose sweep
    completes leaves `lp_max_abs` equal to the sweep accumulator `lp_max_abs_sweep`
    (`colada.rs:1875`) and every other clause of `CanonInv` (`CanonInvLpFree`). -/
theorem keeper_crank_budget_post {M B caller now o : Nat} {rate : Int} {ap : Bool}
    (hpow : ∃ k, M = 2 ^ k) (hM16 : M ≤ U16_MAX) (hcs : CloseSteps M B now o)
    {E : RiskEngine} (hinv : CanonInv M E) (hst : StartBudget M B o now E) :
    OkR (keeper_crank M caller now o rate ap) E (CrankPost M) :=
  keeper_crank_post (StartBudget M B o now) (CrankBudget M B o) hpow hM16
    (fun _ _ h hs => startBudget_same0 h hs)
    (fun _ _ _ h ha => accrue_budget h ha)
    (fun _ _ h hs => crankBudget_sameF h hs)
    (fun _ _ _ _ hc hr hu hf => budget_fee hc hr hu hf)
    (fun _ hc hr => by have := budget_room hc hr; unfold U128_MAX; omega)
    (fun _ _ _ _ hc hr => crank_visit_budget hcs ⟨hc, hr⟩)
    hinv hst

end ColadaEngine.Percolator.FQ2
