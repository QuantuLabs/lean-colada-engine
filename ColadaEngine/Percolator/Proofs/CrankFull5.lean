/-
  LEAN-FQ2: `keeper_crank` keeps `CanonInv` from a starting budget, with the liquidation and close
  calls (`CloseSteps`) as the only hypothesis about the visit. The crank's invariant reads the
  global funding index, which the prologue's accrual moves, so the composition is restated with
  one predicate before the accrual (`R0`) and one after it (`R`).
-/
import ColadaEngine.Percolator.Proofs.CrankFull4

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ2
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.FQ

/-- `Same`, and the global funding index is unchanged. -/
def SameF (e e' : RiskEngine) : Prop := Same e e' ∧ e'.funding_index_qpb_e6 = e.funding_index_qpb_e6

/-- `SameF`, and the accrual's inputs (last funding slot, stored rate) are unchanged. -/
def Same0 (e e' : RiskEngine) : Prop :=
  SameF e e' ∧ e'.last_funding_slot = e.last_funding_slot ∧
    e'.funding_rate_bps_per_slot_last = e.funding_rate_bps_per_slot_last

theorem crankI_slot {M now : Nat} {R0 : RiskEngine → Prop} (hR0s : ∀ e e', R0 e → Same0 e e' → R0 e')
    {e e1 : RiskEngine} (hI : CrankI M R0 e)
    (h1 : KeeperLocal.set_current_slot_monotonic e now = .ok e1) : CrankI M R0 e1 := by
  rw [keeper_set_current_slot_monotonic_copy_eq] at h1
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  · cases h1
    have hs : Same0 e { e with current_slot := now } :=
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩,
        rfl, rfl⟩
    exact ⟨canon_same hI.1 hs.1.1, hR0s _ _ hI.2 hs⟩

theorem crankI_acc {M now o : Nat} {R0 R : RiskEngine → Prop}
    (hacc : ∀ e e1, CanonInv M e → R0 e → accrue_funding e now o = .ok e1 → R e1)
    {e e1 : RiskEngine} (hI : CrankI M R0 e) (h1 : accrue_funding e now o = .ok e1) :
    CrankI M R e1 :=
  ⟨canon_same hI.1 (accrue_same h1), hacc _ _ hI.1 hI.2 h1⟩

theorem crankI_rate {M : Nat} {r : Int} {R : RiskEngine → Prop}
    (hRs : ∀ e e', R e → SameF e e' → R e') {e e1 : RiskEngine} (hI : CrankI M R e)
    (h1 : set_funding_rate_for_next_interval e r = .ok e1) : CrankI M R e1 := by
  unfold set_funding_rate_for_next_interval at h1
  split at h1
  · cases h1
  · cases h1
    have hs : SameF e { e with funding_rate_bps_per_slot_last := r } :=
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    exact ⟨canon_same hI.1 hs.1, hRs _ _ hI.2 hs⟩

theorem OkR_set_bind_P {β : Type} {P : RiskEngine → Prop} {x E : RiskEngine} {f : PUnit → EngM β}
    {Q : β → RiskEngine → Prop} (hP : P E → P x) (hI : P E) (h : P x → OkR (f ()) x Q) :
    OkR (set x >>= f) E Q :=
  OkR_set_bind _ _ _ _ (h (hP hI))

set_option hygiene false in
macro "kq2_step" : tactic => `(tactic| first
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
       refine OkR_get_bind _ _ _ ?_
       exact OkR_pure _ _ _ (fun hf => by rw [hsw] at hf; cases hf)
     · refine OkR_bind _ _ _ _ (fun n E7 h7 => ?_)
       have hE7 := gc_canon hcur hpow hM16 hPc n E7 h7
       refine OkR_get_bind _ _ _ ?_
       exact OkR_pure _ _ _ (fun _ => hE7)))

/-- `keeper_crank` keeps `CanonInv` on every successful run whose sweep does not complete in the
    call, given a predicate `R0` on the engine before the accrual and `R` after it: `R0` is kept by
    the slot update and the sweep start (`hR0s`), the accrual takes `R0` to `R` (`hacc`), `R` is
    kept by the rate store and the crank slot (`hRs`), by the maintenance fee (`hRfee`), bounds
    `pnl_pos_tot` by `u128::MAX` with `CanonInv` (`hRP`), and every visit keeps `CanonInv ∧ R`
    (`hvisit`). Hypotheses `hpow`, `hM16`: `MAX_ACCOUNTS` is a power of two at most `u16::MAX`
    (`colada.rs:41`). -/
theorem keeper_crank_canon2 {M caller now o : Nat} {rate : Int} {ap : Bool} (R0 R : RiskEngine → Prop)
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
    OkR (keeper_crank M caller now o rate ap) E
      (fun out E' => out.sweep_complete = false → CanonInv M E') := by
  have hI0 : CrankI M R0 E := ⟨hinv, hR0⟩
  have hMk : MaxAccountsOk M := by
    obtain ⟨k, hk⟩ := hpow; exact ⟨k, hk, by unfold U16_MAX at hM16; omega⟩
  unfold keeper_crank
  simp only
  repeat' kq2_step

end ColadaEngine.Percolator.FQ2
