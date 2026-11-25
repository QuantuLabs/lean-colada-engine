/-
  The crank's no-saturation and reserve predicate `CrankRoom`, stated once, and the obligations
  `keeper_crank_canon` places on it, discharged: it reads only fields the prologue does not
  write, the caller's best-effort fee keeps it, and it bounds `pnl_pos_tot` by `u128::MAX`.
-/
import ColadaEngine.Percolator.Proofs.CrankCanon3

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal

/-- **The crank's no-saturation and reserve predicate.** The positive-PnL total has room
    (`FS.PnlPosRoom`: `pnl_pos_tot ≤ 2^127`, so that `set_pnl`'s saturating add before its
    subtraction, `colada.rs:894–898`, is exact) and no used account holds a reserve
    (`reserved_pnl = 0`; only `set_reserved_pnl`, `colada.rs:1407`, writes a nonzero reserve, and
    no step of the crank calls it). The zero reserve discharges `FS.ReserveOk` for every PnL a
    settlement writes. -/
def CrankRoom (M : Nat) (e : RiskEngine) : Prop :=
  FS.PnlPosRoom e ∧ ∀ i, is_used M e i = true → (acct e i).reserved_pnl = 0

/-- `CrankRoom` reads only the accounts, the bitmap and `pnl_pos_tot`: the prologue's writes
    (clock, sweep start, funding index and rate, crank slot) keep it. -/
theorem crankRoom_same {M : Nat} {e e' : RiskEngine} (h : CrankRoom M e) (hs : Same e e') :
    CrankRoom M e' := by
  obtain ⟨hA, hU, -, -, -, hP, -⟩ := hs
  refine ⟨by unfold FS.PnlPosRoom at *; rw [hP]; exact h.1, fun i hi => ?_⟩
  rw [is_used_congr hU] at hi
  have : acct e' i = acct e i := by unfold acct; rw [hA]
  rw [this]; exact h.2 i hi

/-- The caller's best-effort fee (`settle_maintenance_fee_best_effort_for_crank`,
    `colada.rs:1257`) keeps `CrankRoom`: it moves capital to the insurance fund and never writes
    a PnL, a reserve or the bitmap. -/
theorem crankRoom_fee {M i now p : Nat} {e e' : RiskEngine} (hinv : CanonInv M e)
    (h : CrankRoom M e) (hu : is_used M e i = true)
    (hf : Percolator.settle_maintenance_fee_best_effort_for_crank M e i now = .ok (e', p)) :
    CrankRoom M e' := by
  obtain ⟨-, -, -, hres⟩ := FS.fee_best_effort_canonBut (FS.canonBut_of_canon hinv hu) hu hf
  have hfr : e'.used = e.used ∧ e'.pnl_pos_tot = e.pnl_pos_tot ∧
      ∀ j, j ≠ i → acct e' j = acct e j := by
    unfold Percolator.settle_maintenance_fee_best_effort_for_crank at hf
    split at hf
    · cases hf
    dsimp only at hf
    split at hf
    · cases hf; exact ⟨rfl, rfl, fun _ _ => rfl⟩
    · injection hf with hf
      have h1 := congrArg Prod.fst hf
      simp only at h1
      rw [← h1]
      exact charge_maintenance_fee_frame _ _ _ _
  obtain ⟨hU, hP, hA⟩ := hfr
  refine ⟨by unfold FS.PnlPosRoom at *; rw [hP]; exact h.1, fun j hj => ?_⟩
  rw [is_used_congr hU] at hj
  by_cases hji : j = i
  · subst hji; rw [hres]; exact h.2 j hj
  · rw [hA j hji]; exact h.2 j hj

theorem crankRoom_P {M : Nat} {e : RiskEngine} (h : CrankRoom M e) : e.pnl_pos_tot ≤ U128_MAX := by
  have := h.1; unfold FS.PnlPosRoom at this; unfold U128_MAX; omega

/-- **`keeper_crank` keeps the canonical invariant with the crank's room predicate.** For every
    `MAX_ACCOUNTS` (a power of two at most `u16::MAX`), caller, slot, oracle and rate: from a state
    satisfying `CanonInv` and `CrankRoom`, every successful `keeper_crank` whose sweep does not
    complete in this call ends in a state satisfying `CanonInv`, provided each visit of an
    occupied slot that succeeds keeps `CanonInv ∧ CrankRoom` (`hvisit`). The prologue, the
    caller's fee, the loop, the cursor write and the dust collection need nothing more. -/
theorem keeper_crank_canon_room {M caller now o : Nat} {rate : Int} {ap : Bool}
    (hpow : ∃ k, M = 2 ^ k) (hM16 : M ≤ U16_MAX)
    (hvisit : ∀ fra idx s e, CanonInv M e → CrankRoom M e →
      OkS (crank_visit M idx now o fra s) e (fun e' => CanonInv M e' ∧ CrankRoom M e'))
    {E E' : RiskEngine} {out : CrankOutcome} (hinv : CanonInv M E) (hR : CrankRoom M E)
    (h : (keeper_crank M caller now o rate ap).exec E = (.ok out, E'))
    (hsw : out.sweep_complete = false) : CanonInv M E' :=
  keeper_crank_canon (CrankRoom M) hpow hM16 (fun _ _ h1 h2 => crankRoom_same h1 h2)
    (fun _ _ _ _ h1 h2 h3 h4 => crankRoom_fee h1 h2 h3 h4) (fun _ h1 => crankRoom_P h1) hvisit
    hinv hR out E' h hsw

end ColadaEngine.Percolator.FQ
