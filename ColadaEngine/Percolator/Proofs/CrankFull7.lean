/-
  LEAN-FQ2: the dust collection (`garbage_collect_dust`, `colada.rs:1568`) neither reads nor
  writes `lp_max_abs` or `lp_max_abs_sweep`: it commutes with a write of both fields. At sweep
  completion this gives every clause of `CanonInv` except the LP maximum.
-/
import ColadaEngine.Percolator.Proofs.CrankFull6

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ2
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.FQ

/-- The engine with `lp_max_abs := L` and `lp_max_abs_sweep := S`. -/
def setLp (L S : Nat) (e : RiskEngine) : RiskEngine := { e with lp_max_abs := L, lp_max_abs_sweep := S }

theorem acct_setLp (L S : Nat) (e : RiskEngine) (i : Nat) : acct (setLp L S e) i = acct e i := rfl
theorem setAcct_setLp (L S : Nat) (e : RiskEngine) (i : Nat) (a : Account) :
    setAcct (setLp L S e) i a = setLp L S (setAcct e i a) := rfl
theorem set_capital_setLp (L S : Nat) (e : RiskEngine) (i c : Nat) :
    set_capital (setLp L S e) i c = setLp L S (set_capital e i c) := rfl
theorem set_pnl_setLp (L S : Nat) (e : RiskEngine) (i : Nat) (p : Int) :
    set_pnl (setLp L S e) i p = setLp L S (set_pnl e i p) := rfl
theorem ins_setLp (L S : Nat) (e : RiskEngine) : (setLp L S e).insurance_fund = e.insurance_fund := rfl
theorem params_setLp (L S : Nat) (e : RiskEngine) : (setLp L S e).params = e.params := rfl
theorem fi_setLp (L S : Nat) (e : RiskEngine) :
    (setLp L S e).funding_index_qpb_e6 = e.funding_index_qpb_e6 := rfl

theorem charge_lp (e : RiskEngine) (idx now dt L S : Nat) :
    charge_maintenance_fee (setLp L S e) idx now dt =
      (setLp L S (charge_maintenance_fee e idx now dt).1, (charge_maintenance_fee e idx now dt).2) := by
  simp only [charge_maintenance_fee, acct_setLp, setAcct_setLp, set_capital_setLp, ins_setLp,
    params_setLp]
  split <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> rfl

theorem snap_lp (e : RiskEngine) (idx L S : Nat) :
    gc_snap_and_writeoff (setLp L S e) idx = setLp L S (gc_snap_and_writeoff e idx) := by
  unfold gc_snap_and_writeoff
  simp only [acct_setLp, fi_setLp]
  by_cases h1 : (acct e idx).funding_index = e.funding_index_qpb_e6
  · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, acct_setLp, set_pnl_setLp]
    rw [apply_ite (setLp L S)]
  · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte, setAcct_setLp, acct_setLp, set_pnl_setLp]
    rw [apply_ite (setLp L S)]

theorem fee_lp (M : Nat) (e : RiskEngine) (idx now L S : Nat) :
    swallowState (settle_maintenance_fee_best_effort_for_crank M (setLp L S e) idx now) (setLp L S e) =
      setLp L S (swallowState (settle_maintenance_fee_best_effort_for_crank M e idx now) e) := by
  unfold settle_maintenance_fee_best_effort_for_crank swallowState
  have hu : is_used M (setLp L S e) idx = is_used M e idx := rfl
  rw [hu, acct_setLp]
  by_cases h1 : idx ≥ M ∨ (!is_used M e idx) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : u64_sat_sub now (acct e idx).last_fee_slot = 0
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte, charge_lp]

theorem visit_lp (M : Nat) (e : RiskEngine) (idx L S : Nat) :
    gc_visit M (setLp L S e) idx = (setLp L S (gc_visit M e idx).1, (gc_visit M e idx).2) := by
  unfold gc_visit
  have hU : (setLp L S e).used = e.used := rfl
  have hc : (setLp L S e).current_slot = e.current_slot := rfl
  simp only [hU, acct_setLp, hc]
  by_cases h1 : e.used.getD (idx >>> 6) 0 &&& u64_bit (idx &&& 63) = 0
  · simp only [h1, ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (acct e idx).is_lp = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte, fee_lp, acct_setLp, Bool.false_eq_true]
      split
      · rfl
      · rw [snap_lp]

theorem scan_lp (M start : Nat) : ∀ (offs : List Nat) (e : RiskEngine) (q : List Nat) (L S : Nat),
    Percolator.gc_scan M start offs (setLp L S e) q =
      (setLp L S (Percolator.gc_scan M start offs e q).1, (Percolator.gc_scan M start offs e q).2) := by
  intro offs
  induction offs with
  | nil => intro e q L S; rfl
  | cons o rest ih =>
    intro e q L S
    simp only [Percolator.gc_scan]
    split
    · rfl
    rw [visit_lp]
    exact ih _ _ _ _

theorem foldl_lp : ∀ (q : List Nat) (e : RiskEngine) (L S : Nat),
    q.foldl Percolator.free_slot (setLp L S e) = setLp L S (q.foldl Percolator.free_slot e) := by
  intro q
  induction q with
  | nil => intro e L S; rfl
  | cons i t ih =>
    intro e L S
    rw [List.foldl_cons, List.foldl_cons, show Percolator.free_slot (setLp L S e) i =
      setLp L S (Percolator.free_slot e i) from rfl, ih]

/-- **The dust collection commutes with a write of `lp_max_abs` and `lp_max_abs_sweep`**
    (`colada.rs:1568`): it never reads or writes either field. -/
theorem gc_lp (M : Nat) (e : RiskEngine) (L S : Nat) :
    Percolator.garbage_collect_dust M (setLp L S e) =
      (setLp L S (Percolator.garbage_collect_dust M e).1, (Percolator.garbage_collect_dust M e).2) := by
  unfold Percolator.garbage_collect_dust
  have hg : (setLp L S e).gc_cursor = e.gc_cursor := rfl
  simp only [hg]
  rw [scan_lp]
  dsimp only
  rw [show ({ setLp L S (Percolator.gc_scan M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e []).1 with
      gc_cursor := usize_as_u16 ((e.gc_cursor + min ACCOUNTS_PER_CRANK M) &&& ACCOUNT_IDX_MASK M) } : RiskEngine) =
      setLp L S { (Percolator.gc_scan M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e []).1 with
      gc_cursor := usize_as_u16 ((e.gc_cursor + min ACCOUNTS_PER_CRANK M) &&& ACCOUNT_IDX_MASK M) } from rfl]
  rw [foldl_lp]

/-- The dust collection leaves `lp_max_abs` and `lp_max_abs_sweep` unchanged. -/
theorem gc_lp_frame (M : Nat) (e : RiskEngine) :
    (Percolator.garbage_collect_dust M e).1.lp_max_abs = e.lp_max_abs ∧
      (Percolator.garbage_collect_dust M e).1.lp_max_abs_sweep = e.lp_max_abs_sweep := by
  have h := gc_lp M e e.lp_max_abs e.lp_max_abs_sweep
  have he : setLp e.lp_max_abs e.lp_max_abs_sweep e = e := rfl
  rw [he] at h
  have h1 := congrArg (fun p => p.1.lp_max_abs) h
  have h2 := congrArg (fun p => p.1.lp_max_abs_sweep) h
  exact ⟨h1, h2⟩

/-- The pure dust collection keeps `CanonInv` (the content of `FQ.gc_canon`). -/
theorem gc_pure_canon {M : Nat} {E : RiskEngine} (hinv : CanonInv M E) (hpow : ∃ k, M = 2 ^ k)
    (hM : M ≤ U16_MAX) (hP : E.pnl_pos_tot ≤ U128_MAX) :
    CanonInv M (Percolator.garbage_collect_dust M E).1 := by
  have hS := garbage_collect_dust_inv hinv.1 hpow hM hP
  have hA := garbage_collect_dust_PAI hinv.1 hinv.2.2 hpow hP
  have hF := gcFr_gc M E
  have hC := garbage_collect_dust_cursor (e := E) hpow (by unfold U16_MAX at hM; omega)
  obtain ⟨hmx, hcc, -, hlc⟩ := hinv.2.1
  exact ⟨hS, ⟨hF.1 ▸ hmx, hF.2.1 ▸ hcc, hC, hF.2.2 ▸ hlc⟩, hA⟩

/-- **The state the sweep-completion step leaves, after the dust collection** (`colada.rs:1872–1879`):
    from a state `Ec` satisfying `CanonInv` (the crank's state after the loop and the cursor
    write), the completion step writes `lp_max_abs := lp_max_abs_sweep` (and the completion slot and
    the next sweep start), then the dust collection runs. Every successful run ends in a state whose
    `lp_max_abs` is exactly its `lp_max_abs_sweep`, and which satisfies every clause of `CanonInv`
    once `lp_max_abs` is replaced by its value before the step (`Ec.lp_max_abs`). -/
theorem sweep_done_post {M now n : Nat} {Ec X E7 : RiskEngine} (hcur : CanonInv M Ec)
    (hpow : ∃ k, M = 2 ^ k) (hM : M ≤ U16_MAX) (hP : Ec.pnl_pos_tot ≤ U128_MAX)
    (hX : { Ec with last_full_sweep_completed_slot := now, lp_max_abs := Ec.lp_max_abs_sweep, sweep_start_idx := Ec.crank_cursor } = X)
    (h7 : (KeeperLocal.garbage_collect_dust M).exec X = (.ok n, E7)) :
    E7.lp_max_abs = E7.lp_max_abs_sweep ∧ CanonInv M { E7 with lp_max_abs := Ec.lp_max_abs } := by
  have heq := gc_ok_eq M _ n E7 h7
  have hfr := gc_lp_frame M X
  rw [heq] at hfr
  have hXl : X.lp_max_abs = Ec.lp_max_abs_sweep := by rw [← hX]
  have hXs : X.lp_max_abs_sweep = Ec.lp_max_abs_sweep := by rw [← hX]
  refine ⟨by rw [hfr.1, hfr.2, hXl, hXs], ?_⟩
  have hX' : CanonInv M (setLp Ec.lp_max_abs X.lp_max_abs_sweep X) := by
    refine canon_same hcur ?_
    rw [← hX]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hP' : (setLp Ec.lp_max_abs X.lp_max_abs_sweep X).pnl_pos_tot ≤ U128_MAX := by
    rw [← hX]; exact hP
  have hg := gc_pure_canon hX' hpow hM hP'
  rw [gc_lp, heq] at hg
  have : ({ E7 with lp_max_abs := Ec.lp_max_abs } : RiskEngine) =
      setLp Ec.lp_max_abs X.lp_max_abs_sweep E7 := by
    unfold setLp; rw [← hfr.2]
  rw [this]; exact hg

end ColadaEngine.Percolator.FQ2
