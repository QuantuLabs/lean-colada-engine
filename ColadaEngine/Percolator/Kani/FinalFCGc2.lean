/-
  Harness 70 (`fast_valid_preserved_by_garbage_collect_dust`, kani.rs:3516): Kani's
  `valid_state` (kani.rs:187) survives `garbage_collect_dust`.
-/
import ColadaEngine.Percolator.Kani.FinalFCGc
import ColadaEngine.Percolator.Kani.Part1P2d

namespace ColadaEngine.Percolator

open Kani.Part1P2d (Structural ResOK)

/-- Kani's `valid_state` (kani.rs:187–232) on the model: account count and both cursors in range,
    free-list head empty or in range, no bitmap bit at or beyond `MAX_ACCOUNTS`, and on every used
    slot the reserved PnL at most the positive PnL. (`MAX_ACCOUNTS as u16` is `MAX_ACCOUNTS` for
    `MAX_ACCOUNTS ≤ u16::MAX`, the range the theorem below assumes.) -/
def KaniValid (M : Nat) (e : RiskEngine) : Prop :=
  e.num_used_accounts ≤ M ∧ e.crank_cursor < M ∧ e.gc_cursor < M ∧
  (e.free_head = U16_MAX ∨ e.free_head < M) ∧
  (∀ i, M ≤ i → (e.used.getD (i / 64) 0).testBit (i % 64) = false) ∧
  ∀ i, is_used M e i = true → ResOK (acct e i)

/-! ## The scan keeps the structural fields and the reserved-PnL clause -/

theorem charge_fee_structural (e : RiskEngine) (idx now dt : Nat) :
    Structural (charge_maintenance_fee e idx now dt).1 = Structural e := by
  unfold charge_maintenance_fee set_capital setAcct
  dsimp only
  split <;> rfl

theorem gc_visit_structural (M : Nat) (e : RiskEngine) (i : Nat) :
    Structural (gc_visit M e i).1 = Structural e := by
  unfold gc_visit
  dsimp only
  split
  · rfl
  split
  · rfl
  have key : Structural (swallowState (settle_maintenance_fee_best_effort_for_crank M e i e.current_slot) e)
      = Structural e := by
    unfold swallowState
    split
    · rename_i hr
      unfold settle_maintenance_fee_best_effort_for_crank at hr
      split at hr
      · cases hr
      dsimp only at hr
      split at hr
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; rw [← hr.1]
      · simp only [Except.ok.injEq] at hr
        have h' := congrArg Prod.fst hr
        simp only at h'
        rw [← h']; exact charge_fee_structural _ _ _ _
    · rfl
  generalize swallowState (settle_maintenance_fee_best_effort_for_crank M e i e.current_slot) e = e1
    at key ⊢
  split
  · exact key
  · rw [← key]; unfold gc_snap_and_writeoff; dsimp only; split <;> split <;> rfl

theorem gc_scan_structural (M start : Nat) : ∀ (l : List Nat) (e : RiskEngine) (q : List Nat),
    Structural (gc_scan M start l e q).1 = Structural e
  | [], _, _ => rfl
  | o :: rest, e, q => by
    simp only [gc_scan]
    by_cases hb : GC_CLOSE_BUDGET ≤ q.length
    · rw [if_pos hb]
    · rw [if_neg hb]
      have hf := gc_visit_structural M e ((start + o) &&& ACCOUNT_IDX_MASK M)
      generalize gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v at hf
      obtain ⟨e1, b⟩ := v
      exact (gc_scan_structural M start rest e1 _).trans hf

theorem acct_setAcct_cases (e : RiskEngine) (k : Nat) (a : Account) :
    acct (setAcct e k a) k = a ∨ acct (setAcct e k a) k = acct e k := by
  by_cases hk : k < e.accounts.size
  · exact Or.inl (acct_setAcct_self e k a hk)
  · right
    have hs : setAcct e k a = e := by
      unfold setAcct
      rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hk)]
    rw [hs]

theorem acct_set_pnl_cases (E : RiskEngine) (i : Nat) (v : Int) :
    acct (set_pnl E i v) i = { acct E i with pnl := v } ∨ acct (set_pnl E i v) i = acct E i := by
  unfold set_pnl
  dsimp only
  exact acct_setAcct_cases _ i _

theorem resOK_snap (e : RiskEngine) (i : Nat) (h : ResOK (acct e i)) :
    ResOK (acct (gc_snap_and_writeoff e i) i) := by
  have h1 : ∀ E : RiskEngine, ResOK (acct E i) →
      ResOK (acct (if (acct E i).pnl < 0 then set_pnl E i 0 else E) i) := by
    intro E hE
    split
    · rename_i hneg
      rcases acct_set_pnl_cases E i 0 with hc | hc
      · rw [hc]; unfold ResOK at hE ⊢; dsimp only; omega
      · rw [hc]; exact hE
    · exact hE
  have h0 : ResOK (acct (if (acct e i).funding_index ≠ e.funding_index_qpb_e6 then
      setAcct e i { acct e i with funding_index := e.funding_index_qpb_e6 } else e) i) := by
    split
    · rcases acct_setAcct_cases e i { acct e i with funding_index := e.funding_index_qpb_e6 } with hc | hc
      · rw [hc]; exact h
      · rw [hc]; exact h
    · exact h
  exact h1 _ h0

theorem resOK_gc_visit (M : Nat) (e : RiskEngine) (k i : Nat)
    (h : ∀ j, is_used M e j = true → ResOK (acct e j)) (hu : is_used M (gc_visit M e k).1 i = true) :
    ResOK (acct (gc_visit M e k).1 i) := by
  obtain ⟨f1, -, f3⟩ := gc_visit_frame M e k
  rw [is_used_congr f1] at hu
  by_cases hik : i = k
  · subst hik
    obtain ⟨e1, ⟨k1, -, k3⟩, hc | hc⟩ := gc_visit_cases M e i
    · rw [hc]; unfold ResOK; rw [k1, k3]; exact h i hu
    · rw [hc]; apply resOK_snap; unfold ResOK; rw [k1, k3]; exact h i hu
  · rw [f3 i hik]; exact h i hu

theorem gc_scan_resOK (M start : Nat) : ∀ (l : List Nat) (e : RiskEngine) (q : List Nat),
    (∀ j, is_used M e j = true → ResOK (acct e j)) →
    ∀ j, is_used M (gc_scan M start l e q).1 j = true → ResOK (acct (gc_scan M start l e q).1 j)
  | [], _, _, h => h
  | o :: rest, e, q, h => by
    simp only [gc_scan]
    by_cases hb : GC_CLOSE_BUDGET ≤ q.length
    · rw [if_pos hb]; exact h
    · rw [if_neg hb]
      have hf : ∀ j, is_used M (gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M)).1 j = true →
          ResOK (acct (gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M)).1 j) :=
        fun j hj => resOK_gc_visit M e _ j h hj
      generalize gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v at hf
      obtain ⟨e1, b⟩ := v
      exact gc_scan_resOK M start rest e1 _ (fun j hj => hf j hj)

/-! ## Freeing keeps the clauses -/

theorem clear_used_testBit (e : RiskEngine) (k w b : Nat)
    (h : ((clear_used e k).used.getD w 0).testBit b = true) : (e.used.getD w 0).testBit b = true := by
  unfold clear_used at h
  dsimp only at h
  by_cases hw : k >>> 6 < e.used.size
  · rw [getD_setIfInBounds_nat _ _ _ _ hw] at h
    split at h
    · rename_i hkw
      rw [Nat.testBit_and] at h
      rw [← hkw]
      simp only [Bool.and_eq_true] at h
      simp only [Array.getD, dif_pos hw]
      exact h.1
    · exact h
  · rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hw)] at h
    exact h

theorem u16_sat_sub_one_le (a : Nat) : u16_sat_sub a 1 ≤ a := by
  unfold u16_sat_sub satU
  split
  · omega
  · split <;> omega

/-- The clauses of `KaniValid` other than the GC cursor. -/
def KaniValidNoGc (M : Nat) (e : RiskEngine) : Prop :=
  e.num_used_accounts ≤ M ∧ e.crank_cursor < M ∧
  (e.free_head = U16_MAX ∨ e.free_head < M) ∧
  (∀ i, M ≤ i → (e.used.getD (i / 64) 0).testBit (i % 64) = false) ∧
  ∀ i, is_used M e i = true → ResOK (acct e i)

theorem free_slot_validNoGc {M : Nat} (e : RiskEngine) (k : Nat) (hk : k < M)
    (hs : e.used.size = BITMAP_WORDS M) (h : KaniValidNoGc M e) : KaniValidNoGc M (free_slot e k) := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := h
  refine ⟨Nat.le_trans (u16_sat_sub_one_le _) v1, v2, Or.inr hk, fun i hi => ?_, fun i hi => ?_⟩
  · cases hb : ((free_slot e k).used.getD (i / 64) 0).testBit (i % 64)
    · rfl
    · have := clear_used_testBit e k _ _ hb
      rw [v4 i hi] at this; cases this
  · have hU : is_used M (free_slot e k) i = (is_used M e i && !decide (i = k)) := by
      rw [is_used_congr (show (free_slot e k).used = (clear_used e k).used from rfl)]
      exact is_used_clear_used M e k i hk hs
    rw [hU] at hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hi
    rw [show acct (free_slot e k) i = acct (setAcct e k empty_account) i from rfl,
      acct_setAcct_ne _ _ _ _ hi.2]
    exact v5 i hi.1

theorem free_fold_validNoGc {M : Nat} : ∀ (q : List Nat) (e : RiskEngine),
    e.used.size = BITMAP_WORDS M → (∀ i ∈ q, i < M) → KaniValidNoGc M e →
    KaniValidNoGc M (q.foldl free_slot e)
  | [], _, _, _, h => h
  | k :: t, e, hs, hq, h => by
    rw [List.foldl_cons]
    apply free_fold_validNoGc t (free_slot e k)
    · show (clear_used e k).used.size = _
      simp [clear_used, hs]
    · exact fun x hx => hq x (List.mem_cons_of_mem _ hx)
    · exact free_slot_validNoGc e k (hq k List.mem_cons_self) hs h

/-- **Harness 70.** Dust collection keeps Kani's `valid_state`: the account count, the crank
    cursor, the free-list head and the bitmap stay in range, the GC cursor lands on a slot, and
    every slot still in use keeps its reserved PnL within its positive PnL (the write-off only
    raises a negative PnL to zero). Hypotheses: `MAX_ACCOUNTS` is a power of two (`colada.rs:41`)
    and at most `u16::MAX` (the `as u16` of `valid_state`); the bitmap has its declared length
    (`RiskEngine.WF`). With `gc_frees_ready_dust` (`closed > 0`) this settles both assertions. -/
theorem gc_keeps_kani_valid {M : Nat} (e : RiskEngine) (hpow : ∃ k, M = 2 ^ k) (hM : M ≤ U16_MAX)
    (hs : e.used.size = BITMAP_WORDS M) (h : KaniValid M e) : KaniValid M (garbage_collect_dust M e).1 := by
  have hM0 : 0 < M := by obtain ⟨k, rfl⟩ := hpow; exact Nat.two_pow_pos k
  have hgc := garbage_collect_dust_cursor (e := e) hpow (by unfold U16_MAX at hM; omega)
  obtain ⟨v1, v2, -, v4, v5, v6⟩ := h
  have hst := gc_scan_structural M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e []
  have hres := gc_scan_resOK M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e [] v6
  have hlt := (gc_scan_used_lt M e.gc_cursor hM0 (List.range (min ACCOUNTS_PER_CRANK M)) e [] (by simp)).2
  revert hgc
  unfold garbage_collect_dust
  dsimp only
  generalize gc_scan M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e [] = res at hst hres hlt ⊢
  obtain ⟨e1, q⟩ := res
  intro hgc
  simp only [Structural, Prod.mk.injEq] at hst
  obtain ⟨s1, s2, s3, -, -, s6⟩ := hst
  have hfold := free_fold_validNoGc (M := M) q
    { e1 with gc_cursor := usize_as_u16 ((e.gc_cursor + min ACCOUNTS_PER_CRANK M) &&& ACCOUNT_IDX_MASK M) }
    (by show e1.used.size = _; rw [s2]; exact hs) hlt
    ⟨by show e1.num_used_accounts ≤ M; rw [s1]; exact v1,
     by show e1.crank_cursor < M; rw [s3]; exact v2,
     by show e1.free_head = U16_MAX ∨ e1.free_head < M; rw [s6]; exact v4,
     by intro i hi; show (e1.used.getD (i / 64) 0).testBit (i % 64) = false; rw [s2]; exact v5 i hi,
     fun i hi => hres i hi⟩
  obtain ⟨w1, w2, w3, w4, w5⟩ := hfold
  exact ⟨w1, w2, hgc, w3, w4, w5⟩

end ColadaEngine.Percolator
