/-
  Harnesses 69, 70, 71, 73 (`garbage_collect_dust`, kani.rs:3459, 3516, 3551, 3674): the final
  state of the occupancy bitmap after dust collection, not only the per-slot decision.
-/
import ColadaEngine.Percolator.Kani.Part2

namespace ColadaEngine.Percolator

/-! ## Frame of one visit -/

theorem charge_fee_frame (e : RiskEngine) (idx now dt : Nat) :
    (charge_maintenance_fee e idx now dt).1.used = e.used ∧
    (charge_maintenance_fee e idx now dt).1.current_slot = e.current_slot := by
  unfold charge_maintenance_fee set_capital setAcct
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

theorem settle_be_current_slot {M : Nat} {e e' : RiskEngine} {idx now p : Nat}
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', p)) :
    e'.current_slot = e.current_slot := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
  · simp only [Except.ok.injEq] at h
    have h' := congrArg Prod.fst h
    simp only at h'
    rw [← h']; exact (charge_fee_frame _ _ _ _).2

theorem gc_snap_frame (e : RiskEngine) (idx : Nat) :
    (gc_snap_and_writeoff e idx).used = e.used ∧
    (gc_snap_and_writeoff e idx).current_slot = e.current_slot ∧
    ∀ j, j ≠ idx → acct (gc_snap_and_writeoff e idx) j = acct e j := by
  unfold gc_snap_and_writeoff
  dsimp only
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · split <;> split <;> rfl
  · split <;> split <;> rfl
  · split <;> split <;>
      simp only [set_pnl, setAcct, acct, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
        Ne.symm hj, ite_false, if_false]

/-- One visit of the dust scan never touches the bitmap, the clock or any other slot. -/
theorem gc_visit_frame (M : Nat) (e : RiskEngine) (i : Nat) :
    (gc_visit M e i).1.used = e.used ∧ (gc_visit M e i).1.current_slot = e.current_slot ∧
    ∀ j, j ≠ i → acct (gc_visit M e i).1 j = acct e j := by
  unfold gc_visit
  dsimp only
  split
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  split
  · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  have key : (swallowState (settle_maintenance_fee_best_effort_for_crank M e i e.current_slot) e).used
        = e.used ∧
      (swallowState (settle_maintenance_fee_best_effort_for_crank M e i e.current_slot) e).current_slot
        = e.current_slot ∧
      ∀ j, j ≠ i →
        acct (swallowState (settle_maintenance_fee_best_effort_for_crank M e i e.current_slot) e) j
          = acct e j := by
    unfold swallowState
    split
    · rename_i hr
      obtain ⟨a1, -, a3⟩ := settle_best_effort_frame hr
      exact ⟨a1, settle_be_current_slot hr, a3⟩
    · exact ⟨rfl, rfl, fun _ _ => rfl⟩
  generalize swallowState (settle_maintenance_fee_best_effort_for_crank M e i e.current_slot) e = e1
    at key ⊢
  obtain ⟨k1, k2, k3⟩ := key
  split
  · exact ⟨k1, k2, k3⟩
  · obtain ⟨s1, s2, s3⟩ := gc_snap_frame e1 i
    exact ⟨s1.trans k1, s2.trans k2, fun j hj => (s3 j hj).trans (k3 j hj)⟩

/-- A visit either leaves the slot unqueued in a state that kept its PnL, position and reserved
    PnL, or queues it after writing off that state. -/
theorem gc_visit_cases (M : Nat) (e : RiskEngine) (i : Nat) :
    ∃ e1, keepsValueFields (acct e1 i) (acct e i) ∧
      (gc_visit M e i = (e1, false) ∨ gc_visit M e i = (gc_snap_and_writeoff e1 i, true)) := by
  unfold gc_visit
  dsimp only
  split
  · exact ⟨e, keeps_refl _, Or.inl rfl⟩
  split
  · exact ⟨e, keeps_refl _, Or.inl rfl⟩
  have hk : keepsValueFields
      (acct (swallowState (settle_maintenance_fee_best_effort_for_crank M e i e.current_slot) e) i)
      (acct e i) := by
    unfold swallowState
    split
    · rename_i hr; exact fee_ok_keeps hr
    · exact keeps_refl _
  generalize swallowState (settle_maintenance_fee_best_effort_for_crank M e i e.current_slot) e = e1
    at hk ⊢
  split
  · exact ⟨e1, hk, Or.inl rfl⟩
  · exact ⟨e1, hk, Or.inr rfl⟩

/-! ## The scan loop -/

theorem gc_scan_append (M start : Nat) : ∀ (l1 l2 : List Nat) (e : RiskEngine) (q : List Nat),
    gc_scan M start (l1 ++ l2) e q =
      gc_scan M start l2 (gc_scan M start l1 e q).1 (gc_scan M start l1 e q).2
  | [], _, _, _ => rfl
  | o :: rest, l2, e, q => by
    simp only [List.cons_append, gc_scan]
    by_cases h : GC_CLOSE_BUDGET ≤ q.length
    · rw [if_pos h, if_pos h]
      cases l2 with
      | nil => rfl
      | cons o2 r2 => simp only [gc_scan, if_pos h]
    · rw [if_neg h, if_neg h]
      generalize gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v
      obtain ⟨e1, b⟩ := v
      exact gc_scan_append M start rest l2 e1 _

theorem gc_scan_queue_len (M start : Nat) : ∀ (l : List Nat) (e : RiskEngine) (q : List Nat),
    (gc_scan M start l e q).2.length ≤ q.length + l.length
  | [], _, _ => by simp [gc_scan]
  | o :: rest, e, q => by
    simp only [gc_scan]
    by_cases h : GC_CLOSE_BUDGET ≤ q.length
    · rw [if_pos h]; simp
    · rw [if_neg h]
      generalize gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v
      obtain ⟨e1, b⟩ := v
      have := gc_scan_queue_len M start rest e1
        (if b = true then q ++ [(start + o) &&& ACCOUNT_IDX_MASK M] else q)
      cases b <;> simp at this ⊢ <;> omega

theorem gc_scan_mem (M start j : Nat) : ∀ (l : List Nat) (e : RiskEngine) (q : List Nat),
    j ∈ q → j ∈ (gc_scan M start l e q).2
  | [], _, _, h => h
  | o :: rest, e, q, h => by
    simp only [gc_scan]
    by_cases hb : GC_CLOSE_BUDGET ≤ q.length
    · rw [if_pos hb]; exact h
    · rw [if_neg hb]
      generalize gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v
      obtain ⟨e1, b⟩ := v
      apply gc_scan_mem M start j rest e1
      cases b
      · exact h
      · exact List.mem_append_left _ h

theorem gc_scan_used_lt (M start : Nat) (hM : 0 < M) : ∀ (l : List Nat) (e : RiskEngine) (q : List Nat),
    (∀ i ∈ q, i < M) →
    (gc_scan M start l e q).1.used = e.used ∧ ∀ i ∈ (gc_scan M start l e q).2, i < M
  | [], _, _, h => ⟨rfl, h⟩
  | o :: rest, e, q, h => by
    simp only [gc_scan]
    by_cases hb : GC_CLOSE_BUDGET ≤ q.length
    · rw [if_pos hb]; exact ⟨rfl, h⟩
    · rw [if_neg hb]
      have hidx : (start + o) &&& ACCOUNT_IDX_MASK M < M :=
        Nat.lt_of_le_of_lt Nat.and_le_right (by unfold ACCOUNT_IDX_MASK; omega)
      have hf := (gc_visit_frame M e ((start + o) &&& ACCOUNT_IDX_MASK M)).1
      generalize gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v at hf
      obtain ⟨e1, b⟩ := v
      have ih := gc_scan_used_lt M start hM rest e1
        (if b = true then q ++ [(start + o) &&& ACCOUNT_IDX_MASK M] else q) (by
          cases b
          · exact h
          · intro i hi
            simp only [List.mem_append, List.mem_singleton, if_true] at hi
            rcases hi with hi | hi
            · exact h i hi
            · rw [hi]; exact hidx)
      exact ⟨ih.1.trans hf, ih.2⟩

/-! ## Freeing -/

theorem free_fold_used (M j : Nat) : ∀ (q : List Nat) (e : RiskEngine),
    e.used.size = BITMAP_WORDS M → (∀ i ∈ q, i < M) →
    is_used M (q.foldl free_slot e) j = (is_used M e j && !decide (j ∈ q))
  | [], _, _, _ => by simp
  | i :: t, e, hs, hq => by
    simp only [List.foldl_cons]
    have h1 : is_used M (free_slot e i) j = (is_used M e j && !decide (j = i)) := by
      rw [is_used_congr (show (free_slot e i).used = (clear_used e i).used from rfl)]
      exact is_used_clear_used M e i j (hq i List.mem_cons_self) hs
    have hs' : (free_slot e i).used.size = BITMAP_WORDS M := by
      show (clear_used e i).used.size = _
      simp [clear_used, hs]
    rw [free_fold_used M j t (free_slot e i) hs' (fun x hx => hq x (List.mem_cons_of_mem _ hx)), h1]
    by_cases hji : j = i <;> by_cases hjt : j ∈ t <;> simp [hji, hjt]

/-- `garbage_collect_dust` (`colada.rs:1568`) clears exactly the slots its scan queued: after the
    call a slot is in use iff it was in use before and was not queued. Hypotheses:
    `MAX_ACCOUNTS > 0` and the bitmap has its declared length (`RiskEngine.WF`). -/
theorem gc_used_after {M : Nat} (e : RiskEngine) (hM : 0 < M) (hs : e.used.size = BITMAP_WORDS M)
    (j : Nat) :
    is_used M (garbage_collect_dust M e).1 j =
      (is_used M e j &&
        !decide (j ∈ (gc_scan M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e []).2)) := by
  have hsc := gc_scan_used_lt M e.gc_cursor hM (List.range (min ACCOUNTS_PER_CRANK M)) e []
    (by simp)
  unfold garbage_collect_dust
  dsimp only
  generalize gc_scan M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e [] = res at hsc ⊢
  obtain ⟨e1, q⟩ := res
  obtain ⟨h1, h2⟩ := hsc
  dsimp only at h1 h2 ⊢
  rw [free_fold_used M j q _ (by show e1.used.size = _; rw [h1]; exact hs) h2]
  show (is_used M e1 j && _) = _
  rw [is_used_congr h1]

/-! ## Slots that hold value survive -/

/-- A slot that holds value GC must never take: an open position, reserved PnL, positive PnL, or
    capital whose maintenance-fee clock is current (no fee can be charged at the visit). -/
def GcHoldsValue (e : RiskEngine) (j : Nat) : Prop :=
  ((acct e j).position_size ≠ 0 ∨ (acct e j).reserved_pnl ≠ 0 ∨ (acct e j).pnl > 0) ∨
  ((acct e j).capital ≠ 0 ∧ u64_sat_sub e.current_slot (acct e j).last_fee_slot = 0)

theorem gc_visit_capital_current (M : Nat) (e : RiskEngine) (j : Nat) (hc : (acct e j).capital ≠ 0)
    (hdt : u64_sat_sub e.current_slot (acct e j).last_fee_slot = 0) : gc_visit M e j = (e, false) := by
  have hsw : swallowState (settle_maintenance_fee_best_effort_for_crank M e j e.current_slot) e = e := by
    unfold settle_maintenance_fee_best_effort_for_crank
    split
    · rfl
    · simp [swallowState, hdt]
  unfold gc_visit
  dsimp only
  split
  · rfl
  split
  · rfl
  rw [hsw, if_pos (Or.inr (Or.inl hc))]

theorem gc_visit_holds (M : Nat) (e : RiskEngine) (i j : Nat) (h : GcHoldsValue e j) :
    GcHoldsValue (gc_visit M e i).1 j ∧ (i = j → (gc_visit M e i).2 = false) := by
  obtain ⟨f1, f2, f3⟩ := gc_visit_frame M e i
  by_cases hij : i = j
  · subst hij
    rcases h with hv | ⟨hc, hdt⟩
    · have hnq := gc_visit_not_queued M e i hv
      obtain ⟨e1, hk, hc1 | hc1⟩ := gc_visit_cases M e i
      · rw [hc1]
        obtain ⟨k1, k2, k3⟩ := hk
        refine ⟨Or.inl ?_, fun _ => rfl⟩
        rw [k1, k2, k3]; exact hv
      · rw [hc1] at hnq; cases hnq
    · rw [gc_visit_capital_current M e i hc hdt]
      exact ⟨Or.inr ⟨hc, hdt⟩, fun _ => rfl⟩
  · refine ⟨?_, fun h' => absurd h' hij⟩
    unfold GcHoldsValue
    rw [f2, f3 j (Ne.symm hij)]; exact h

theorem gc_scan_holds (M start j : Nat) : ∀ (l : List Nat) (e : RiskEngine) (q : List Nat),
    GcHoldsValue e j → j ∉ q → j ∉ (gc_scan M start l e q).2
  | [], _, _, _, hq => hq
  | o :: rest, e, q, h, hq => by
    simp only [gc_scan]
    by_cases hb : GC_CLOSE_BUDGET ≤ q.length
    · rw [if_pos hb]; exact hq
    · rw [if_neg hb]
      have hv := gc_visit_holds M e ((start + o) &&& ACCOUNT_IDX_MASK M) j h
      generalize gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v at hv
      obtain ⟨e1, b⟩ := v
      apply gc_scan_holds M start j rest e1 _ hv.1
      cases b
      · exact hq
      · simp only [if_true, List.mem_append, List.mem_singleton, not_or]
        exact ⟨hq, fun he => by have := hv.2 he.symm; cases this⟩

/-- Dust collection never frees a slot that holds value: a slot with an open position, reserved
    PnL, positive PnL, or capital whose fee clock is current is still in use afterwards (harness 71;
    the surviving-account halves of 69 and 73), whatever the rest of the slab holds and for every
    `MAX_ACCOUNTS`. Hypotheses: `MAX_ACCOUNTS > 0` and the bitmap has its declared length
    (`RiskEngine.WF`). The fee-clock condition on capital is needed because the scan charges the
    maintenance fee first: capital that the fee consumes entirely leaves the slot empty. -/
theorem gc_never_frees_value {M : Nat} (e : RiskEngine) (hM : 0 < M)
    (hs : e.used.size = BITMAP_WORDS M) (j : Nat) (h : GcHoldsValue e j) :
    is_used M (garbage_collect_dust M e).1 j = is_used M e j := by
  rw [gc_used_after e hM hs j]
  have := gc_scan_holds M e.gc_cursor j (List.range (min ACCOUNTS_PER_CRANK M)) e [] h (by simp)
  simp [this]

/-! ## A dust slot is freed -/

/-- A slot GC must free when it reaches it: used, not an LP, fee clock current, no position, no
    capital, no reserved PnL, no positive PnL, no prepaid fee credits. -/
def GcDustReady (M : Nat) (e : RiskEngine) (j : Nat) : Prop :=
  is_used M e j = true ∧ (acct e j).is_lp = false ∧
  u64_sat_sub e.current_slot (acct e j).last_fee_slot = 0 ∧
  (acct e j).position_size = 0 ∧ (acct e j).capital = 0 ∧ (acct e j).reserved_pnl = 0 ∧
  ¬ (acct e j).pnl > 0 ∧ ¬ (acct e j).fee_credits > 0

theorem gc_visit_ready (M : Nat) (e : RiskEngine) (j : Nat) (h : GcDustReady M e j) :
    (gc_visit M e j).2 = true := by
  obtain ⟨hu, hl, hdt, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨hj, htb⟩ := (is_used_iff M e j).1 hu
  have h63 : j &&& 63 = j % 64 := Nat.and_two_pow_sub_one_eq_mod j 6
  have h6 : j >>> 6 = j / 64 := Nat.shiftRight_eq_div_pow j 6
  have hb : e.used.getD (j >>> 6) 0 &&& u64_bit (j &&& 63) ≠ 0 := by
    rw [h63, h6]
    intro h0
    have := congrArg (fun x => Nat.testBit x (j % 64)) h0
    simp only [Nat.testBit_and, testBit_u64_bit _ _ (Nat.mod_lt _ (by decide)), htb,
      decide_true, Bool.and_true, Nat.zero_testBit] at this
    cases this
  have hsw : swallowState (settle_maintenance_fee_best_effort_for_crank M e j e.current_slot) e = e := by
    unfold settle_maintenance_fee_best_effort_for_crank
    split
    · rfl
    · simp [swallowState, hdt]
  unfold gc_visit
  dsimp only
  rw [if_neg hb, if_neg (by simp [hl]), hsw, if_neg (by omega)]

theorem gc_visit_ready_frame (M : Nat) (e : RiskEngine) (i j : Nat) (hij : i ≠ j)
    (h : GcDustReady M e j) : GcDustReady M (gc_visit M e i).1 j := by
  obtain ⟨f1, f2, f3⟩ := gc_visit_frame M e i
  unfold GcDustReady
  rw [is_used_congr f1, f2, f3 j (Ne.symm hij)]; exact h

theorem gc_scan_ready (M start j : Nat) : ∀ (l : List Nat) (e : RiskEngine) (q : List Nat),
    (j ∈ q ∨ GcDustReady M e j) →
    (j ∈ (gc_scan M start l e q).2 ∨ GcDustReady M (gc_scan M start l e q).1 j)
  | [], _, _, h => h
  | o :: rest, e, q, h => by
    simp only [gc_scan]
    by_cases hb : GC_CLOSE_BUDGET ≤ q.length
    · rw [if_pos hb]; exact h
    · rw [if_neg hb]
      have hr : ∀ b, (gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M)).2 = b →
          j ∈ (if b = true then q ++ [(start + o) &&& ACCOUNT_IDX_MASK M] else q) ∨
          GcDustReady M (gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M)).1 j := by
        intro b hb'
        rcases h with h | h
        · left; cases b
          · exact h
          · exact List.mem_append_left _ h
        · by_cases hij : (start + o) &&& ACCOUNT_IDX_MASK M = j
          · left
            rw [← hij] at h
            have := gc_visit_ready M e _ h
            rw [hb'] at this; subst this
            simp [hij]
          · right; exact gc_visit_ready_frame M e _ j hij h
      have hr' := hr _ rfl
      generalize gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v at hr'
      obtain ⟨e1, b⟩ := v
      exact gc_scan_ready M start j rest e1 _ hr'

/-- Dust collection frees a dust slot that its scan reaches before the close budget can run
    out: if slot `j` is the `o`-th slot of the scan window (`o < min(256, MAX_ACCOUNTS)`, offset
    `o` from the GC cursor) with `o < GC_CLOSE_BUDGET`, and `j` is a used non-LP slot holding
    nothing (no position, capital, reserved or positive PnL, no prepaid credits) whose fee clock
    is current, then `j` is free afterwards and the call reports at least one slot closed
    (the non-vacuity halves of harnesses 69, 70, 73). Hypotheses: `MAX_ACCOUNTS > 0`, the bitmap
    has its declared length (`RiskEngine.WF`). -/
theorem gc_frees_ready_dust {M : Nat} (e : RiskEngine) (hM : 0 < M)
    (hs : e.used.size = BITMAP_WORDS M) (j o : Nat) (ho : o < min ACCOUNTS_PER_CRANK M)
    (hob : o < GC_CLOSE_BUDGET) (hj : (e.gc_cursor + o) &&& ACCOUNT_IDX_MASK M = j)
    (h : GcDustReady M e j) :
    is_used M (garbage_collect_dust M e).1 j = false ∧ 0 < (garbage_collect_dust M e).2 := by
  have hmem : j ∈ (gc_scan M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e []).2 := by
    obtain ⟨r, hr⟩ : ∃ r, min ACCOUNTS_PER_CRANK M = o + 1 + r := ⟨_, (Nat.add_sub_cancel' ho).symm⟩
    rw [hr, List.range_add, List.range_succ, gc_scan_append, gc_scan_append]
    apply gc_scan_mem
    have h1 := gc_scan_ready M e.gc_cursor j (List.range o) e [] (Or.inr h)
    have hl := gc_scan_queue_len M e.gc_cursor (List.range o) e []
    generalize gc_scan M e.gc_cursor (List.range o) e [] = res at h1 hl
    obtain ⟨e1, q⟩ := res
    simp only [List.length_nil, List.length_range, Nat.zero_add] at hl
    simp only [gc_scan]
    rw [if_neg (by omega)]
    rcases h1 with h1 | h1
    · generalize gc_visit M e1 ((e.gc_cursor + o) &&& ACCOUNT_IDX_MASK M) = v
      obtain ⟨e2, b⟩ := v
      cases b
      · exact h1
      · exact List.mem_append_left _ h1
    · rw [hj]
      have := gc_visit_ready M e1 j h1
      generalize gc_visit M e1 j = v at this
      obtain ⟨e2, b⟩ := v
      subst this
      simp
  refine ⟨?_, ?_⟩
  · rw [gc_used_after e hM hs j]; simp [hmem]
  · unfold garbage_collect_dust
    dsimp only
    generalize gc_scan M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e [] = res at hmem
    obtain ⟨e1, q⟩ := res
    exact List.length_pos_of_mem hmem

end ColadaEngine.Percolator
