/-
  Harness 72 (`crank_bounds_respected`, kani.rs:3614), loop step: the scanning loop of
  `keeper_crank` (`colada.rs:1765–1876`) either completes a sweep or ends on another slot than
  the one it started from; with at most `ACCOUNTS_PER_CRANK` slots it always completes a sweep.
-/
import ColadaEngine.Percolator.Kani.FinalFKb

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFK

set_option autoImplicit false

/-- `c + n` taken modulo the slab size is another slot than `c` when `0 < n < M`. -/
theorem mod_shift_ne (M c n : Nat) (hc : c < M) (h1 : 0 < n) (h2 : n < M) : (c + n) % M ≠ c := by
  by_cases h : c + n < M
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- The loop invariant: the cursor is `c` moved by the slots scanned; at most one account per
    scanned slot; fuel for the rest of the slab; no sweep completed yet; and the sweep's
    starting slot `S` is `k ≥ 1` slots ahead, within the slots left to scan. -/
def LoopI (M c S fuel : Nat) (s : CrankLoop) : Prop :=
  s.idx < M ∧ s.idx = (c + s.slots_scanned) % M ∧ s.accounts_processed ≤ s.slots_scanned ∧
  M ≤ fuel + s.slots_scanned ∧ s.sweep_complete = false ∧
  ∃ k, 1 ≤ k ∧ s.slots_scanned + k ≤ M ∧ (s.idx + k) % M = S

/-- What the loop returns: a completed sweep, or a cursor on another slot after scanning at
    least `ACCOUNTS_PER_CRANK` slots (fewer than the slab). -/
def LoopOut (M c : Nat) (r : CrankLoop) : Prop :=
  r.idx < M ∧ (r.sweep_complete = true ∨
    (r.idx ≠ c ∧ ACCOUNTS_PER_CRANK ≤ r.slots_scanned ∧ r.slots_scanned < M))

attribute [local irreducible] OkPost in
/-- A visit never sets the loop's sweep-complete flag. -/
theorem crank_visit_sc (M idx now_slot oracle_price : Nat) (fra : Bool) (s : CrankLoop) :
    OkPost (crank_visit M idx now_slot oracle_price fra s) (fun r => r.sweep_complete = s.sweep_complete) := by
  simp only [crank_visit]
  repeat' first
    | (intro r hr)
    | (refine OkPost_bind' (OkPost_strict_chkU _ _) ?_)
    | (apply OkPost_bind; intro _)
    | (refine OkPost_ite' (fun hc => ?_) (fun hc => ?_))
    | split
    | (apply OkPost_pure; rfl)

theorem usedWord_state (b : Nat) (E E' : RiskEngine) (w : Nat)
    (h : (usedWord b).exec E = (.ok w, E')) : E' = E := by
  unfold usedWord at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  split at h
  · rw [exec_pure] at h; cases h; rfl
  · cases h

attribute [local irreducible] crank_visit in
theorem crank_loop_out (M now o : Nat) (fra : Bool) (hM : MaxAccountsOk M) (c S : Nat)
    (hc : c < M) : ∀ fuel (s : CrankLoop) (E : RiskEngine), E.sweep_start_idx = S →
      LoopI M c S fuel s → OkSt (crank_loop M now o fra fuel s) E (fun r _ => LoopOut M c r) := by
  have hpos : 0 < M := by obtain ⟨k, rfl, _⟩ := hM; exact Nat.two_pow_pos k
  intro fuel
  induction fuel with
  | zero =>
    intro s E _ hI
    obtain ⟨_, _, _, hf, _, k, hk1, hk2, _⟩ := hI
    omega
  | succ fuel ih =>
    intro s E hS hI
    obtain ⟨hlt, hidx, hap, hf, hsc, k, hk1, hk2, hk⟩ := hI
    simp only [crank_loop]
    refine OkSt_ite _ _ _ _ _ (fun hx => ?_) (fun hx => ?_)
    · refine OkSt_pure _ _ _ ⟨hlt, Or.inr ⟨?_, ?_, ?_⟩⟩
      · rw [hidx]
        have : ¬ s.slots_scanned < M ∨ ¬ s.accounts_processed < ACCOUNTS_PER_CRANK := by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hx; omega
        unfold ACCOUNTS_PER_CRANK at *
        exact mod_shift_ne M c _ hc (by omega) (by omega)
      · simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hx
        unfold ACCOUNTS_PER_CRANK at *; omega
      · omega
    have hstep : (s.idx + 1) &&& ACCOUNT_IDX_MASK M = (s.idx + 1) % M := mask_succ M hM s.idx
    have hrest : ∀ (s2 : CrankLoop) E2, E2.sweep_start_idx = S →
        s2.slots_scanned = s.slots_scanned + 1 → s2.accounts_processed ≤ s2.slots_scanned →
        s2.sweep_complete = false →
        OkSt (do
          let __do_lift ← get
          if (s.idx + 1) &&& ACCOUNT_IDX_MASK M = __do_lift.sweep_start_idx ∧ s2.slots_scanned > 0 then
            pure { s2 with idx := (s.idx + 1) &&& ACCOUNT_IDX_MASK M, sweep_complete := true }
          else crank_loop M now o fra fuel { s2 with idx := (s.idx + 1) &&& ACCOUNT_IDX_MASK M })
          E2 (fun r _ => LoopOut M c r) := by
      intro s2 E2 h2 hsc2 hap2 hcomp2
      refine OkSt_get_bind _ _ _ ?_
      refine OkSt_ite _ _ _ _ _ (fun _ => OkSt_pure _ _ _ ⟨mask_lt _ _ hpos, Or.inl rfl⟩) (fun hne => ?_)
      refine ih _ E2 h2 ⟨?_, ?_, hap2, ?_, hcomp2, k - 1, ?_, ?_, ?_⟩
      · show (s.idx + 1) &&& ACCOUNT_IDX_MASK M < M
        exact mask_lt _ _ hpos
      · show (s.idx + 1) &&& ACCOUNT_IDX_MASK M = (c + s2.slots_scanned) % M
        rw [hstep, hsc2, hidx, Nat.mod_add_mod, Nat.add_assoc]
      · show M ≤ fuel + s2.slots_scanned; omega
      · have hk1' : k ≠ 1 := by
          intro h1; subst h1
          apply hne
          refine ⟨?_, by omega⟩
          rw [hstep, h2, ← hk]
        omega
      · show s2.slots_scanned + (k - 1) ≤ M; omega
      · show (((s.idx + 1) &&& ACCOUNT_IDX_MASK M) + (k - 1)) % M = S
        rw [hstep, Nat.mod_add_mod, ← hk]
        congr 1; omega
    refine OkSt_bind _ _ _ _ (fun w E1 hw => ?_)
    have hE1 : E1 = E := usedWord_state _ _ _ _ hw
    subst E1
    split
    · refine OkSt_bind _ _ _ _ (fun s2 E2 hx2 => ?_)
      have hS2 : E2.sweep_start_idx = S := crank_visit_S M s.idx now o fra _ S E hS _ _ hx2
      have hk2' := crank_visit_keeps M s.idx now o fra { s with slots_scanned := s.slots_scanned + 1 } E s2 E2 hx2
      obtain ⟨_, hsc2, hap2'⟩ := hk2'
      have hcomp : s2.sweep_complete = false := by
        rw [crank_visit_sc M s.idx now o fra _ E s2 E2 hx2]; exact hsc
      exact hrest s2 E2 hS2 hsc2 (by rw [hap2', hsc2]; show s.accounts_processed + 1 ≤ s.slots_scanned + 1; omega) hcomp
    · exact hrest { s with slots_scanned := s.slots_scanned + 1 } E hS rfl
        (by show s.accounts_processed ≤ s.slots_scanned + 1; omega) hsc

theorem OkSt_pure_bind' {α β : Type} (a : α) (f : α → EngM β) (E : RiskEngine) (P : β → RiskEngine → Prop)
    (h : OkSt (f a) E P) : OkSt (pure a >>= f) E P := by
  intro b e' hx; rw [exec_bind, exec_pure] at hx; exact h b e' hx

theorem OkSt_liftStep_bind {β : Type} (g : RiskEngine → Result RiskEngine) (f : Unit → EngM β)
    (E : RiskEngine) (P : β → RiskEngine → Prop) (h : ∀ E1, g E = .ok E1 → OkSt (f ()) E1 P) :
    OkSt (liftStep g >>= f) E P :=
  OkSt_bind _ _ _ _ (fun _ E1 h1 => h E1 (liftStep_exec_ok _ _ _ _ h1))

theorem tryR_fee_frame (M idx now : Nat) (E E1 : RiskEngine) (r : Except RiskError Unit)
    (h : (tryR (fee_best_effortM M idx now)).exec E = (.ok r, E1)) :
    E1.crank_cursor = E.crank_cursor ∧ E1.sweep_start_idx = E.sweep_start_idx := by
  rw [exec_tryR] at h
  cases hm : (fee_best_effortM M idx now).exec E with
  | mk r1 s =>
    rw [hm] at h
    have k : s = E1 := by
      cases r1 with
      | ok a => cases h; rfl
      | error x => cases x with
        | err x => cases h; rfl
        | panic => cases h
    subst k
    exact ⟨CrankNP.fee_cursor M idx now E _ _ hm, fee_S M idx now _ E rfl _ _ hm⟩

/-- The sweep's starting slot `S` is `k` slots ahead of the cursor `c`, for some `1 ≤ k ≤ M`. -/
theorem ahead (M c S : Nat) (hc : c < M) (hS : S < M) : ∃ k, 1 ≤ k ∧ k ≤ M ∧ (c + k) % M = S := by
  by_cases h : c < S
  · exact ⟨S - c, by omega, by omega, by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  · refine ⟨S + M - c, by omega, by omega, ?_⟩
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem k72_loop {β : Type} (M now o : Nat) (fra : Bool) (hMk : MaxAccountsOk M) (c S : Nat)
    (hc : c < M) (hS : S < M) (f : CrankLoop → EngM β) (E : RiskEngine) (P : β → RiskEngine → Prop)
    (hP : E.crank_cursor = c ∧ E.sweep_start_idx = S) (h : ∀ r E2, LoopOut M c r → OkSt (f r) E2 P) :
    OkSt (crank_loop M now o fra M
      { idx := E.crank_cursor, slots_scanned := 0, accounts_processed := 0,
        liq_budget := LIQ_BUDGET_PER_CRANK, force_realize_budget := FORCE_REALIZE_BUDGET_PER_CRANK,
        num_liquidations := 0, num_liq_errors := 0, force_realize_closed := 0,
        force_realize_errors := 0, sweep_complete := false } >>= f) E P := by
  refine OkSt_bind _ _ _ _ (fun r E2 h2 => h r E2 ?_)
  obtain ⟨k, hk1, hk2, hk⟩ := ahead M c S hc hS
  refine crank_loop_out M now o fra hMk c S hc M _ E hP.2 ?_ r E2 h2
  refine ⟨?_, ?_, Nat.le_refl 0, ?_, rfl, k, hk1, ?_, ?_⟩
  · show E.crank_cursor < M; rw [hP.1]; exact hc
  · show E.crank_cursor = (c + 0) % M; rw [hP.1, Nat.add_zero, Nat.mod_eq_of_lt hc]
  · show M ≤ M + 0; omega
  · show 0 + k ≤ M; omega
  · show (E.crank_cursor + k) % M = S; rw [hP.1]; exact hk

set_option hygiene false in
macro "k72_step" : tactic => `(tactic| first
  | (with_reducible refine OkSt_throw_bind _ _ _ _)
  | (with_reducible refine OkSt_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine OkSt_get_bind _ _ _ ?_)
  | (with_reducible refine OkSt_set_bind _ _ _ _ ?_)
  | (with_reducible refine OkSt_modify_bind _ _ _ _ ?_)
  | (with_reducible refine OkSt_pure_bind' _ _ _ _ ?_)
  | (with_reducible refine OkSt_liftStep_bind _ _ _ _ (fun E1 h1 => ?_)
     first
      | (obtain ⟨hP1, hP2⟩ := hP; have hP : E1.crank_cursor = c ∧ E1.sweep_start_idx = S :=
           ⟨(CrankNP.cur_set_slot _ _ _ h1).trans hP1, (s_set_slot _ _ _ h1).trans hP2⟩)
      | (obtain ⟨hP1, hP2⟩ := hP; have hP : E1.crank_cursor = c ∧ E1.sweep_start_idx = S :=
           ⟨(CrankNP.cur_accrue _ _ _ _ h1).trans hP1, (s_accrue _ _ _ _ h1).trans hP2⟩)
      | (obtain ⟨hP1, hP2⟩ := hP; have hP : E1.crank_cursor = c ∧ E1.sweep_start_idx = S :=
           ⟨(CrankNP.cur_rate _ _ _ h1).trans hP1, (s_rate _ _ _ h1).trans hP2⟩))
  | (with_reducible refine OkSt_bind (tryR (fee_best_effortM _ _ _)) _ _ _ (fun r E1 h1 => ?_)
     obtain ⟨hP1, hP2⟩ := hP
     have hP : E1.crank_cursor = c ∧ E1.sweep_start_idx = S :=
       ⟨(tryR_fee_frame _ _ _ _ _ _ h1).1.trans hP1, (tryR_fee_frame _ _ _ _ _ _ h1).2.trans hP2⟩)
  | (with_reducible refine k72_loop _ _ _ _ hMk _ _ hc hS _ _ _ hP (fun r E2 hL => ?_))
  | (with_reducible refine OkSt_bind (garbage_collect_dust _) _ _ _ (fun n E7 h7 => ?_)
     have hg := gc_cursor_frame _ _ _ _ h7)
  | split)

/-- **Harness 72, cursor advance and non-vacuity.** Every successful keeper crank either
    completes a full sweep or leaves the crank cursor on another slot than where it started: the
    crank always makes progress, so repeated cranks visit every account. When the slab has at
    most `ACCOUNTS_PER_CRANK` (256) slots, every crank completes a sweep (the harness's
    single-account engine, `MAX_ACCOUNTS = 4`). Hypotheses: `hMk` the compile-time
    `MAX_ACCOUNTS` assertion (colada.rs:41); `hc`, `hS` the crank cursor and the sweep start are
    slots of the slab (`RiskEngine::new` sets both to 0; the crank writes only masked slot
    indices into them, `keeper_crank_cursor`). -/
theorem keeper_crank_progress (M caller now o : Nat) (rate : Int) (ap : Bool) (hMk : MaxAccountsOk M)
    (e : RiskEngine) (hc : e.crank_cursor < M) (hS : e.sweep_start_idx < M) :
    OkSt (keeper_crank M caller now o rate ap) e (fun out e' =>
      (e'.crank_cursor ≠ e.crank_cursor ∨ out.sweep_complete = true) ∧
      (M ≤ ACCOUNTS_PER_CRANK → out.sweep_complete = true)) := by
  generalize hcv : e.crank_cursor = c at hc ⊢
  generalize hsv : e.sweep_start_idx = S at hS
  have hP : e.crank_cursor = c ∧ e.sweep_start_idx = S := ⟨hcv, hsv⟩
  clear hcv hsv
  unfold keeper_crank
  simp only
  repeat' k72_step
  all_goals
    apply OkSt_pure
    (try dsimp only)
    refine ⟨?_, fun hM256 => ?_⟩
    · rcases hL with ⟨hlt, hsc | ⟨hne, _, _⟩⟩
      · exact Or.inr hsc
      · refine Or.inl ?_
        rw [hg]
        show usize_as_u16 r.idx ≠ c
        rw [usize_as_u16_lt _ _ hMk hlt]; exact hne
    · rcases hL with ⟨_, hsc | ⟨_, h1, h2⟩⟩
      · exact hsc
      · exfalso; unfold ACCOUNTS_PER_CRANK at *; omega

end KaniFK

end ColadaEngine.Percolator
