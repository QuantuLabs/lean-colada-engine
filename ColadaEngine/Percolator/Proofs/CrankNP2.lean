/-
  The keeper crank never panics, part 2: the loop counters stay below their widths, and the
  scanning loop of `keeper_crank` (`colada.rs:1765–1876`) never indexes outside the bitmap or
  the slab.
-/
import ColadaEngine.Percolator.Proofs.CrankNP

namespace ColadaEngine.Percolator
open KeeperLocal

namespace CrankNP
open KaniFB

set_option autoImplicit false

theorem NPQ_bind_ok {α β : Type} {Q : RiskEngine → Prop} {P : α → Prop} (m : EngM α)
    (f : α → EngM β) (e : RiskEngine) (hm : NPQ Q m e) (hok : OkPost m P)
    (hf : ∀ a e1, P a → Q e1 → NPQ Q (f a) e1) : NPQ Q (m >>= f) e := by
  intro r e' hx
  rw [exec_bind] at hx
  cases h1 : m.exec e with
  | mk r1 e1 =>
    rw [h1] at hx
    cases r1 with
    | ok a => exact hf a e1 (hok e a e1 h1) (hm _ _ h1).2 r e' hx
    | error x =>
      cases hx
      have hh := hm _ _ h1
      refine ⟨fun hp => hh.1 ?_, hh.2⟩
      cases hp; rfl

attribute [local irreducible] OkPost in
/-- One visit keeps every loop counter at most the number of accounts processed: it counts the
    account first, then bumps each counter at most once. -/
theorem crank_visit_cnt (M idx now_slot oracle_price : Nat) (fra : Bool) (s : CrankLoop)
    (hs : Cnt s) : OkPost (crank_visit M idx now_slot oracle_price fra s) Cnt := by
  simp only [crank_visit]
  repeat' first
    | (intro r hr)
    | (refine OkPost_bind' (OkPost_strict_chkU _ _) ?_)
    | (apply OkPost_bind; intro _)
    | (refine OkPost_ite' (fun hc => ?_) (fun hc => ?_))
    | split
    | (apply OkPost_pure; unfold Cnt at *; (try dsimp only at *); omega)

/-- A slot index inside the slab has its bitmap word inside the bitmap. -/
theorem block_lt (M idx : Nat) (h : idx < M) : idx >>> 6 < BITMAP_WORDS M := by
  rw [Nat.shiftRight_eq_div_pow]; unfold BITMAP_WORDS; omega

attribute [local irreducible] crank_visit in
/-- The scanning loop never panics: every bitmap word and slab entry it reads exists and no
    counter overflows, for any fuel, from any cursor inside the slab. -/
theorem crank_loop_NP (M now o : Nat) (fra : Bool) (p : RiskParams)
    (hb : p.liquidation_fee_bps ≤ 10000) (hn : InU 64 now) (ho : InU 64 o) (hM : 0 < M) :
    ∀ fuel (s : CrankLoop) (E : RiskEngine), Inv M p E → s.idx < M → Cnt s →
      NPQ (Inv M p) (crank_loop M now o fra fuel s) E := by
  intro fuel
  induction fuel with
  | zero => intro s E hE _ _; exact NPQ_pure _ _ hE
  | succ fuel ih =>
    intro s E hE hi hc
    simp only [crank_loop]
    refine NPQ_ite _ _ _ _ (fun _ => NPQ_pure _ _ hE) (fun hcond => ?_)
    have hap : s.accounts_processed < ACCOUNTS_PER_CRANK := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, Classical.not_not] at hcond
      exact hcond.1
    refine NPQ_usedWord_bind _ _ _ (by rw [hE.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact block_lt M _ hi) (fun w => ?_)
    have hrest : ∀ (s2 : CrankLoop) E2, Inv M p E2 → Cnt s2 →
        NPQ (Inv M p) (do
          let __do_lift ← get
          if (s.idx + 1) &&& ACCOUNT_IDX_MASK M = __do_lift.sweep_start_idx ∧ s2.slots_scanned > 0 then
            pure { s2 with idx := (s.idx + 1) &&& ACCOUNT_IDX_MASK M, sweep_complete := true }
          else crank_loop M now o fra fuel { s2 with idx := (s.idx + 1) &&& ACCOUNT_IDX_MASK M })
          E2 := by
      intro s2 E2 h2 hc2
      refine NPQ_get_bind _ _ ?_
      refine NPQ_ite _ _ _ _ (fun _ => NPQ_pure _ _ h2) (fun _ => ?_)
      exact ih _ _ h2 (mask_lt _ _ hM) hc2
    split
    · refine NPQ_bind_ok _ _ _ (crank_visit_NP M s.idx now o fra { s with slots_scanned := s.slots_scanned + 1 } p hb hn ho hi hc hap E hE)
        (crank_visit_cnt M s.idx now o fra { s with slots_scanned := s.slots_scanned + 1 } hc) ?_
      intro s2 E2 hc2 h2
      exact hrest s2 E2 h2 hc2
    · exact hrest { s with slots_scanned := s.slots_scanned + 1 } E hE hc

/-! ## Garbage collection (`colada.rs:1568–1640`) -/

theorem Inv_best (M idx now : Nat) (p : RiskParams) (e e' : RiskEngine) (q : Nat) (h : Inv M p e)
    (hn : now = e.current_slot)
    (he : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', q)) : Inv M p e' :=
  ⟨(pm_best_effort _ _ _ _ _ _ he).trans h.1,
    best_effort_maintenance_WF _ _ _ _ _ _ h.2 (by rw [hn]; exact h.2.2.2.2.1) he⟩

theorem Inv_fi (M idx : Nat) (p : RiskParams) (e : RiskEngine) (h : Inv M p e) (hi : idx < M) :
    Inv M p (setAcct e idx { acct e idx with funding_index := e.funding_index_qpb_e6 }) :=
  ⟨h.1, WF_funding_index M e idx h.2 (WF_idx M e idx h.2 hi)⟩

theorem Inv_pnl0 (M idx : Nat) (p : RiskParams) (e : RiskEngine) (h : Inv M p e) (hi : idx < M) :
    Inv M p (set_pnl e idx 0) :=
  ⟨h.1, set_pnl_WF M e idx 0 h.2 (WF_idx M e idx h.2 hi) (by unfold InI; decide)⟩

theorem Inv_used_lt (M idx : Nat) (p : RiskParams) (E : RiskEngine) (h : Inv M p E) (hi : idx < M) :
    idx >>> 6 < E.used.size := by
  rw [h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact block_lt M _ hi

set_option hygiene false in
macro "fkg_step" : tactic => `(tactic| first
  | (with_reducible refine NPQ_pure _ _ (by assumption))
  | (with_reducible refine NPQ_ite _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine NPQ_get_bind _ _ ?_)
  | (with_reducible refine NPQ_usedWord_bind _ _ _ (Inv_used_lt _ _ _ _ (by assumption) hi) (fun _ => ?_))
  | (with_reducible refine NPQ_accountAt_Inv _ _ _ _ _ hi (by assumption) (fun _ _ => ?_))
  | (with_reducible refine NPQ_set_bind _ _ _ (Inv_best _ _ _ _ _ _ _ (by assumption) rfl (by assumption)) (fun _ => ?_))
  | (with_reducible refine NPQ_set_bind _ _ _ (Inv_fi _ _ _ _ (by assumption) hi) (fun _ => ?_))
  | (with_reducible refine NPQ_set_bind _ _ _ (Inv_pnl0 _ _ _ _ (by assumption) hi) (fun _ => ?_))
  | (with_reducible refine NPQ_pure_bind' _ _ _ ?_)
  | (exact ih _ _ (by assumption))
  | split)

theorem NPQ_pure_bind' {α β : Type} {Q : RiskEngine → Prop} (a : α) (f : α → EngM β) (e : RiskEngine)
    (h : NPQ Q (f a) e) : NPQ Q (pure a >>= f) e := by
  intro r e' hx; rw [exec_bind, exec_pure] at hx; exact h r e' hx

/-- The dust scan never panics: every slot it reads is masked into the slab. -/
theorem gc_scan_NP (M start : Nat) (p : RiskParams) (hM : 0 < M) (l : List Nat) :
    ∀ (acc : List Nat) (E : RiskEngine), Inv M p E → NPQ (Inv M p) (gc_scan M start l acc) E := by
  induction l with
  | nil => intro acc E hE; exact NPQ_pure _ _ hE
  | cons offset rest ih =>
    intro acc E hE
    have hi : (start + offset) &&& ACCOUNT_IDX_MASK M < M := mask_lt _ _ hM
    simp only [gc_scan]
    repeat' fkg_step

theorem NPQ_weaken {α : Type} {Q R : RiskEngine → Prop} {m : EngM α} {e : RiskEngine}
    (h : NPQ Q m e) (hQR : ∀ e', Q e' → R e') : NPQ R m e :=
  fun r e' hx => ⟨(h r e' hx).1, hQR _ (h r e' hx).2⟩

theorem NPQ_and {α : Type} {Q R : RiskEngine → Prop} {m : EngM α} {e : RiskEngine}
    (h : NPQ Q m e) (hR : AllPost m e R) : NPQ (fun e' => Q e' ∧ R e') m e :=
  fun r e' hx => ⟨(h r e' hx).1, (h r e' hx).2, hR r e' hx⟩

theorem foldl_free_params (l : List Nat) : ∀ e : RiskEngine, (l.foldl free_slot e).params = e.params := by
  induction l with
  | nil => intro e; rfl
  | cons i rest ih => intro e; rw [List.foldl_cons, ih]; rfl

/-- `garbage_collect_dust` (`colada.rs:1568`) never panics on a well-formed engine and keeps it
    well formed with the same parameters. -/
theorem gc_NP (M : Nat) (hMk : MaxAccountsOk M) (p : RiskParams) (E : RiskEngine) (hE : Inv M p E) :
    NPQ (Inv M p) (garbage_collect_dust M) E := by
  have hM : 0 < M := by obtain ⟨k, rfl, _⟩ := hMk; exact Nat.two_pow_pos k
  have h1 : NPQ (fun e => e.params = p) (garbage_collect_dust M) E := by
    unfold garbage_collect_dust
    refine NPQ_get_bind _ _ ?_
    refine NPQ_bind _ _ _ (NPQ_weaken (gc_scan_NP M _ p hM _ _ E hE) (fun _ h => h.1)) ?_
    intro l E1 h1
    refine NPQ_modify_bind _ _ _ h1 (fun h2 => ?_)
    refine NPQ_modify_bind _ _ _ (by rw [foldl_free_params]; exact h2) (fun h3 => ?_)
    exact NPQ_pure _ _ h3
  exact NPQ_weaken (NPQ_and h1 (gc_WF M hMk E hE.2)) (fun _ h => ⟨h.1, h.2⟩)

end CrankNP

end ColadaEngine.Percolator
