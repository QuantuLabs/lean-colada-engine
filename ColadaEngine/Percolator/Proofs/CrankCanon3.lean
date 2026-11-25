/-
  `keeper_crank` (`colada.rs:1703`) keeps the canonical invariant for every state: the prologue
  (clock, sweep start, funding accrual, next rate, crank slot), the caller's best-effort fee, the
  sweep loop, the cursor write and the dust collection, composed. The visit of an occupied slot
  is a stated contract (`hvisit`), so that the theorem composes with the per-visit results.
-/
import ColadaEngine.Percolator.Proofs.CrankCanon2
import ColadaEngine.Percolator.Kani.FinalFMd

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal

/-- The fields `CanonInv` reads (accounts, bitmap, free list, aggregates, vault, insurance fund,
    parameters, cursors) are the same in `e` and `e'`. -/
def Same (e e' : RiskEngine) : Prop :=
  e'.accounts = e.accounts ∧ e'.used = e.used ∧ e'.next_free = e.next_free ∧
  e'.free_head = e.free_head ∧ e'.c_tot = e.c_tot ∧ e'.pnl_pos_tot = e.pnl_pos_tot ∧
  e'.total_open_interest = e.total_open_interest ∧ e'.net_lp_pos = e.net_lp_pos ∧
  e'.lp_sum_abs = e.lp_sum_abs ∧ e'.lp_max_abs = e.lp_max_abs ∧
  e'.num_used_accounts = e.num_used_accounts ∧ e'.vault = e.vault ∧
  e'.insurance_fund = e.insurance_fund ∧ e'.params = e.params ∧
  e'.crank_cursor = e.crank_cursor ∧ e'.gc_cursor = e.gc_cursor ∧ e'.liq_cursor = e.liq_cursor

theorem canon_same {M : Nat} {e e' : RiskEngine} (h : CanonInv M e) (hs : Same e e') :
    CanonInv M e' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hs
  obtain ⟨-, hcc, hgc, hlc⟩ := h.2.1
  exact KaniFM.canon_of_same h h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (by rw [h13]) (by rw [h14])
    (h15 ▸ hcc) (h16 ▸ hgc) (h17 ▸ hlc)

theorem slot_eq {e e1 : RiskEngine} {now : Nat}
    (h : KeeperLocal.set_current_slot_monotonic e now = .ok e1) : Same e e1 := by
  rw [keeper_set_current_slot_monotonic_copy_eq] at h
  unfold set_current_slot_monotonic at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem accrue_same {e e1 : RiskEngine} {now o : Nat} (h : accrue_funding e now o = .ok e1) :
    Same e e1 := by
  unfold accrue_funding at h
  repeat' (first | (dsimp only at h) | (split at h) | (cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) | (cases h))

theorem rate_same {e e1 : RiskEngine} {r : Int} (h : set_funding_rate_for_next_interval e r = .ok e1) :
    Same e e1 := by
  unfold set_funding_rate_for_next_interval at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The crank's best-effort fee (`fee_best_effortM`, under `tryR`): either nothing is written,
    or the state is the one `settle_maintenance_fee_best_effort_for_crank` returns. -/
theorem fee_tryR_cases {M i now : Nat} {E E1 : RiskEngine} {r : Except RiskError Unit}
    (h : (tryR (fee_best_effortM M i now)).exec E = (.ok r, E1)) :
    E1 = E ∨ ∃ p, Percolator.settle_maintenance_fee_best_effort_for_crank M E i now = .ok (E1, p) := by
  have ht : ∀ err, (throwR err : EngM Unit).exec E = (.error (.err err), E) := fun _ => rfl
  rw [exec_tryR] at h
  unfold fee_best_effortM at h
  rw [exec_bind, exec_get, keeper_settle_maintenance_fee_best_effort_for_crank_copy_eq] at h
  cases hs : Percolator.settle_maintenance_fee_best_effort_for_crank M E i now with
  | ok v =>
    obtain ⟨e', p⟩ := v
    simp only [hs, exec_set] at h
    cases h; exact Or.inr ⟨p, rfl⟩
  | error err =>
    simp only [hs, ht] at h
    cases h; exact Or.inl rfl

/-- The caller's fee keeps `CanonInv`: it only moves the caller's capital into the insurance
    fund, never its PnL or reserve (`FS.fee_best_effort_canonBut`). -/
theorem fee_canon {M i now p : Nat} {E E1 : RiskEngine} (hinv : CanonInv M E) (hu : is_used M E i = true)
    (h : Percolator.settle_maintenance_fee_best_effort_for_crank M E i now = .ok (E1, p)) :
    CanonInv M E1 := by
  obtain ⟨hb, -, hpnl, hres⟩ := FS.fee_best_effort_canonBut (FS.canonBut_of_canon hinv hu) hu h
  have hpa := hinv.2.2 i hu
  exact FS.canon_of_canonBut hb (by rw [hpnl, hres]; exact hpa.1) (by rw [hpnl]; exact hpa.2.1)

/-- The invariant the crank carries up to the end of its sweep loop: `CanonInv` and a predicate
    `R` chosen by the caller (the no-saturation and reserve conditions the visits need). -/
def CrankI (M : Nat) (R : RiskEngine → Prop) (e : RiskEngine) : Prop := CanonInv M e ∧ R e

theorem crankI_same {M : Nat} {R : RiskEngine → Prop} (hRs : ∀ e e', R e → Same e e' → R e')
    {e e' : RiskEngine} (hI : CrankI M R e) (hs : Same e e') : CrankI M R e' :=
  ⟨canon_same hI.1 hs, hRs e e' hI.2 hs⟩

theorem OkR_throw_bind {α β : Type} (err : RiskError) (f : α → EngM β) (E : RiskEngine)
    (P : β → RiskEngine → Prop) : OkR (throwR err >>= f) E P := by
  intro r e' hx; rw [exec_bind] at hx; cases hx

theorem OkR_ite {α : Type} (c : Prop) [Decidable c] (a b : EngM α) (E : RiskEngine)
    (P : α → RiskEngine → Prop) (ha : c → OkR a E P) (hb : ¬c → OkR b E P) :
    OkR (if c then a else b) E P := by
  by_cases hc : c
  · rw [if_pos hc]; exact ha hc
  · rw [if_neg hc]; exact hb hc

theorem OkR_pure_bind {α β : Type} (x : α) (f : α → EngM β) (E : RiskEngine)
    (P : β → RiskEngine → Prop) (h : OkR (f x) E P) : OkR (pure x >>= f) E P := by
  intro r e' hx; rw [exec_bind, exec_pure] at hx; exact h r e' hx

theorem OkR_liftStep_bind {β : Type} (g : RiskEngine → Result RiskEngine) (f : Unit → EngM β)
    (E : RiskEngine) (P : β → RiskEngine → Prop) (h : ∀ e1, g E = .ok e1 → OkR (f ()) e1 P) :
    OkR (liftStep g >>= f) E P := by
  refine OkR_bind _ _ _ _ (fun u E1 h1 => ?_)
  unfold liftStep at h1
  rw [exec_bind, exec_get] at h1
  cases hg : g E with
  | ok e1 => simp only [hg, exec_set] at h1; cases h1; exact h _ hg
  | error err =>
    have ht : (throwR err : EngM Unit).exec E = (.error (.err err), E) := rfl
    simp only [hg, ht] at h1; cases h1

theorem OkR_set_bind_I {β : Type} {M : Nat} {R : RiskEngine → Prop}
    (hRs : ∀ e e', R e → Same e e' → R e') {x : RiskEngine} {f : PUnit → EngM β} {E : RiskEngine}
    {P : β → RiskEngine → Prop} (hI : CrankI M R E) (hs : Same E x)
    (h : CrankI M R x → OkR (f ()) x P) : OkR (set x >>= f) E P :=
  OkR_set_bind _ _ _ _ (h (crankI_same hRs hI hs))

theorem OkR_fee_bind_I {β : Type} {M i now : Nat} {R : RiskEngine → Prop}
    (hRfee : ∀ e e' p, CanonInv M e → R e → is_used M e i = true →
      Percolator.settle_maintenance_fee_best_effort_for_crank M e i now = .ok (e', p) → R e')
    {f : Except RiskError Unit → EngM β} {E : RiskEngine} {P : β → RiskEngine → Prop}
    (hI : CrankI M R E) (hu : is_used M E i = true)
    (h : ∀ r E1, CrankI M R E1 → OkR (f r) E1 P) : OkR (tryR (fee_best_effortM M i now) >>= f) E P := by
  refine OkR_bind _ _ _ _ (fun r E1 h1 => h r E1 ?_)
  rcases fee_tryR_cases h1 with rfl | ⟨p, hp⟩
  · exact hI
  · exact ⟨fee_canon hI.1 hu hp, hRfee E E1 p hI.1 hI.2 hu hp⟩

theorem cursor_canon {M c : Nat} {E : RiskEngine} (h : CanonInv M E) (hc : c < M) :
    CanonInv M { E with crank_cursor := c } :=
  KaniFM.canon_of_same h rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hc h.2.1.2.2.1
    h.2.1.2.2.2

set_option hygiene false in
macro "kq_step" : tactic => `(tactic| first
  | (with_reducible refine OkR_throw_bind _ _ _ _)
  | (with_reducible refine OkR_ite _ _ _ _ _ (fun hcnd => ?_) (fun hcnd => ?_))
  | (with_reducible refine OkR_get_bind _ _ _ ?_)
  | (with_reducible refine OkR_pure_bind _ _ _ _ ?_)
  | (with_reducible refine OkR_liftStep_bind _ _ _ _ (fun e1 h1 => ?_)
     first
      | have hI1 : CrankI M R e1 := crankI_same hRs (by assumption) (slot_eq h1)
      | have hI1 : CrankI M R e1 := crankI_same hRs (by assumption) (accrue_same h1)
      | have hI1 : CrankI M R e1 := crankI_same hRs (by assumption) (rate_same h1))
  | (refine OkR_set_bind_I hRs (by assumption) (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun hI1 => ?_))
  | (with_reducible refine OkR_fee_bind_I (hRfee caller) (by assumption) (by simpa [keeper_is_used_copy_eq] using hcnd.2) (fun r E1 hI1 => ?_))
  | (show OkR (crank_loop _ _ _ _ _ _ >>= _) _ _
     refine OkR_bind _ _ _ _ (fun s Es hs => ?_)
     have hIs : CrankI M R Es := crank_loop_keeps M now o _ (CrankI M R)
       (fun idx s E hE => hvisit _ idx s E hE.1 hE.2) M _ _ (by assumption) s Es hs
     have hc := crank_loop_sweep_idx_lt _ _ _ _ hMk _ _ _ _ rfl rfl hs
     refine OkR_modify_bind _ _ _ _ ?_
     have hcur := cursor_canon hIs.1 hc
     have hPc : ({ Es with crank_cursor := usize_as_u16 s.idx } : RiskEngine).pnl_pos_tot ≤ U128_MAX :=
       hRP Es hIs.2
     refine OkR_ite _ _ _ _ _ (fun hsw => ?_) (fun hsw => ?_)
     · refine OkR_modify_bind _ _ _ _ ?_
       refine OkR_bind _ _ _ _ (fun n E7 h7 => ?_)
       refine OkR_get_bind _ _ _ ?_
       exact OkR_pure _ _ _ (fun hf => by rw [hsw] at hf; cases hf)
     · refine OkR_bind _ _ _ _ (fun n E7 h7 => ?_)
       have hE7 := gc_canon hcur hpow hM16 hPc n E7 h7
       refine OkR_get_bind _ _ _ ?_
       exact OkR_pure _ _ _ (fun _ => hE7)))

/-- **`keeper_crank` keeps the canonical invariant, for every state** (every `MAX_ACCOUNTS`,
    caller, slot, oracle and rate), on every successful run whose sweep does not complete in this
    call, given the per-visit contract `hvisit`.

    Hypotheses, each a real precondition:
    - `hpow`, `hM16`: `MAX_ACCOUNTS` is a power of two at most `u16::MAX` (the compile-time
      assertion the `ACCOUNT_IDX_MASK` wrap relies on, `colada.rs:41`; slots are `u16` indices).
    - `R` is the caller's no-saturation/reserve predicate, read only from the fields `CanonInv`
      reads (`hRs`: the prologue writes the clock, the funding index and rate, the crank slot and
      the sweep fields, none of which `R` sees), kept by the caller's best-effort fee (`hRfee`),
      and bounding `pnl_pos_tot` by `u128::MAX` (`hRP`, its Rust type; the dust collection
      needs it).
    - `hvisit`: a visit of an occupied slot (`crank_visit`, `colada.rs:1773–1858`: fee, funding,
      warmup, liquidation or force-realize, LP tracking) that succeeds keeps `CanonInv ∧ R`. This
      is where the liquidation's own theorem and the room for each PnL write are consumed.
    The sweep-completion step sets `lp_max_abs := lp_max_abs_sweep` (`colada.rs:1875`); there the
    LP maximum clause of `CanonInv` holds when the accumulator bounds every LP position, which
    `CanonInv` on the input does not state, so the statement is for a sweep that does not
    complete in this call. -/
theorem keeper_crank_canon {M caller now o : Nat} {rate : Int} {ap : Bool} (R : RiskEngine → Prop)
    (hpow : ∃ k, M = 2 ^ k) (hM16 : M ≤ U16_MAX)
    (hRs : ∀ e e', R e → Same e e' → R e')
    (hRfee : ∀ i e e' p, CanonInv M e → R e → is_used M e i = true →
      Percolator.settle_maintenance_fee_best_effort_for_crank M e i now = .ok (e', p) → R e')
    (hRP : ∀ e, R e → e.pnl_pos_tot ≤ U128_MAX)
    (hvisit : ∀ fra idx s e, CanonInv M e → R e →
      OkS (crank_visit M idx now o fra s) e (fun e' => CanonInv M e' ∧ R e'))
    {E : RiskEngine} (hinv : CanonInv M E) (hR : R E) :
    OkR (keeper_crank M caller now o rate ap) E
      (fun out E' => out.sweep_complete = false → CanonInv M E') := by
  have hI0 : CrankI M R E := ⟨hinv, hR⟩
  have hMk : MaxAccountsOk M := by
    obtain ⟨k, hk⟩ := hpow; exact ⟨k, hk, by unfold U16_MAX at hM16; omega⟩
  unfold keeper_crank
  simp only
  repeat' kq_step

end ColadaEngine.Percolator.FQ
