/-
  The crank's dust collection (`garbage_collect_dust`, `colada.rs:1568`, as `keeper_crank` runs
  it in `EngM`) is, on every successful run, the pure dust collection of `Fees.lean`; hence it
  keeps the canonical invariant for every state.
-/
import ColadaEngine.Percolator.Proofs.CrankCanon

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal

/-- Every successful run of `m` from `E` returns a value and a state related by `P`. -/
def OkR {α : Type} (m : EngM α) (E : RiskEngine) (P : α → RiskEngine → Prop) : Prop :=
  ∀ a E', m.exec E = (.ok a, E') → P a E'

theorem exec_panic {α : Type} (E : RiskEngine) : (panicM : EngM α).exec E = (.error .panic, E) := rfl

theorem OkR_mono {α : Type} {m : EngM α} {E : RiskEngine} {P Q : α → RiskEngine → Prop}
    (h : OkR m E P) (hPQ : ∀ a E', P a E' → Q a E') : OkR m E Q :=
  fun a E' hx => hPQ a E' (h a E' hx)

theorem OkR_pure {α : Type} (a : α) (E : RiskEngine) (P : α → RiskEngine → Prop) (h : P a E) :
    OkR (pure a) E P := by
  intro b E' hx; rw [exec_pure] at hx; cases hx; exact h

theorem OkR_bind {α β : Type} (m : EngM α) (f : α → EngM β) (E : RiskEngine)
    (P : β → RiskEngine → Prop)
    (h : ∀ a E1, m.exec E = (.ok a, E1) → OkR (f a) E1 P) : OkR (m >>= f) E P := by
  intro b E' hx
  rw [exec_bind] at hx
  cases h1 : m.exec E with
  | mk r1 e1 =>
    rw [h1] at hx
    cases r1 with
    | ok a => exact h a e1 h1 b E' hx
    | error x => simp at hx

theorem OkR_get_bind {β : Type} (f : RiskEngine → EngM β) (E : RiskEngine) (P : β → RiskEngine → Prop)
    (h : OkR (f E) E P) : OkR (get >>= f) E P := by
  intro r e' hx; rw [exec_bind, exec_get] at hx; exact h r e' hx

theorem OkR_set_bind {β : Type} (x : RiskEngine) (f : PUnit → EngM β) (E : RiskEngine)
    (P : β → RiskEngine → Prop) (h : OkR (f ()) x P) : OkR (set x >>= f) E P := by
  intro r e' hy; rw [exec_bind, exec_set] at hy; exact h r e' hy

theorem usedWord_exec {b w : Nat} {E E1 : RiskEngine} (h : (usedWord b).exec E = (.ok w, E1)) :
    E1 = E ∧ E.used[b]? = some w := by
  unfold usedWord at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  split at h
  · rename_i w' hw; rw [exec_pure] at h; cases h; exact ⟨rfl, hw⟩
  · rw [exec_panic] at h; cases h

theorem accountAt_exec {i : Nat} {a : Account} {E E1 : RiskEngine}
    (h : (accountAt i).exec E = (.ok a, E1)) : E1 = E ∧ E.accounts[i]? = some a := by
  unfold accountAt at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  split at h
  · rename_i a' ha; rw [exec_pure] at h; cases h; exact ⟨rfl, ha⟩
  · rw [exec_panic] at h; cases h

theorem OkR_usedWord_bind {β : Type} (b : Nat) (f : Nat → EngM β) (E : RiskEngine)
    (P : β → RiskEngine → Prop) (h : ∀ w, E.used[b]? = some w → OkR (f w) E P) :
    OkR (usedWord b >>= f) E P := by
  refine OkR_bind _ _ _ _ (fun w E1 h1 => ?_)
  obtain ⟨rfl, hw⟩ := usedWord_exec h1
  exact h w hw

theorem OkR_accountAt_bind {β : Type} (i : Nat) (f : Account → EngM β) (E : RiskEngine)
    (P : β → RiskEngine → Prop) (h : ∀ a, E.accounts[i]? = some a → OkR (f a) E P) :
    OkR (accountAt i >>= f) E P := by
  refine OkR_bind _ _ _ _ (fun a E1 h1 => ?_)
  obtain ⟨rfl, ha⟩ := accountAt_exec h1
  exact h a ha

theorem getD_of_some {xs : Array Nat} {b w : Nat} (h : xs[b]? = some w) : xs.getD b 0 = w := by
  simp only [Array.getD_eq_getD_getElem?, h, Option.getD_some]

theorem acct_of_some {E : RiskEngine} {i : Nat} {a : Account} (h : E.accounts[i]? = some a) :
    acct E i = a := by
  unfold acct; simp only [Array.getD_eq_getD_getElem?, h, Option.getD_some]

theorem isDust_false_iff (a : Account) : isDust a = false ↔
    (a.position_size ≠ 0 ∨ a.capital ≠ 0 ∨ a.reserved_pnl ≠ 0 ∨ a.pnl > 0 ∨ a.fee_credits > 0) := by
  unfold isDust
  by_cases h1 : a.position_size = 0 <;> by_cases h2 : a.capital = 0 <;>
    by_cases h3 : a.reserved_pnl = 0 <;> by_cases h4 : a.pnl > 0 <;> by_cases h5 : a.fee_credits > 0 <;>
    simp [h1, h2, h3, h4, h5]

/-- The crank's dust scan (`colada.rs:1578–1634`, `KeeperLocal.gc_scan`) on every successful
    run returns exactly the queue and state of the pure scan `gc_scan` (`Fees.lean`): the slab
    and bitmap reads that would panic are in bounds on a successful run, and every other step is
    the same. -/
theorem gc_scan_ok_eq (M start : Nat) : ∀ (offs acc : List Nat) (E : RiskEngine),
    OkR (KeeperLocal.gc_scan M start offs acc) E
      (fun q E' => Percolator.gc_scan M start offs E acc = (E', q)) := by
  intro offs
  induction offs with
  | nil => intro acc E; exact OkR_pure _ _ _ rfl
  | cons o rest ih =>
    intro acc E
    simp only [KeeperLocal.gc_scan]
    split
    · rename_i hb
      refine OkR_pure _ _ _ ?_
      simp only [Percolator.gc_scan, hb, ↓reduceIte]
    rename_i hb
    refine OkR_usedWord_bind _ _ _ _ (fun w hw => ?_)
    split
    · rename_i hz
      refine OkR_mono (ih acc E) (fun q E' h => ?_)
      rw [← h]
      simp only [Percolator.gc_scan, hb, gc_visit, getD_of_some hw, hz, ↓reduceIte, Bool.false_eq_true]
    rename_i hz
    refine OkR_accountAt_bind _ _ _ _ (fun a ha => ?_)
    split
    · rename_i hl
      refine OkR_mono (ih acc E) (fun q E' h => ?_)
      rw [← h]
      simp only [Percolator.gc_scan, hb, gc_visit, getD_of_some hw, hz, ↓reduceIte,
        acct_of_some ha, hl, Bool.false_eq_true]
    rename_i hl
    refine OkR_get_bind _ _ _ ?_
    split
    all_goals
      rename_i heq
      rw [keeper_settle_maintenance_fee_best_effort_for_crank_copy_eq] at heq
      try refine OkR_set_bind _ _ _ _ ?_
      refine OkR_accountAt_bind _ _ _ _ (fun a2 ha2 => ?_)
      try (have h22 : a2 = a := by rw [ha] at ha2; exact (Option.some.inj ha2).symm
           subst h22)
      split
      · rename_i hd
        refine OkR_mono (ih acc _) (fun q E' h => ?_)
        rw [← h]
        have hd' : isDust a2 = false := by simpa using hd
        rw [isDust_false_iff] at hd'
        simp only [Percolator.gc_scan, hb, gc_visit, getD_of_some hw, hz, ↓reduceIte,
          acct_of_some ha, hl, Bool.false_eq_true, swallowState, heq, acct_of_some ha2, hd']
      rename_i hd
      have hd' : isDust a2 = true := by simpa using hd
      have hnd : ¬(a2.position_size ≠ 0 ∨ a2.capital ≠ 0 ∨ a2.reserved_pnl ≠ 0 ∨ a2.pnl > 0 ∨
          a2.fee_credits > 0) := by
        rw [← isDust_false_iff, hd']; decide
      refine OkR_get_bind _ _ _ ?_
      split
      · rename_i hf
        refine OkR_set_bind _ _ _ _ ?_
        refine OkR_get_bind _ _ _ ?_
        split
        · rename_i hp
          refine OkR_set_bind _ _ _ _ ?_
          refine OkR_mono (ih _ _) (fun q E' h => ?_)
          rw [← h]
          simp only [keeper_acct_copy_eq, keeper_setAcct_copy_eq, keeper_set_pnl_copy_eq,
            acct_of_some ha2] at hf hp ⊢
          simp only [Percolator.gc_scan, hb, gc_visit, getD_of_some hw, hz, ↓reduceIte,
            acct_of_some ha, hl, Bool.false_eq_true, swallowState, heq, acct_of_some ha2, hnd,
            gc_snap_and_writeoff, hf, hp, ne_eq, not_false_eq_true, not_true_eq_false]
        · rename_i hp
          refine OkR_mono (ih _ _) (fun q E' h => ?_)
          rw [← h]
          simp only [keeper_acct_copy_eq, keeper_setAcct_copy_eq, keeper_set_pnl_copy_eq,
            acct_of_some ha2] at hf hp ⊢
          simp only [Percolator.gc_scan, hb, gc_visit, getD_of_some hw, hz, ↓reduceIte,
            acct_of_some ha, hl, Bool.false_eq_true, swallowState, heq, acct_of_some ha2, hnd,
            gc_snap_and_writeoff, hf, hp, ne_eq, not_false_eq_true, not_true_eq_false]
      · rename_i hf
        refine OkR_get_bind _ _ _ ?_
        split
        · rename_i hp
          refine OkR_set_bind _ _ _ _ ?_
          refine OkR_mono (ih _ _) (fun q E' h => ?_)
          rw [← h]
          simp only [keeper_acct_copy_eq, keeper_setAcct_copy_eq, keeper_set_pnl_copy_eq,
            acct_of_some ha2] at hf hp ⊢
          simp only [Percolator.gc_scan, hb, gc_visit, getD_of_some hw, hz, ↓reduceIte,
            acct_of_some ha, hl, Bool.false_eq_true, swallowState, heq, acct_of_some ha2, hnd,
            gc_snap_and_writeoff, hf, hp, ne_eq, not_false_eq_true, not_true_eq_false]
        · rename_i hp
          refine OkR_mono (ih _ _) (fun q E' h => ?_)
          rw [← h]
          simp only [keeper_acct_copy_eq, keeper_setAcct_copy_eq, keeper_set_pnl_copy_eq,
            acct_of_some ha2] at hf hp ⊢
          simp only [Percolator.gc_scan, hb, gc_visit, getD_of_some hw, hz, ↓reduceIte,
            acct_of_some ha, hl, Bool.false_eq_true, swallowState, heq, acct_of_some ha2, hnd,
            gc_snap_and_writeoff, hf, hp, ne_eq, not_false_eq_true, not_true_eq_false]

theorem OkR_modify_bind {β : Type} (g : RiskEngine → RiskEngine) (f : PUnit → EngM β) (E : RiskEngine)
    (P : β → RiskEngine → Prop) (h : OkR (f ()) (g E) P) : OkR (modify g >>= f) E P := by
  intro r e' hx; rw [exec_bind] at hx; exact h r e' hx

/-- The crank's dust collection (`KeeperLocal.garbage_collect_dust`, `colada.rs:1568`) on every
    successful run is the pure `garbage_collect_dust` of `Fees.lean`: same state, same count. -/
theorem gc_ok_eq (M : Nat) (E : RiskEngine) :
    OkR (KeeperLocal.garbage_collect_dust M) E
      (fun n E' => Percolator.garbage_collect_dust M E = (E', n)) := by
  unfold KeeperLocal.garbage_collect_dust
  refine OkR_get_bind _ _ _ ?_
  refine OkR_bind _ _ _ _ (fun q E1 h1 => ?_)
  have hq := gc_scan_ok_eq M E.gc_cursor _ [] E q E1 h1
  refine OkR_modify_bind _ _ _ _ ?_
  refine OkR_modify_bind _ _ _ _ ?_
  refine OkR_pure _ _ _ ?_
  simp only [Percolator.garbage_collect_dust, hq, keeper_free_slot_copy_eq]

/-- The fields of the canonical invariant's cursor part that dust collection does not write. -/
def GcFr (e e' : RiskEngine) : Prop :=
  e'.params = e.params ∧ e'.crank_cursor = e.crank_cursor ∧ e'.liq_cursor = e.liq_cursor

theorem GcFr.trans {a b c : RiskEngine} (h1 : GcFr a b) (h2 : GcFr b c) : GcFr a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem gcFr_setAcct (e : RiskEngine) (i : Nat) (a : Account) : GcFr e (setAcct e i a) :=
  ⟨rfl, rfl, rfl⟩

theorem gcFr_charge (e : RiskEngine) (idx now dt : Nat) :
    GcFr e (charge_maintenance_fee e idx now dt).1 := by
  unfold charge_maintenance_fee set_capital; dsimp only; split <;> exact ⟨rfl, rfl, rfl⟩

theorem gcFr_visit (M : Nat) (e : RiskEngine) (idx : Nat) : GcFr e (gc_visit M e idx).1 := by
  unfold gc_visit
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  split
  · exact ⟨rfl, rfl, rfl⟩
  have h1 : GcFr e (swallowState (settle_maintenance_fee_best_effort_for_crank M e idx e.current_slot) e) := by
    unfold swallowState settle_maintenance_fee_best_effort_for_crank
    split
    · rename_i e' p heq
      split at heq
      · cases heq
      · dsimp only at heq
        split at heq
        · cases heq; exact ⟨rfl, rfl, rfl⟩
        · injection heq with heq
          have h1 := congrArg Prod.fst heq
          simp only at h1
          rw [← h1]; exact gcFr_charge _ _ _ _
    · exact ⟨rfl, rfl, rfl⟩
  generalize swallowState (settle_maintenance_fee_best_effort_for_crank M e idx e.current_slot) e = e1 at h1
  split
  · exact h1
  · refine h1.trans ?_
    unfold gc_snap_and_writeoff
    dsimp only
    split <;> split <;> exact ⟨rfl, rfl, rfl⟩

theorem gcFr_scan (M start : Nat) : ∀ (offs : List Nat) (e : RiskEngine) (q : List Nat),
    GcFr e (Percolator.gc_scan M start offs e q).1 := by
  intro offs
  induction offs with
  | nil => intro e q; exact ⟨rfl, rfl, rfl⟩
  | cons o rest ih =>
    intro e q
    simp only [Percolator.gc_scan]
    split
    · exact ⟨rfl, rfl, rfl⟩
    have h1 := gcFr_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M)
    generalize gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v at h1
    obtain ⟨e1, b⟩ := v
    exact h1.trans (ih e1 _)

theorem gcFr_foldl : ∀ (q : List Nat) (e : RiskEngine), GcFr e (q.foldl Percolator.free_slot e) := by
  intro q
  induction q with
  | nil => intro e; exact ⟨rfl, rfl, rfl⟩
  | cons i t ih => intro e; rw [List.foldl_cons]; exact GcFr.trans ⟨rfl, rfl, rfl⟩ (ih _)

theorem gcFr_gc (M : Nat) (e : RiskEngine) : GcFr e (Percolator.garbage_collect_dust M e).1 := by
  unfold Percolator.garbage_collect_dust
  dsimp only
  have h1 := gcFr_scan M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e []
  generalize Percolator.gc_scan M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e [] = res at h1
  obtain ⟨e1, q⟩ := res
  exact h1.trans (GcFr.trans ⟨rfl, rfl, rfl⟩ (gcFr_foldl q _))

/-- **Dust collection keeps the canonical invariant, for every state.** Every successful run of
    the crank's `garbage_collect_dust` (`colada.rs:1568`) from a state satisfying `CanonInv`
    ends in one: fees move capital to the insurance fund, negative PnL of empty accounts is
    written off, and only accounts holding nothing are freed (the slab structure, the free list
    and every aggregate stay exact). Hypotheses: `MAX_ACCOUNTS` is a power of two at most
    `u16::MAX` (the compile-time assertions, `colada.rs:41`) and `pnl_pos_tot` fits in a `u128`
    (its Rust type). -/
theorem gc_canon {M : Nat} {E : RiskEngine} (hinv : CanonInv M E) (hpow : ∃ k, M = 2 ^ k)
    (hM : M ≤ U16_MAX) (hP : E.pnl_pos_tot ≤ U128_MAX) :
    OkS (KeeperLocal.garbage_collect_dust M) E (CanonInv M) := by
  intro n E' hx
  have heq := gc_ok_eq M E n E' hx
  have hS := garbage_collect_dust_inv hinv.1 hpow hM hP
  have hA := garbage_collect_dust_PAI hinv.1 hinv.2.2 hpow hP
  have hF := gcFr_gc M E
  have hC := garbage_collect_dust_cursor (e := E) hpow (by unfold U16_MAX at hM; omega)
  rw [heq] at hS hA hF hC
  obtain ⟨hmx, hcc, -, hlc⟩ := hinv.2.1
  exact ⟨hS, ⟨hF.1 ▸ hmx, hF.2.1 ▸ hcc, hC, hF.2.2 ▸ hlc⟩, hA⟩

end ColadaEngine.Percolator.FQ
