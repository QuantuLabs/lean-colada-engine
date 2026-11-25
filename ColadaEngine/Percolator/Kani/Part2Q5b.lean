/-
  `percolator/tests/kani.rs` harness 72 `crank_bounds_respected` (cursor and sweep-stamp
  assertions), for every engine state and every `MAX_ACCOUNTS`, about the keeper-crank model
  (`Crank.lean`, wt/h). Uses the `Trip` combinators of `Part2Q5.lean`.
-/
import ColadaEngine.Percolator.Kani.Part2Q5

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniQ5

/-! ## Harness 72: the reported cursor is the engine's cursor -/

attribute [local irreducible] tryR liftStep crank_loop garbage_collect_dust fee_best_effortM in
/-- **Harness 72, `last_cursor`.** Every successful keeper crank reports as `last_cursor` exactly
    the cursor the engine keeps for the next crank (after the dust collection), so a keeper that
    resumes from the reported cursor resumes where the engine will. For every state, caller,
    slot, oracle and funding rate. No precondition. -/
theorem keeper_crank_last_cursor (M caller now o : Nat) (rate : Int) (ap : Bool) (e e' : RiskEngine)
    (out : CrankOutcome) (h : (keeper_crank M caller now o rate ap).exec e = (.ok out, e')) :
    out.last_cursor = e'.crank_cursor := by
  have key : Trip (fun _ => True) (keeper_crank M caller now o rate ap)
      (fun out e => out.last_cursor = e.crank_cursor) := by
    unfold keeper_crank
    dsimp only
    repeat (first
      | with_reducible exact Trip_throw
      | with_reducible exact Trip_throw_bind
      | (with_reducible refine Trip_get_bind (fun _ _ => ?_)
         with_reducible exact Trip_pure (fun e h => by subst h; rfl))
      | with_reducible refine Trip_ite (fun _ => ?_) (fun _ => ?_)
      | with_reducible refine Trip_bind Trip_true (fun _ => ?_)
      | (dsimp only; done)
      | dsimp only)
  exact key e out e' trivial h

/-! ## Harness 72: a completed sweep is stamped with the crank's slot -/

/-- The sweep-completion slot is `s`. -/
def FS (s : Nat) (e : RiskEngine) : Prop := e.last_full_sweep_completed_slot = s

theorem Trip_bindFS {α β : Type} {s : Nat} {m : EngM α} {f : α → EngM β} {Q : β → RiskEngine → Prop}
    (hm : Trip (FS s) m (fun _ => FS s)) (hf : ∀ a, Trip (FS s) (f a) Q) : Trip (FS s) (m >>= f) Q :=
  Trip_bind hm hf

theorem Trip_get_FS {β : Type} {s : Nat} {f : RiskEngine → EngM β} {Q : β → RiskEngine → Prop}
    (h : ∀ e0, FS s e0 → Trip (FS s) (f e0) Q) : Trip (FS s) (get >>= f) Q := by
  intro e b e' hP hx
  rw [exec_bind, exec_get] at hx
  exact h e hP e b e' hP hx

theorem Trip_set_FS {s : Nat} {x : RiskEngine} (hx : FS s x) :
    Trip (FS s) (set x : EngM PUnit) (fun _ => FS s) :=
  Trip_conseq Trip_set (fun _ h => h) (fun _ e h => by rw [h]; exact hx)

theorem charge_maintenance_FS (e : RiskEngine) (idx now dt : Nat) :
    (charge_maintenance e idx now dt).1.last_full_sweep_completed_slot = e.last_full_sweep_completed_slot := by
  unfold charge_maintenance
  dsimp only
  split <;> rfl

theorem settle_fee_FS (M : Nat) (e e' : RiskEngine) (idx now p : Nat)
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', p)) :
    e'.last_full_sweep_completed_slot = e.last_full_sweep_completed_slot := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · have h1 := congrArg Prod.fst (Except.ok.inj h)
      have h2 : e' = (charge_maintenance e idx now (u64_sat_sub now (acct e idx).last_fee_slot)).fst := h1.symm
      rw [h2]; exact charge_maintenance_FS _ _ _ _

theorem usedWord_FS (s b : Nat) : Trip (FS s) (usedWord b) (fun _ => FS s) := by
  unfold usedWord
  refine Trip_get_FS (fun e0 h0 => ?_)
  split
  · exact Trip_pure (fun _ h => h)
  · intro e a e' _ hx; cases hx

theorem accountAt_FS (s i : Nat) : Trip (FS s) (accountAt i) (fun _ => FS s) := by
  unfold accountAt
  refine Trip_get_FS (fun e0 h0 => ?_)
  split
  · exact Trip_pure (fun _ h => h)
  · intro e a e' _ hx; cases hx

theorem gc_scan_FS (M start s : Nat) (l acc : List Nat) :
    Trip (FS s) (gc_scan M start l acc) (fun _ => FS s) := by
  induction l generalizing acc with
  | nil => exact Trip_pure (fun _ h => h)
  | cons off rest ih =>
    unfold gc_scan
    dsimp only
    repeat (first
      | with_reducible exact Trip_pure (fun _ h => h)
      | with_reducible exact ih _
      | with_reducible refine Trip_bindFS (usedWord_FS _ _) (fun _ => ?_)
      | with_reducible refine Trip_bindFS (accountAt_FS _ _) (fun _ => ?_)
      | with_reducible refine Trip_get_FS (fun _ _ => ?_)
      | ((with_reducible refine Trip_bindFS (Trip_set_FS ?_) (fun _ => ?_)) <;>
          try ((unfold FS at *; first
            | assumption
            | (rw [settle_fee_FS _ _ _ _ _ _ ‹_›]; assumption)); done))
      | with_reducible refine Trip_ite (fun _ => ?_) (fun _ => ?_)
      | split
      | (dsimp only; done)
      | dsimp only)

theorem foldl_free_FS (l : List Nat) (e : RiskEngine) :
    (l.foldl free_slot e).last_full_sweep_completed_slot = e.last_full_sweep_completed_slot := by
  induction l generalizing e with
  | nil => rfl
  | cons i rest ih => simp only [List.foldl]; rw [ih]; rfl

theorem Trip_modify_FS {s : Nat} {f : RiskEngine → RiskEngine}
    (hf : ∀ e, (f e).last_full_sweep_completed_slot = e.last_full_sweep_completed_slot) :
    Trip (FS s) (modify f : EngM PUnit) (fun _ => FS s) := by
  intro e a e' h hx
  have k : (modify f : EngM PUnit).exec e = (.ok (), f e) := rfl
  rw [k] at hx; cases hx; unfold FS at *; rw [hf]; exact h

theorem gc_FS (M s : Nat) : Trip (FS s) (garbage_collect_dust M) (fun _ => FS s) := by
  unfold garbage_collect_dust
  refine Trip_get_FS (fun _ _ => ?_)
  refine Trip_bindFS (gc_scan_FS _ _ _ _ _) (fun l => ?_)
  refine Trip_bindFS (Trip_modify_FS (fun _ => rfl)) (fun _ => ?_)
  refine Trip_bindFS (Trip_modify_FS (fun e => foldl_free_FS l e)) (fun _ => ?_)
  exact Trip_pure (fun _ h => h)

theorem Trip_modify_setFS {P : RiskEngine → Prop} {s : Nat} {f : RiskEngine → RiskEngine}
    (hf : ∀ e, (f e).last_full_sweep_completed_slot = s) :
    Trip P (modify f : EngM PUnit) (fun _ => FS s) := by
  intro e a e' _ hx
  have k : (modify f : EngM PUnit).exec e = (.ok (), f e) := rfl
  rw [k] at hx; cases hx; exact hf e

attribute [local irreducible] tryR liftStep crank_loop garbage_collect_dust fee_best_effortM FS in
/-- **Harness 72, sweep stamp.** Whenever a successful keeper crank reports a completed sweep,
    the engine records the crank's slot as the last full-sweep completion (the dust collection
    that runs after it never moves that stamp), so the staleness gates that read it see the
    sweep. For every state, caller, slot, oracle and funding rate. No precondition. -/
theorem keeper_crank_sweep_stamp (M caller now o : Nat) (rate : Int) (ap : Bool) (e e' : RiskEngine)
    (out : CrankOutcome) (h : (keeper_crank M caller now o rate ap).exec e = (.ok out, e'))
    (hs : out.sweep_complete = true) : e'.last_full_sweep_completed_slot = now := by
  have key : Trip (fun _ => True) (keeper_crank M caller now o rate ap)
      (fun out e => out.sweep_complete = true → FS now e) := by
    unfold keeper_crank
    dsimp only
    repeat (first
      | with_reducible exact Trip_throw
      | with_reducible exact Trip_throw_bind
      | with_reducible exact Trip_pure (fun _ h _ => h)
      | with_reducible exact Trip_pure (fun _ _ hc => absurd hc (by assumption))
      | with_reducible refine Trip_bind (Trip_modify_setFS (fun _ => rfl)) (fun _ => ?_)
      | with_reducible refine Trip_bindFS (gc_FS _ _) (fun _ => ?_)
      | with_reducible refine Trip_get_FS (fun _ _ => ?_)
      | with_reducible refine Trip_ite (fun _ => ?_) (fun _ => ?_)
      | with_reducible refine Trip_bind Trip_true (fun _ => ?_)
      | (dsimp only; done)
      | dsimp only)
  have h2 := key e out e' trivial h hs
  unfold FS at h2
  exact h2

end KaniQ5

end ColadaEngine.Percolator
