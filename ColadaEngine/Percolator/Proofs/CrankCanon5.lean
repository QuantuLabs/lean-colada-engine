/-
  One visit of an occupied slot by the crank (`crank_visit`, `colada.rs:1773–1858`) keeps
  `CanonInv ∧ CrankRoom`, composed from its steps: the best-effort fee, the funding settlement
  and the warmup conversion (proven here), and the liquidation and force-close calls, taken as
  contracts on every non-panic exit (the crank continues after an `Err`).
-/
import ColadaEngine.Percolator.Proofs.CrankCanon4

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal

/-- The crank's carried invariant. -/
def VI (M : Nat) (e : RiskEngine) : Prop := CanonInv M e ∧ CrankRoom M e

/-- Every run of `m` from `E` that does not panic ends in a state satisfying `Q`. -/
def NPS {α : Type} (m : EngM α) (E : RiskEngine) (Q : RiskEngine → Prop) : Prop :=
  ∀ r E', m.exec E = (r, E') → r ≠ .error .panic → Q E'

theorem OkS_tryR_bind {α β : Type} (m : EngM α) (f : Except RiskError α → EngM β) (E : RiskEngine)
    (P Q : RiskEngine → Prop) (hm : NPS m E P) (hf : ∀ r E1, P E1 → OkS (f r) E1 Q) :
    OkS (tryR m >>= f) E Q := by
  intro b E' hx
  rw [exec_bind, exec_tryR] at hx
  cases h : m.exec E with
  | mk r1 s =>
    rw [h] at hx
    cases r1 with
    | ok a => exact hf _ s (hm _ _ h (by simp)) b E' hx
    | error x =>
      cases x with
      | err x => exact hf _ s (hm _ _ h (by simp)) b E' hx
      | panic => simp at hx

theorem OkS_accountAt_bind {β : Type} (i : Nat) (f : Account → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (h : ∀ a, OkS (f a) E Q) : OkS (accountAt i >>= f) E Q := by
  refine OkS_bind _ _ _ _ (fun a E1 h1 => ?_)
  obtain ⟨rfl, -⟩ := accountAt_exec h1
  exact h a

theorem OkS_strict_bind {α β : Type} (o : Option α) (f : α → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (h : ∀ a, OkS (f a) E Q) : OkS (strict o >>= f) E Q := by
  cases o with
  | none =>
    intro r e' hx
    have hp : (strict (none : Option α)).exec E = (.error .panic, E) := rfl
    rw [exec_bind, hp] at hx; cases hx
  | some a => intro r e' hx; rw [exec_bind] at hx; exact h a r e' hx

theorem OkS_modify_bind {β : Type} (g : RiskEngine → RiskEngine) (f : PUnit → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (h : OkS (f ()) (g E) Q) : OkS (modify g >>= f) E Q := by
  intro r e' hx; rw [exec_bind] at hx; exact h r e' hx

theorem VI_same {M : Nat} {e e' : RiskEngine} (h : VI M e) (hs : Same e e') : VI M e' :=
  ⟨canon_same h.1 hs, crankRoom_same h.2 hs⟩

theorem NPS_liftStep (g : RiskEngine → Result RiskEngine) (E : RiskEngine) :
    NPS (liftStep g) E (fun E2 => E2 = E ∨ g E = .ok E2) := by
  intro r E2 hx _
  unfold liftStep at hx
  rw [exec_bind, exec_get] at hx
  cases hg : g E with
  | ok e1 => simp only [hg, exec_set] at hx; cases hx; exact Or.inr rfl
  | error err =>
    have ht : (throwR err : EngM Unit).exec E = (.error (.err err), E) := rfl
    simp only [hg, ht] at hx; cases hx; exact Or.inl rfl

theorem fee_used {M i now p : Nat} {E E1 : RiskEngine}
    (h : Percolator.settle_maintenance_fee_best_effort_for_crank M E i now = .ok (E1, p)) :
    is_used M E i = true := by
  unfold Percolator.settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  · rename_i hc; simp only [not_or, Bool.not_eq_true'] at hc
    cases hu : is_used M E i
    · simp [hu] at hc
    · rfl

/-- The crank's best-effort fee keeps `VI` on every exit that does not panic. -/
theorem NPS_fee {M i now : Nat} {E : RiskEngine} (h : VI M E) :
    NPS (fee_best_effortM M i now) E (VI M) := by
  intro r E1 hx _
  have ht : ∀ err, (throwR err : EngM Unit).exec E = (.error (.err err), E) := fun _ => rfl
  unfold fee_best_effortM at hx
  rw [exec_bind, exec_get, keeper_settle_maintenance_fee_best_effort_for_crank_copy_eq] at hx
  cases hs : Percolator.settle_maintenance_fee_best_effort_for_crank M E i now with
  | ok v =>
    obtain ⟨e', p⟩ := v
    simp only [hs, exec_set] at hx
    cases hx
    have hu := fee_used hs
    exact ⟨fee_canon h.1 hu hs, crankRoom_fee h.1 h.2 hu hs⟩
  | error err =>
    simp only [hs, ht] at hx
    cases hx; exact h

theorem VI_counter {M : Nat} {e : RiskEngine} (h : VI M e) (n : Nat) :
    VI M { e with lifetime_force_realize_closes := n } :=
  VI_same h ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem VI_sweepmax {M : Nat} {e : RiskEngine} (h : VI M e) (n : Nat) :
    VI M { e with lp_max_abs_sweep := n } :=
  VI_same h ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The crank's best-effort fee keeps `CanonInv ∧ R` on every exit that does not panic, for
    every `R` the fee keeps. -/
theorem NPS_fee_R {M i now : Nat} (R : RiskEngine → Prop)
    (hRfee : ∀ i e e' p, CanonInv M e → R e → is_used M e i = true →
      Percolator.settle_maintenance_fee_best_effort_for_crank M e i now = .ok (e', p) → R e')
    {E : RiskEngine} (h : CanonInv M E ∧ R E) :
    NPS (fee_best_effortM M i now) E (fun e => CanonInv M e ∧ R e) := by
  intro r E1 hx _
  have ht : ∀ err, (throwR err : EngM Unit).exec E = (.error (.err err), E) := fun _ => rfl
  unfold fee_best_effortM at hx
  rw [exec_bind, exec_get, keeper_settle_maintenance_fee_best_effort_for_crank_copy_eq] at hx
  cases hs : Percolator.settle_maintenance_fee_best_effort_for_crank M E i now with
  | ok v =>
    obtain ⟨e', p⟩ := v
    simp only [hs, exec_set] at hx
    cases hx
    have hu := fee_used hs
    exact ⟨fee_canon h.1 hu hs, hRfee _ _ _ _ h.1 h.2 hu hs⟩
  | error err =>
    simp only [hs, ht] at hx
    cases hx; exact h

/-- **One crank visit keeps any invariant its steps keep.** For every `MAX_ACCOUNTS`, slot,
    oracle price, mode and loop state, and every predicate `J` on the engine: if the visit's
    best-effort fee (`hfee`), the settlement prefix (funding, then warmup, `colada.rs:1785–1786`,
    `hpre`), the liquidation (`liquidate_at_oracle`, `colada.rs:2242`, `hliq`) and the dust and
    force-realize closes (`htl`, `htf`, `hclose`) keep `J` — the fee, liquidation and closes on
    every exit that does not panic, since the crank counts an `Err` and continues from the state
    the call left — and `J` ignores the lifetime close counter and the LP sweep maximum, then every
    successful `crank_visit` (`colada.rs:1773–1858`) from a `J` state ends in one. -/
theorem crank_visit_keeps {M idx now o : Nat} {fra : Bool} {s : CrankLoop} {E : RiskEngine}
    (J : RiskEngine → Prop)
    (hfee : ∀ E, J E → NPS (fee_best_effortM M idx now) E J)
    (hcnt : ∀ e n, J e → J { e with lifetime_force_realize_closes := n })
    (hswm : ∀ e n, J e → J { e with lp_max_abs_sweep := n })
    (hpre : ∀ E1 E2, J E1 → (E2 = E1 ∨ touch_account M E1 idx = .ok E2) →
      J (KeeperLocal.settle_warmup_to_capital_for_crank M E2 idx))
    (hliq : ∀ E, J E → NPS (liquidate_at_oracle M idx now o) E J)
    (htl : ∀ E, J E → NPS (KeeperLocal.touch_account_for_liquidation M idx now o) E J)
    (htf : ∀ E, J E → NPS (KeeperLocal.touch_account_for_force_realize M idx now o) E J)
    (hclose : ∀ E, J E → NPS (oracle_close_position_core M idx o) E J)
    (h : J E) : OkS (crank_visit M idx now o fra s) E J := by
  unfold crank_visit
  lift_lets
  intro j1 j2 j3
  have hj2 : ∀ u s E, J E → OkS (j2 u s) E (J) := by
    intro u s E sE
    simp only [j2]
    refine OkS_accountAt_bind _ _ _ _ (fun a => ?_)
    show OkS (if _ then _ else _) _ _
    refine OkS_ite _ _ _ _ _ (fun _ => ?_) (fun _ => OkS_pure _ _ _ sE)
    refine OkS_modify_bind _ _ _ _ ?_
    exact OkS_pure _ _ _ (hswm _ _ sE)
  clear_value j2
  have hj3 : ∀ u s E, J E → OkS (j3 u s) E (J) := by
    intro u s E sE
    simp only [j3]
    show OkS (if _ then _ else _) _ _
    refine OkS_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ sE)
    refine OkS_accountAt_bind _ _ _ _ (fun a => ?_)
    show OkS (if _ then _ else _) _ _
    refine OkS_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj2 _ _ _ sE)
    refine OkS_tryR_bind _ _ _ _ _ (htf E sE) ?_
    intro r E2 s2
    split
    · refine OkS_tryR_bind _ _ _ _ _ (hclose E2 s2) ?_
      intro r3 E3 s3
      split
      · refine OkS_strict_bind _ _ _ _ (fun n => ?_)
        refine OkS_modify_bind _ _ _ _ ?_
        exact hj2 _ _ _ (hcnt _ _ s3)
      · refine OkS_strict_bind _ _ _ _ (fun n => ?_)
        exact hj2 _ _ _ s3
    · refine OkS_strict_bind _ _ _ _ (fun n => ?_)
      exact hj2 _ _ _ s2
  clear_value j3
  lift_lets
  intro j4
  have hj4 : ∀ u s E, J E → OkS (j4 u s) E (J) := by
    intro u s E sE
    simp only [j4]
    refine OkS_accountAt_bind _ _ _ _ (fun a => ?_)
    show OkS (if _ then _ else _) _ _
    refine OkS_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ sE)
    refine OkS_get_bind _ _ _ ?_
    show OkS (if _ then _ else _) _ _
    refine OkS_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ sE)
    refine OkS_tryR_bind _ _ _ _ _ (htl E sE) ?_
    intro r E2 s2
    refine OkS_tryR_bind _ _ _ _ _ (hclose E2 s2) ?_
    intro r3 E3 s3
    refine OkS_modify_bind _ _ _ _ ?_
    exact hj3 _ _ _ (hcnt _ _ s3)
  clear_value j4
  refine OkS_tryR_bind _ _ _ _ _ (hfee E h) ?_
  intro r E1 s1
  refine OkS_tryR_bind _ _ _ _ _ (NPS_liftStep _ E1) ?_
  intro r2 E2 s2
  refine OkS_modify_bind _ _ _ _ ?_
  have s3 := hpre E1 E2 s1 s2
  show OkS (if _ then _ else _) _ _
  refine OkS_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj3 _ _ _ s3)
  refine OkS_accountAt_bind _ _ _ _ (fun a => ?_)
  show OkS (if _ then _ else _) _ _
  refine OkS_ite _ _ _ _ _ (fun _ => ?_) (fun _ => hj4 _ _ _ s3)
  refine OkS_tryR_bind _ _ _ _ _ (hliq _ s3) ?_
  intro r5 E5 s5
  split
  · refine OkS_strict_bind _ _ _ _ (fun n => ?_)
    exact hj4 _ _ _ s5
  · exact hj4 _ _ _ s5
  · refine OkS_strict_bind _ _ _ _ (fun n => ?_)
    exact hj4 _ _ _ s5

end ColadaEngine.Percolator.FQ
