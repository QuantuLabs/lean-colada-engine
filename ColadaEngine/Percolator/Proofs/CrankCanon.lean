/-
  The crank's sweep loop (`keeper_crank`'s `while`, `colada.rs:1765–1876`) keeps any invariant
  that each visit of an occupied slot keeps, for every `MAX_ACCOUNTS`, budget and state.
  Only successful runs are tracked: a panic aborts the whole instruction (the runtime rolls the
  state back), and every `Err` inside a visit is swallowed by the visit itself.
-/
import ColadaEngine.Percolator.Proofs.CrankInv2

namespace ColadaEngine.Percolator.FQ
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal

/-- Every successful run of `m` from `E` ends in a state satisfying `Q`. -/
def OkS {α : Type} (m : EngM α) (E : RiskEngine) (Q : RiskEngine → Prop) : Prop :=
  ∀ a E', m.exec E = (.ok a, E') → Q E'

theorem OkS_pure {α : Type} (a : α) (E : RiskEngine) (Q : RiskEngine → Prop) (h : Q E) :
    OkS (pure a) E Q := by
  intro b E' hx; rw [exec_pure] at hx; cases hx; exact h

theorem OkS_bind {α β : Type} (m : EngM α) (f : α → EngM β) (E : RiskEngine) (Q : RiskEngine → Prop)
    (h : ∀ a E1, m.exec E = (.ok a, E1) → OkS (f a) E1 Q) : OkS (m >>= f) E Q := by
  intro b E' hx
  rw [exec_bind] at hx
  cases h1 : m.exec E with
  | mk r1 e1 =>
    rw [h1] at hx
    cases r1 with
    | ok a => exact h a e1 h1 b E' hx
    | error x => simp at hx

theorem OkS_bind_post {α β : Type} (m : EngM α) (f : α → EngM β) (E : RiskEngine)
    (P Q : RiskEngine → Prop) (hm : OkS m E P) (hf : ∀ a E1, P E1 → OkS (f a) E1 Q) :
    OkS (m >>= f) E Q :=
  OkS_bind m f E Q (fun a E1 h1 => hf a E1 (hm a E1 h1))

theorem OkS_get_bind {β : Type} (f : RiskEngine → EngM β) (E : RiskEngine) (Q : RiskEngine → Prop)
    (h : OkS (f E) E Q) : OkS (get >>= f) E Q := by
  intro r e' hx; rw [exec_bind, exec_get] at hx; exact h r e' hx

theorem OkS_ite {α : Type} (c : Prop) [Decidable c] (a b : EngM α) (E : RiskEngine)
    (Q : RiskEngine → Prop) (ha : c → OkS a E Q) (hb : ¬c → OkS b E Q) :
    OkS (if c then a else b) E Q := by
  by_cases hc : c
  · rw [if_pos hc]; exact ha hc
  · rw [if_neg hc]; exact hb hc

theorem OkS_usedWord_bind {β : Type} (b : Nat) (f : Nat → EngM β) (E : RiskEngine)
    (Q : RiskEngine → Prop) (h : ∀ w, OkS (f w) E Q) : OkS (usedWord b >>= f) E Q := by
  refine OkS_bind _ _ _ _ (fun w E1 h1 => ?_)
  have : E1 = E := AllPost_usedWord b E (fun x => x = E) rfl _ _ h1
  subst this; exact h w

/-- **The sweep loop keeps every visit invariant.** If each visit of an occupied slot
    (`crank_visit`, `colada.rs:1773–1858`) that succeeds ends in a state satisfying `I` whenever
    it starts in one, then every successful run of the loop (`crank_loop`, any budget `fuel`, any
    loop state) from a state satisfying `I` ends in one: the bitmap read, the index advance and
    the sweep-completion test write nothing. -/
theorem crank_loop_keeps (M now o : Nat) (fra : Bool) (I : RiskEngine → Prop)
    (hv : ∀ idx s E, I E → OkS (crank_visit M idx now o fra s) E I) :
    ∀ fuel (s : CrankLoop) (E : RiskEngine), I E → OkS (crank_loop M now o fra fuel s) E I := by
  intro fuel
  induction fuel with
  | zero => intro s E hE; exact OkS_pure _ _ _ hE
  | succ fuel ih =>
    intro s E hE
    simp only [crank_loop]
    show OkS (if _ then _ else _) _ _
    refine OkS_ite _ _ _ _ _ (fun _ => OkS_pure _ _ _ hE) (fun _ => ?_)
    refine OkS_usedWord_bind _ _ _ _ (fun w => ?_)
    have hrest : ∀ (i : Nat) (s2 : CrankLoop) E2, I E2 →
        OkS (do
          let __do_lift ← get
          if (i + 1) &&& ACCOUNT_IDX_MASK M = __do_lift.sweep_start_idx ∧ s2.slots_scanned > 0 then
            pure { s2 with idx := (i + 1) &&& ACCOUNT_IDX_MASK M, sweep_complete := true }
          else crank_loop M now o fra fuel { s2 with idx := (i + 1) &&& ACCOUNT_IDX_MASK M })
          E2 I := by
      intro i s2 E2 h2
      refine OkS_get_bind _ _ _ ?_
      show OkS (if _ then _ else _) _ _
      refine OkS_ite _ _ _ _ _ (fun _ => OkS_pure _ _ _ h2) (fun _ => ?_)
      exact ih _ _ h2
    split
    · refine OkS_bind_post _ _ _ I _ (hv _ _ _ hE) ?_
      intro s2 E2 h2
      exact hrest s.idx s2 E2 h2
    · exact hrest s.idx { s with slots_scanned := s.slots_scanned + 1 } E hE

end ColadaEngine.Percolator.FQ
