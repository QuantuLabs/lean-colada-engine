/-
  `percolator/tests/kani.rs` harness 72 `crank_bounds_respected`, for every state and every
  `MAX_ACCOUNTS`, about the keeper-crank model (`Crank.lean`, wt/h). Kept apart from
  `Part2Q2.lean` because `Crank.lean` cannot yet be imported together with `Fees.lean`.
-/
import ColadaEngine.Percolator.Proofs.Keeper

namespace ColadaEngine.Percolator
open KeeperLocal

/-- Bind with the first step's postcondition carried to the continuation. -/
theorem OkPost_bind' {α β : Type} {m : EngM α} {f : α → EngM β} {Q : α → Prop} {P : β → Prop}
    (hm : OkPost m Q) (h : ∀ a, Q a → OkPost (f a) P) : OkPost (m >>= f) P := by
  intro e b e' hx
  rw [exec_bind] at hx
  have hm' := hm e
  generalize hr : m.exec e = r at hx
  obtain ⟨r, s⟩ := r
  cases r with
  | ok a => exact h a (hm' a s hr) s b e' hx
  | error x => cases hx

theorem OkPost_ite {α : Type} {c : Prop} [Decidable c] {a b : EngM α} {P : α → Prop}
    (ha : OkPost a P) (hb : OkPost b P) : OkPost (if c then a else b) P := by
  split
  · exact ha
  · exact hb

theorem OkPost_ite' {α : Type} {c : Prop} [Decidable c] {a b : EngM α} {P : α → Prop}
    (ha : c → OkPost a P) (hb : ¬ c → OkPost b P) : OkPost (if c then a else b) P := by
  split
  · rename_i h; exact ha h
  · rename_i h; exact hb h

attribute [local irreducible] OkPost in
/-- The dust scan collects at most `GC_CLOSE_BUDGET` slots (`colada.rs:1588`). -/
theorem gc_scan_len (M start : Nat) (l : List Nat) :
    ∀ acc : List Nat, acc.length ≤ GC_CLOSE_BUDGET →
      OkPost (gc_scan M start l acc) (fun r => r.length ≤ GC_CLOSE_BUDGET) := by
  induction l with
  | nil => intro acc h; exact OkPost_pure _ _ h
  | cons o rest ih =>
    intro acc h
    simp only [gc_scan]
    split
    · exact OkPost_pure _ _ h
    · rename_i hlt
      have hs : (acc ++ [(start + o) &&& ACCOUNT_IDX_MASK M]).length ≤ GC_CLOSE_BUDGET := by
        simp only [List.length_append, List.length_singleton]; omega
      generalize gc_scan M start rest = g at ih ⊢
      repeat' first
        | exact ih (acc ++ [(start + o) &&& ACCOUNT_IDX_MASK M]) hs
        | exact ih acc h
        | (apply OkPost_bind; intro _)
        | split

attribute [local irreducible] OkPost in
/-- One dust collection frees at most `GC_CLOSE_BUDGET` (32) accounts, whatever the slab size
    and cursor (`colada.rs:1568`). -/
theorem garbage_collect_dust_len (M : Nat) :
    OkPost (garbage_collect_dust M) (fun n => n ≤ GC_CLOSE_BUDGET) := by
  simp only [garbage_collect_dust]
  apply OkPost_bind; intro _
  refine OkPost_bind' (gc_scan_len M _ _ [] (by decide)) ?_
  intro l hl
  repeat' first
    | exact OkPost_pure _ _ hl
    | (apply OkPost_bind; intro _)

attribute [local irreducible] OkPost garbage_collect_dust in
/-- Harness 72 (GC part), for every state and every `MAX_ACCOUNTS`: a keeper crank that
    returns reports at most `GC_CLOSE_BUDGET` (32) freed accounts, so one permissionless call can
    never reclaim more than 32 slots. -/
theorem keeper_crank_gc_budget (M caller_idx now_slot oracle_price : Nat) (funding_rate : Int)
    (allow_panic : Bool) :
    OkPost (keeper_crank M caller_idx now_slot oracle_price funding_rate allow_panic)
      (fun o => o.num_gc_closed ≤ GC_CLOSE_BUDGET) := by
  simp only [keeper_crank]
  repeat' first
    | (refine OkPost_bind' (garbage_collect_dust_len M) ?_
       intro n hn
       apply OkPost_bind; intro _
       exact OkPost_pure _ _ hn)
    | (apply OkPost_bind; intro _)
    | split
    | (apply OkPost_ite)

/-! ## Harness 72, liquidation budget -/

theorem u16_sat_sub_one (a : Nat) : u16_sat_sub a 1 = min (a - 1) 65535 := by
  unfold u16_sat_sub satU
  have h : (2 ^ 16 - 1 : Nat) = 65535 := by decide
  rw [h]
  split
  · omega
  · split <;> omega

theorem OkPost_panicM {α : Type} (P : α → Prop) : OkPost (panicM : EngM α) P := by
  intro e a e' hx
  have h : (panicM : EngM α).exec e = (.error .panic, e) := rfl
  rw [h] at hx; cases hx

theorem OkPost_strict_chkU (w : Nat) (x : Int) :
    OkPost (strict (chkU w x)) (fun n => (n : Int) = x) := by
  unfold strict
  split
  · rename_i n h
    unfold chkU at h
    split at h
    · cases h; apply OkPost_pure; omega
    · cases h
  · exact OkPost_panicM _

/-- The liquidation counter plus the remaining liquidation budget never exceeds
    `LIQ_BUDGET_PER_CRANK` (`colada.rs:1752–1800`). -/
def LiqInv (s : CrankLoop) : Prop := s.num_liquidations + s.liq_budget ≤ LIQ_BUDGET_PER_CRANK

set_option maxHeartbeats 1000000 in
attribute [local irreducible] OkPost in
theorem crank_visit_liqInv (M idx now_slot oracle_price : Nat) (fra : Bool) (s : CrankLoop)
    (hs : LiqInv s) : OkPost (crank_visit M idx now_slot oracle_price fra s) LiqInv := by
  simp only [crank_visit]
  repeat' first
    | (intro r hr)
    | (refine OkPost_bind' (OkPost_strict_chkU _ _) ?_)
    | (refine OkPost_bind' (Q := LiqInv) ?_ ?_)
    | (apply OkPost_bind; intro _)
    | (refine OkPost_ite' (fun hc => ?_) (fun hc => ?_))
    | split
    | (apply OkPost_pure; unfold LiqInv at *
       simp only [u16_sat_sub_one, Bool.and_eq_true, decide_eq_true_eq] at * <;> omega)

attribute [local irreducible] OkPost crank_visit in
theorem crank_loop_liqInv (M now_slot oracle_price : Nat) (fra : Bool) (fuel : Nat) :
    ∀ s, LiqInv s → OkPost (crank_loop M now_slot oracle_price fra fuel s) LiqInv := by
  induction fuel with
  | zero => intro s hs; exact OkPost_pure _ _ hs
  | succ fuel ih =>
    intro s hs
    simp only [crank_loop]
    generalize crank_loop M now_slot oracle_price fra fuel = g at ih ⊢
    repeat' first
      | (intro r hr)
      | (refine OkPost_bind' (crank_visit_liqInv M _ now_slot oracle_price fra _ ?_) ?_)
      | (apply OkPost_bind; intro _)
      | (refine OkPost_ite' (fun hc => ?_) (fun hc => ?_))
      | split
      | (apply ih)
      | (apply OkPost_pure)
      | assumption
      | (unfold LiqInv at *; (try dsimp only at *); omega)

attribute [local irreducible] OkPost crank_loop garbage_collect_dust in
/-- Harness 72 (liquidation part), for every state and every `MAX_ACCOUNTS`: a keeper crank
    that returns reports at most `LIQ_BUDGET_PER_CRANK` (120) liquidations — the per-call
    liquidation budget is never exceeded, however many accounts are underwater. -/
theorem keeper_crank_liq_budget (M caller_idx now_slot oracle_price : Nat) (funding_rate : Int)
    (allow_panic : Bool) :
    OkPost (keeper_crank M caller_idx now_slot oracle_price funding_rate allow_panic)
      (fun o => o.num_liquidations ≤ LIQ_BUDGET_PER_CRANK) := by
  simp only [keeper_crank]
  repeat' first
    | (intro r hr)
    | (refine OkPost_bind' (crank_loop_liqInv M now_slot oracle_price _ M _ ?_) ?_)
    | (apply OkPost_bind; intro _)
    | (refine OkPost_ite' (fun hc => ?_) (fun hc => ?_))
    | split
    | (apply OkPost_pure)
    | assumption
      | (unfold LiqInv at *; (try dsimp only at *); omega)

/-! ## Harness 62 `proof_keeper_crank_best_effort_liquidation` (kani.rs:3093) -/

/-- `m` can fail only by a panic, never with a `RiskError`. -/
def NoErr {α : Type} (m : EngM α) : Prop := ∀ e f e', m.exec e = (.error f, e') → f = .panic

theorem NoErr_tryR {α : Type} (m : EngM α) : NoErr (tryR m) := by
  intro e f e' h
  have key : (tryR m).exec e =
      (match m.exec e with
       | (.ok a, s) => (.ok (.ok a), s)
       | (.error (.err x), s) => (.ok (.error x), s)
       | (.error .panic, s) => (.error .panic, s)) := by
    show (tryR m) e = _
    have : EngM.exec m e = m e := rfl
    rw [this]
    rcases hm : m e with ⟨r, s⟩
    rcases r with (x | _) | a
    all_goals
      simp only [tryR, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
        ExceptT.tryCatch, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, StateT.bind, hm, pure,
        ExceptT.pure, StateT.pure, panicM, throw, throwThe, MonadExceptOf.throw]
  rw [key] at h
  generalize m.exec e = p at h
  obtain ⟨r, s⟩ := p
  rcases r with (x | _) | a
  · cases h
  · simp only [Prod.mk.injEq, Except.error.injEq] at h; exact h.1.symm
  · cases h

theorem NoErr_bind {α β : Type} {m : EngM α} {f : α → EngM β} (hm : NoErr m)
    (hf : ∀ a, NoErr (f a)) : NoErr (m >>= f) := by
  intro e x e' h
  rw [exec_bind] at h
  generalize hr : m.exec e = r at h
  obtain ⟨r, s⟩ := r
  cases r with
  | ok a => exact hf a s x e' h
  | error y => cases h; exact hm e _ _ hr

theorem NoErr_of_ok {α : Type} {m : EngM α} (h : ∀ e, ∃ a e', m.exec e = (.ok a, e')) : NoErr m := by
  intro e x e' hx
  obtain ⟨a, e2, h2⟩ := h e
  rw [h2] at hx; cases hx

theorem NoErr_pure {α : Type} (a : α) : NoErr (pure a : EngM α) := NoErr_of_ok fun e => ⟨a, e, rfl⟩
theorem NoErr_get : NoErr (get : EngM RiskEngine) := NoErr_of_ok fun e => ⟨e, e, rfl⟩
theorem NoErr_set (s : RiskEngine) : NoErr (set s : EngM PUnit) := NoErr_of_ok fun _ => ⟨_, s, rfl⟩
theorem NoErr_modify (g : RiskEngine → RiskEngine) : NoErr (modify g : EngM PUnit) :=
  NoErr_of_ok fun e => ⟨_, g e, rfl⟩

theorem NoErr_panicM {α : Type} : NoErr (panicM : EngM α) := by
  intro e x e' h
  have k : (panicM : EngM α).exec e = (.error .panic, e) := rfl
  rw [k] at h; cases h; rfl

theorem NoErr_ite {α : Type} {c : Prop} [Decidable c] {a b : EngM α} (ha : NoErr a) (hb : NoErr b) :
    NoErr (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem NoErr_strict {α : Type} (o : Option α) : NoErr (strict o) := by
  unfold strict; split
  · exact NoErr_pure _
  · exact NoErr_panicM

theorem NoErr_accountAt (idx : Nat) : NoErr (accountAt idx) := by
  unfold accountAt
  refine NoErr_bind NoErr_get (fun e => ?_)
  split
  · exact NoErr_pure _
  · exact NoErr_panicM

theorem NoErr_usedWord (b : Nat) : NoErr (usedWord b) := by
  unfold usedWord
  refine NoErr_bind NoErr_get (fun e => ?_)
  split
  · exact NoErr_pure _
  · exact NoErr_panicM

attribute [local irreducible] NoErr tryR strict accountAt usedWord in
theorem NoErr_crank_visit (M idx now_slot oracle_price : Nat) (fra : Bool) (s : CrankLoop) :
    NoErr (crank_visit M idx now_slot oracle_price fra s) := by
  simp only [crank_visit]
  repeat' first
    | (intro _)
    | exact NoErr_tryR _
    | exact NoErr_get
    | exact NoErr_set _
    | exact NoErr_modify _
    | exact NoErr_strict _
    | exact NoErr_accountAt _
    | exact NoErr_pure _
    | (apply NoErr_bind)
    | (apply NoErr_ite)
    | split

attribute [local irreducible] NoErr crank_visit usedWord in
theorem NoErr_crank_loop (M now_slot oracle_price : Nat) (fra : Bool) (fuel : Nat) :
    ∀ s, NoErr (crank_loop M now_slot oracle_price fra fuel s) := by
  induction fuel with
  | zero => intro s; exact NoErr_pure _
  | succ fuel ih =>
    intro s
    simp only [crank_loop]
    generalize crank_loop M now_slot oracle_price fra fuel = g at ih ⊢
    repeat' first
      | (intro _)
      | exact ih _
      | exact NoErr_get
      | exact NoErr_usedWord _
      | exact NoErr_crank_visit _ _ _ _ _ _
      | exact NoErr_pure _
      | (apply NoErr_bind)
      | (apply NoErr_ite)
      | split

attribute [local irreducible] NoErr accountAt usedWord in
theorem NoErr_gc_scan (M start : Nat) (l : List Nat) :
    ∀ acc : List Nat, NoErr (gc_scan M start l acc) := by
  induction l with
  | nil => intro acc; exact NoErr_pure _
  | cons o rest ih =>
    intro acc
    simp only [gc_scan]
    generalize gc_scan M start rest = g at ih ⊢
    repeat' first
      | (intro _)
      | exact ih _
      | exact NoErr_get
      | exact NoErr_set _
      | exact NoErr_usedWord _
      | exact NoErr_accountAt _
      | exact NoErr_pure _
      | (apply NoErr_bind)
      | (apply NoErr_ite)
      | split

attribute [local irreducible] NoErr gc_scan in
theorem NoErr_garbage_collect_dust (M : Nat) : NoErr (garbage_collect_dust M) := by
  simp only [garbage_collect_dust]
  repeat' first
    | (intro _)
    | exact NoErr_gc_scan _ _ _ _
    | exact NoErr_get
    | exact NoErr_modify _
    | exact NoErr_pure _
    | (apply NoErr_bind)

/-- Every `RiskError` that `m` can fail with satisfies `Q` (panics aside). -/
def ErrIn {α : Type} (m : EngM α) (Q : RiskError → Prop) : Prop :=
  ∀ e r e', m.exec e = (.error (.err r), e') → Q r

theorem ErrIn_of_NoErr {α : Type} {m : EngM α} (Q : RiskError → Prop) (h : NoErr m) : ErrIn m Q := by
  intro e r e' hx; cases h e _ e' hx

theorem ErrIn_bind {α β : Type} {m : EngM α} {f : α → EngM β} {Q : RiskError → Prop}
    (hm : ErrIn m Q) (hf : ∀ a, ErrIn (f a) Q) : ErrIn (m >>= f) Q := by
  intro e x e' h
  rw [exec_bind] at h
  generalize hr : m.exec e = r at h
  obtain ⟨r, s⟩ := r
  cases r with
  | ok a => exact hf a s x e' h
  | error y => cases h; exact hm e _ _ hr

theorem ErrIn_ite {α : Type} {c : Prop} [Decidable c] {a b : EngM α} {Q : RiskError → Prop}
    (ha : ErrIn a Q) (hb : ErrIn b Q) : ErrIn (if c then a else b) Q := by
  split
  · exact ha
  · exact hb

theorem ErrIn_throwR {α : Type} (r : RiskError) (Q : RiskError → Prop) (h : Q r) :
    ErrIn (throwR r : EngM α) Q := by
  intro e x e' hx
  have k : (throwR r : EngM α).exec e = (.error (.err r), e) := rfl
  rw [k] at hx; cases hx; exact h

theorem ErrIn_liftStep (f : RiskEngine → Result RiskEngine) (Q : RiskError → Prop)
    (h : ∀ e r, f e = .error r → Q r) : ErrIn (liftStep f) Q := by
  intro e x e' hx
  have k : (liftStep f).exec e = (match f e with
      | .ok e2 => (.ok (), e2) | .error err => (.error (.err err), e)) := by
    show (liftStep f) e = _
    unfold liftStep
    cases hf : f e <;> simp only [bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, StateT.bind, get,
      getThe, MonadStateOf.get, ExceptT.lift, StateT.get, liftM, monadLift, MonadLift.monadLift,
      hf, set, StateT.set, ExceptT.pure, pure, StateT.pure, throwR, throw, throwThe,
      MonadExceptOf.throw] <;>
      simp [Functor.map, StateT.map, StateT.get, StateT.set, StateT.pure, hf] <;>
      simp only [show ((pure (e, e) : Id (RiskEngine × RiskEngine))) = (e, e) from rfl, hf] <;> rfl
  rw [k] at hx
  cases hf : f e with
  | ok e2 => rw [hf] at hx; cases hx
  | error err => rw [hf] at hx; cases hx; exact h e _ hf

attribute [local irreducible] ErrIn NoErr crank_loop garbage_collect_dust tryR liftStep in
/-- Harness 62, for every state, every `MAX_ACCOUNTS` and every account population: the keeper
    crank is best-effort. The only `RiskError`s it can return come from its prologue — an oracle
    price outside `(0, MAX_ORACLE_PRICE]` (`Overflow`), the clock going back
    (`set_current_slot_monotonic`), funding accrual or the funding-rate update. No per-account
    failure (fee settlement, touch, liquidation, force-realize close, dust collection) can make
    the crank fail; those are counted, never returned. (Panics — an index outside the slab — are
    the separate no-panic question.) -/
theorem keeper_crank_best_effort (M caller_idx now_slot oracle_price : Nat) (funding_rate : Int)
    (allow_panic : Bool) :
    ErrIn (keeper_crank M caller_idx now_slot oracle_price funding_rate allow_panic)
      (fun r => r = .Overflow ∨
        (∃ e1, set_current_slot_monotonic e1 now_slot = .error r) ∨
        (∃ e1, accrue_funding e1 now_slot oracle_price = .error r) ∨
        (∃ e1, set_funding_rate_for_next_interval e1 funding_rate = .error r)) := by
  simp only [keeper_crank]
  repeat' first
    | (intro _)
    | exact ErrIn_of_NoErr _ (NoErr_crank_loop _ _ _ _ _ _)
    | exact ErrIn_of_NoErr _ (NoErr_garbage_collect_dust _)
    | exact ErrIn_of_NoErr _ (NoErr_tryR _)
    | exact ErrIn_of_NoErr _ NoErr_get
    | exact ErrIn_of_NoErr _ (NoErr_set _)
    | exact ErrIn_of_NoErr _ (NoErr_modify _)
    | exact ErrIn_of_NoErr _ (NoErr_pure _)
    | exact ErrIn_throwR _ _ (Or.inl rfl)
    | exact ErrIn_liftStep _ _ (fun e1 r h => Or.inr (Or.inl ⟨e1, h⟩))
    | exact ErrIn_liftStep _ _ (fun e1 r h => Or.inr (Or.inr (Or.inl ⟨e1, h⟩)))
    | exact ErrIn_liftStep _ _ (fun e1 r h => Or.inr (Or.inr (Or.inr ⟨e1, h⟩)))
    | (apply ErrIn_bind)
    | (apply ErrIn_ite)
    | split
end ColadaEngine.Percolator
