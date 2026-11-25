/-
  `percolator/tests/kani.rs` harness 62 (`proof_keeper_crank_best_effort_liquidation`,
  kani.rs:3096), no-panic half, liquidation part: `liquidate_at_oracle` (`colada.rs:2242`) never
  panics on an engine whose parameters passed `sanitize_params`.
-/
import ColadaEngine.Percolator.Kani.FinalFBb

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFB

/-- On every outcome of `m` from `e`: the result is not a panic and the parameters are `p`. -/
def NP {α : Type} (p : RiskParams) (m : EngM α) (e : RiskEngine) : Prop :=
  ∀ r e', m.exec e = (r, e') → r ≠ .error .panic ∧ e'.params = p

theorem NP_pure {α : Type} {p : RiskParams} (a : α) (e : RiskEngine) (h : e.params = p) :
    NP p (pure a) e := by
  intro r e' hx; rw [exec_pure] at hx; cases hx; exact ⟨nofun, h⟩

theorem NP_bind_post {α β : Type} {p : RiskParams} (m : EngM α) (f : α → EngM β) (e : RiskEngine)
    (hm : NP p m e) (hf : ∀ a e1, e1.params = p → NP p (f a) e1) : NP p (m >>= f) e := by
  intro r e' hx
  rw [exec_bind] at hx
  cases h1 : m.exec e with
  | mk r1 e1 =>
    rw [h1] at hx
    cases r1 with
    | ok a => exact hf a e1 (hm _ _ h1).2 r e' hx
    | error x =>
      cases hx
      have hh := hm _ _ h1
      refine ⟨fun hp => hh.1 ?_, hh.2⟩
      cases hp; rfl

theorem NP_pure_bind {α β : Type} {p : RiskParams} (a : α) (f : α → EngM β) (e : RiskEngine)
    (h : NP p (f a) e) : NP p (pure a >>= f) e := by
  intro r e' hx; rw [exec_bind, exec_pure] at hx; exact h r e' hx

theorem NP_get_bind {β : Type} {p : RiskParams} (f : RiskEngine → EngM β) (e : RiskEngine)
    (h : NP p (f e) e) : NP p (get >>= f) e := by
  intro r e' hx; rw [exec_bind, exec_get] at hx; exact h r e' hx

theorem NP_set_bind {β : Type} {p : RiskParams} (x : RiskEngine) (f : PUnit → EngM β) (e : RiskEngine)
    (hx : x.params = p) (h : x.params = p → NP p (f ()) x) : NP p (set x >>= f) e := by
  intro r e' hy; rw [exec_bind, exec_set] at hy; exact h hx r e' hy

theorem NP_set {p : RiskParams} (x : RiskEngine) (e : RiskEngine) (hx : x.params = p) :
    NP p (set x : EngM PUnit) e := by
  intro r e' hy; rw [exec_set] at hy; cases hy; exact ⟨nofun, hx⟩

theorem NP_modify_bind {β : Type} {p : RiskParams} (g : RiskEngine → RiskEngine) (f : PUnit → EngM β)
    (e : RiskEngine) (hg : (g e).params = p) (h : (g e).params = p → NP p (f ()) (g e)) :
    NP p (modify g >>= f) e := by
  intro r e' hx; rw [exec_bind] at hx; exact h hg r e' hx

theorem NP_throw_bind {α β : Type} {p : RiskParams} (err : RiskError) (f : α → EngM β) (e : RiskEngine)
    (h : e.params = p) : NP p (throwR err >>= f) e := by
  intro r e' hx; rw [exec_bind] at hx; cases hx; exact ⟨nofun, h⟩

theorem NP_throw {α : Type} {p : RiskParams} (err : RiskError) (e : RiskEngine) (h : e.params = p) :
    NP p (throwR err : EngM α) e := by
  intro r e' hx; cases hx; exact ⟨nofun, h⟩

theorem NP_ite {α : Type} {p : RiskParams} (c : Prop) [Decidable c] (a b : EngM α) (e : RiskEngine)
    (ha : c → NP p a e) (hb : ¬c → NP p b e) : NP p (if c then a else b) e := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

theorem NP_someOr_bind {α β : Type} {p : RiskParams} (o : Option α) (err : RiskError) (f : α → EngM β)
    (e : RiskEngine) (he : e.params = p) (h : ∀ a, o = some a → NP p (f a) e) :
    NP p (someOr o err >>= f) e := by
  cases ho : o with
  | none => intro r e' hy; rw [exec_bind] at hy; cases hy; exact ⟨nofun, he⟩
  | some a => intro r e' hy; rw [exec_bind] at hy; exact h a ho r e' hy

theorem NP_liftStep_bind {β : Type} {p : RiskParams} (g : RiskEngine → Result RiskEngine)
    (f : Unit → EngM β) (e : RiskEngine) (he : e.params = p)
    (h : ∀ e1, g e = .ok e1 → NP p (f ()) e1) : NP p (liftStep g >>= f) e := by
  intro r e' hy
  rw [exec_bind] at hy
  unfold liftStep at hy
  rw [exec_bind, exec_get] at hy
  dsimp only at hy
  cases hg : g e with
  | ok e1 => rw [hg] at hy; exact h e1 hg r e' hy
  | error x => rw [hg] at hy; cases hy; exact ⟨nofun, he⟩

theorem NP_liftStep {p : RiskParams} (g : RiskEngine → Result RiskEngine) (e : RiskEngine)
    (he : e.params = p) (h : ∀ e1, g e = .ok e1 → e1.params = p) : NP p (liftStep g) e := by
  intro r e' hy
  unfold liftStep at hy
  rw [exec_bind, exec_get] at hy
  dsimp only at hy
  cases hg : g e with
  | ok e1 => rw [hg] at hy; rw [exec_set] at hy; cases hy; exact ⟨nofun, h _ hg⟩
  | error x => rw [hg] at hy; cases hy; exact ⟨nofun, he⟩

theorem NP_tryR_bind {α β : Type} {p : RiskParams} (m : EngM α) (f : Except RiskError α → EngM β)
    (e : RiskEngine) (hm : NP p m e) (hf : ∀ r e1, e1.params = p → NP p (f r) e1) :
    NP p (tryR m >>= f) e := by
  intro r e' hx
  rw [exec_bind, exec_tryR] at hx
  cases h : m.exec e with
  | mk r1 s =>
    rw [h] at hx
    have hs := hm _ _ h
    cases r1 with
    | ok a => exact hf _ s hs.2 r e' hx
    | error x =>
      cases x with
      | err x => exact hf _ s hs.2 r e' hx
      | panic => exact absurd rfl hs.1

/-! ## No liquidation step writes the parameters -/

theorem pm_set_slot (e e' : RiskEngine) (now : Nat) (h : set_current_slot_monotonic e now = .ok e') :
    e'.params = e.params := by
  unfold set_current_slot_monotonic at h; vpure

theorem pm_touch (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : touch_account M e idx = .ok e') :
    e'.params = e.params := by
  unfold touch_account at h
  split at h
  · cases h
  · unfold settle_account_funding at h
    simp only at h
    cases hs : i128_checked_sub e.funding_index_qpb_e6 (acct e idx).funding_index with
    | none => simp only [hs] at h; cases h
    | some delta_f =>
      simp only [hs] at h
      by_cases hc : delta_f ≠ 0 ∧ (acct e idx).position_size ≠ 0
      · rw [if_pos hc] at h
        cases hp : funding_payment (acct e idx).position_size delta_f with
        | none => simp only [hp] at h; cases h
        | some payment =>
          cases hq : i128_checked_sub (acct e idx).pnl payment with
          | none => simp only [hp, hq] at h; cases h
          | some new_pnl => simp only [hp, hq] at h; cases h; rfl
      · rw [if_neg hc] at h
        simp only at h; cases h; rfl

theorem pm_mark_be (M : Nat) (e e' : RiskEngine) (idx o : Nat)
    (h : settle_mark_to_oracle_best_effort M e idx o = .ok e') : e'.params = e.params := by
  unfold settle_mark_to_oracle_best_effort at h; vpure

theorem pm_slope (M : Nat) (e e' : RiskEngine) (idx : Nat) (h : update_warmup_slope M e idx = .ok e') :
    e'.params = e.params := by
  unfold update_warmup_slope at h; vpure

theorem pm_warmup (M : Nat) (e e' : RiskEngine) (idx : Nat)
    (h : KeeperLocal.settle_warmup_to_capital M e idx = .ok e') : e'.params = e.params := by
  rw [settle_warmup_split] at h
  split at h
  · cases h
  · exact KaniQ5.warm_params _ _ _ h

theorem pm_best_effort (M : Nat) (e e' : RiskEngine) (idx now q : Nat)
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', q)) :
    e'.params = e.params := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · injection h with h; cases h; rfl
    · injection h with h
      have h1 := congrArg Prod.fst h
      simp only at h1
      rw [← h1]; unfold charge_maintenance; dsimp only; split <;> rfl

/-- Walk an engine-method body: no panic, parameters unchanged, in every outcome. -/
macro "knp_step" : tactic => `(tactic| first
  | (with_reducible refine NP_throw_bind _ _ _ (by assumption))
  | (with_reducible refine NP_pure _ _ (by assumption))
  | (with_reducible exact NP_throw _ _ (by assumption))
  | (with_reducible refine NP_ite _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine NP_get_bind _ _ ?_)
  | (with_reducible refine NP_set_bind _ _ _ ?_ (fun _ => ?_)
     first
      | assumption
      | (dsimp only; assumption)
      | (dsimp only [set_capital, setAcct, set_pnl]; assumption))
  | (with_reducible refine NP_set _ _ ?_
     first
      | assumption
      | (dsimp only; assumption)
      | (dsimp only [set_capital, setAcct, set_pnl]; assumption))
  | (with_reducible refine NP_modify_bind _ _ _ ?_ (fun _ => ?_)
     first
      | assumption
      | (dsimp only; assumption))
  | (with_reducible refine NP_liftStep_bind _ _ _ (by assumption) (fun e1 h1 => ?_)
     first
      | have := (pm_set_slot _ _ _ h1).trans (by assumption)
      | have := (pm_touch _ _ _ _ h1).trans (by assumption)
      | have := (pm_mark_be _ _ _ _ _ h1).trans (by assumption)
      | have := (pm_slope _ _ _ _ h1).trans (by assumption)
      | have := (pm_warmup _ _ _ _ h1).trans (by assumption))
  | (with_reducible refine NP_someOr_bind _ _ _ _ (by assumption) (fun _ _ => ?_))
  | split)

theorem fee_NP (M idx now : Nat) (p : RiskParams) (E : RiskEngine) (h : E.params = p) :
    NP p (fee_best_effortM M idx now) E := by
  unfold fee_best_effortM
  refine NP_get_bind _ _ ?_
  split
  · rename_i r e' paid heq
    exact NP_set _ _ ((pm_best_effort M E e' idx now paid heq).trans h)
  · exact NP_throw _ _ h

theorem touch_liq_NP (M idx now o : Nat) (p : RiskParams) (E : RiskEngine) (h : E.params = p) :
    NP p (touch_account_for_liquidation M idx now o) E := by
  unfold touch_account_for_liquidation
  simp only
  repeat' (first
    | knp_step
    | exact fee_NP _ _ _ _ _ (by assumption)
    | refine NP_bind_post _ _ _ (fee_NP _ _ _ _ _ (by assumption)) (fun _ _ _ => ?_))

theorem closeTail_NP (M idx ab : Nat) (mk : Int) (cb : Nat) (p : RiskParams) (E : RiskEngine)
    (h : E.params = p) : NP p (closeTail M idx ab mk cb) E := by
  unfold closeTail
  repeat' knp_step

theorem closeRest_NP (M idx o : Nat) (e : RiskEngine) (pos : Int) (ab cb : Nat) (mk : Int)
    (p : RiskParams) (E : RiskEngine) (h : E.params = p) (he : e.params = p) :
    NP p (closeRest M idx o e pos ab cb mk) E := by
  unfold closeRest
  repeat' (first
    | knp_step
    | exact closeTail_NP _ _ _ _ _ _ _ (by assumption))

theorem close_core_NP (M idx o : Nat) (p : RiskParams) (E : RiskEngine) (h : E.params = p) :
    NP p (oracle_close_position_core M idx o) E := by
  rw [close_core_split]
  refine NP_get_bind _ _ ?_
  refine NP_ite _ _ _ _ (fun _ => NP_pure _ _ h) (fun _ => ?_)
  exact closeRest_NP _ _ _ _ _ _ _ _ _ _ h h

theorem sliceRest_NP (M idx o c : Nat) (e : RiskEngine) (pos : Int) (cur cb : Nat) (mk : Int)
    (p : RiskParams) (E : RiskEngine) (h : E.params = p) (he : e.params = p) :
    NP p (sliceRest M idx o c e pos cur cb mk) E := by
  unfold sliceRest
  repeat' (first
    | knp_step
    | exact closeTail_NP _ _ _ _ _ _ _ (by assumption))

theorem slice_core_NP (M idx o c : Nat) (p : RiskParams) (E : RiskEngine) (h : E.params = p) :
    NP p (oracle_close_position_slice_core M idx o c) E := by
  rw [slice_core_split]
  refine NP_get_bind _ _ ?_
  dsimp only
  refine NP_ite _ _ _ _ (fun _ => NP_pure _ _ h) (fun _ => ?_)
  refine NP_ite _ _ _ _ (fun _ => ?_) (fun _ => ?_)
  · first
      | exact close_core_NP _ _ _ _ _ h
      | exact NP_bind_post _ _ _ (close_core_NP _ _ _ _ _ h) (fun _ _ h' => NP_pure _ _ h')
  · exact sliceRest_NP _ _ _ _ _ _ _ _ _ _ _ h h

/-- Helper: the liquidation-fee charge never panics on a sanitized engine. -/
theorem charge_NP (idx t o paid : Nat) (p : RiskParams) (hb : p.liquidation_fee_bps ≤ 10000)
    (E : RiskEngine) (h : E.params = p) : NP p (charge_liquidation_fee_delta idx t o paid) E := by
  unfold charge_liquidation_fee_delta
  refine NP_get_bind _ _ ?_
  obtain ⟨raw, hraw⟩ := liquidation_fee_for_abs_some E t o (by rw [h]; exact hb)
  rw [hraw]
  show NP p (pure raw >>= _) E
  intro r e' hx
  rw [exec_bind, exec_pure] at hx
  revert r e' hx
  show NP p _ E
  dsimp only
  repeat' knp_step

/-- **Harness 62, no-panic half, the liquidation.** On an engine whose parameters passed
    `sanitize_params` (`liquidation_fee_bps ≤ 10_000`, colada.rs:662), `liquidate_at_oracle`
    (`colada.rs:2242`) never panics, whatever the state, slot, oracle price and path (full close,
    partial close, `Overflow` fallback, post-fee follow-up close): every failure is a `RiskError`
    the keeper crank can count and skip, and the parameters are never written. The only panic in
    its body is the fee formula's `+ 9999` (`colada.rs:2005`), which the fee cap rules out
    (`liquidation_fee_for_abs_some`). -/
theorem liquidate_at_oracle_no_panic (M idx now o : Nat) (e : RiskEngine)
    (hb : e.params.liquidation_fee_bps ≤ 10000) :
    NP e.params (liquidate_at_oracle M idx now o) e := by
  suffices H : ∀ p, e.params = p → p.liquidation_fee_bps ≤ 10000 →
      NP p (liquidate_at_oracle M idx now o) e from H _ rfl hb
  intro p hp hb
  unfold liquidate_at_oracle
  simp only
  repeat' (first
    | knp_step
    | exact touch_liq_NP _ _ _ _ _ _ (by assumption)
    | refine NP_bind_post _ _ _ (touch_liq_NP _ _ _ _ _ _ (by assumption)) (fun _ _ _ => ?_)
    | exact close_core_NP _ _ _ _ _ (by assumption)
    | refine NP_bind_post _ _ _ (close_core_NP _ _ _ _ _ (by assumption)) (fun _ _ _ => ?_)
    | refine NP_bind_post _ _ _ (charge_NP _ _ _ _ _ hb _ (by assumption)) (fun _ _ _ => ?_)
    | refine NP_tryR_bind _ _ _ (slice_core_NP _ _ _ _ _ _ (by assumption)) (fun _ _ _ => ?_)
    | refine NP_pure_bind _ _ _ ?_)

end KaniFB

end ColadaEngine.Percolator
