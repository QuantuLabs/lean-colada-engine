/-
  The keeper crank never panics, part 1: a calculus for "no panic, and a state predicate on every
  outcome", and one visit of an occupied slot (`crank_visit`, `colada.rs:1773–1858`).
-/
import ColadaEngine.Percolator.Kani.FinalFBe
import ColadaEngine.Percolator.Kani.FinalFCCrank

namespace ColadaEngine.Percolator
open KeeperLocal

namespace CrankNP
open KaniFB

set_option autoImplicit false

/-- On every outcome of `m` from `e` (`Ok`, `Err`, or a fault) the result is not a panic and the
    state left satisfies `Q`. -/
def NPQ {α : Type} (Q : RiskEngine → Prop) (m : EngM α) (e : RiskEngine) : Prop :=
  ∀ r e', m.exec e = (r, e') → r ≠ .error .panic ∧ Q e'

theorem NPQ_of {α : Type} {Q : RiskEngine → Prop} {p : RiskParams} {m : EngM α} {e : RiskEngine}
    (hQ : ∀ e', e'.params = p → Q e' → Q e') (hn : NP p m e) (ha : AllPost m e Q) : NPQ Q m e := by
  intro r e' hx
  exact ⟨(hn r e' hx).1, hQ _ (hn r e' hx).2 (ha r e' hx)⟩

theorem NPQ_pure {α : Type} {Q : RiskEngine → Prop} (a : α) (e : RiskEngine) (h : Q e) :
    NPQ Q (pure a) e := by
  intro r e' hx; rw [exec_pure] at hx; cases hx; exact ⟨nofun, h⟩

theorem NPQ_bind {α β : Type} {Q : RiskEngine → Prop} (m : EngM α) (f : α → EngM β) (e : RiskEngine)
    (hm : NPQ Q m e) (hf : ∀ a e1, Q e1 → NPQ Q (f a) e1) : NPQ Q (m >>= f) e := by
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

theorem NPQ_tryR_bind {α β : Type} {Q : RiskEngine → Prop} (m : EngM α)
    (f : Except RiskError α → EngM β) (e : RiskEngine) (hm : NPQ Q m e)
    (hf : ∀ r e1, Q e1 → NPQ Q (f r) e1) : NPQ Q (tryR m >>= f) e := by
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

theorem NPQ_get_bind {β : Type} {Q : RiskEngine → Prop} (f : RiskEngine → EngM β) (e : RiskEngine)
    (h : NPQ Q (f e) e) : NPQ Q (get >>= f) e := by
  intro r e' hx; rw [exec_bind, exec_get] at hx; exact h r e' hx

theorem NPQ_set_bind {β : Type} {Q : RiskEngine → Prop} (x : RiskEngine) (f : PUnit → EngM β)
    (e : RiskEngine) (hx : Q x) (h : Q x → NPQ Q (f ()) x) : NPQ Q (set x >>= f) e := by
  intro r e' hy; rw [exec_bind, exec_set] at hy; exact h hx r e' hy

theorem NPQ_modify_bind {β : Type} {Q : RiskEngine → Prop} (g : RiskEngine → RiskEngine)
    (f : PUnit → EngM β) (e : RiskEngine) (hg : Q (g e)) (h : Q (g e) → NPQ Q (f ()) (g e)) :
    NPQ Q (modify g >>= f) e := by
  intro r e' hx; rw [exec_bind] at hx; exact h hg r e' hx

theorem NPQ_modify {Q : RiskEngine → Prop} (g : RiskEngine → RiskEngine) (e : RiskEngine)
    (hg : Q (g e)) : NPQ Q (modify g : EngM PUnit) e := by
  intro r e' hx; cases hx; exact ⟨nofun, hg⟩

theorem NPQ_throw_bind {α β : Type} {Q : RiskEngine → Prop} (err : RiskError) (f : α → EngM β)
    (e : RiskEngine) (h : Q e) : NPQ Q (throwR err >>= f) e := by
  intro r e' hx; rw [exec_bind] at hx; cases hx; exact ⟨nofun, h⟩

theorem NPQ_ite {α : Type} {Q : RiskEngine → Prop} (c : Prop) [Decidable c] (a b : EngM α)
    (e : RiskEngine) (ha : c → NPQ Q a e) (hb : ¬c → NPQ Q b e) : NPQ Q (if c then a else b) e := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

theorem NPQ_liftStep_bind {β : Type} {Q : RiskEngine → Prop} (g : RiskEngine → Result RiskEngine)
    (f : Unit → EngM β) (e : RiskEngine) (he : Q e)
    (h : ∀ e1, g e = .ok e1 → NPQ Q (f ()) e1) : NPQ Q (liftStep g >>= f) e := by
  intro r e' hy
  rw [exec_bind] at hy
  unfold liftStep at hy
  rw [exec_bind, exec_get] at hy
  dsimp only at hy
  cases hg : g e with
  | ok e1 => rw [hg] at hy; exact h e1 hg r e' hy
  | error x => rw [hg] at hy; cases hy; exact ⟨nofun, he⟩

/-- `self.used[block]` with `block` inside the bitmap never panics. -/
theorem NPQ_usedWord_bind {β : Type} {Q : RiskEngine → Prop} (b : Nat) (f : Nat → EngM β)
    (e : RiskEngine) (hb : b < e.used.size) (h : ∀ w, NPQ Q (f w) e) :
    NPQ Q (usedWord b >>= f) e := by
  intro r e' hx
  unfold usedWord at hx
  rw [exec_bind, exec_bind, exec_get] at hx
  dsimp only at hx
  rw [Array.getElem?_eq_getElem hb] at hx
  exact h _ r e' hx

/-- `self.accounts[idx]` with `idx` inside the slab never panics. -/
theorem NPQ_accountAt_bind {β : Type} {Q : RiskEngine → Prop} (idx : Nat) (f : Account → EngM β)
    (e : RiskEngine) (hi : idx < e.accounts.size) (h : ∀ a, a ∈ e.accounts → NPQ Q (f a) e) :
    NPQ Q (accountAt idx >>= f) e := by
  intro r e' hx
  unfold accountAt at hx
  rw [exec_bind, exec_bind, exec_get] at hx
  dsimp only at hx
  rw [Array.getElem?_eq_getElem hi] at hx
  exact h _ (Array.getElem_mem hi) r e' hx

/-- A Rust `+ 1` on a `uN` counter that stays below `2^N` never panics. -/
theorem NPQ_strict_chkU_bind {β : Type} {Q : RiskEngine → Prop} (w n : Nat) (f : Nat → EngM β)
    (e : RiskEngine) (hn : n + 1 < 2 ^ w) (h : NPQ Q (f (n + 1)) e) :
    NPQ Q (strict (chkU w ((n : Int) + 1)) >>= f) e := by
  have hc : chkU w ((n : Int) + 1) = some (n + 1) := by
    unfold chkU; rw [if_pos (by omega)]; congr 1
  intro r e' hx
  rw [hc] at hx
  unfold strict at hx
  rw [exec_bind, exec_pure] at hx
  exact h r e' hx

/-! ## The state predicate: parameters fixed, engine well formed -/

/-- The parameters are `p` and every field is within its Rust width (`RiskEngine.WF`). -/
def Inv (M : Nat) (p : RiskParams) (e : RiskEngine) : Prop := e.params = p ∧ RiskEngine.WF M e

theorem Inv_of {α : Type} {M : Nat} {p : RiskParams} {m : EngM α} {e : RiskEngine}
    (hn : NP p m e) (ha : AllPost m e (RiskEngine.WF M)) : NPQ (Inv M p) m e := by
  intro r e' hx
  exact ⟨(hn r e' hx).1, (hn r e' hx).2, ha r e' hx⟩

theorem WF_lifetime_frc (M : Nat) (E : RiskEngine) (h : RiskEngine.WF M E) :
    RiskEngine.WF M { E with lifetime_force_realize_closes := u64_sat_add E.lifetime_force_realize_closes 1 } := by
  unfold RiskEngine.WF at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, _, a21⟩ := h
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    by show u64_sat_add _ _ < 2 ^ 64; unfold u64_sat_add; exact satU_lt 64 _, a21⟩

theorem WF_lpmax (M : Nat) (E : RiskEngine) (a : Account) (h : RiskEngine.WF M E) (aW : a.WF) :
    RiskEngine.WF M { E with lp_max_abs_sweep := max E.lp_max_abs_sweep (i128_unsigned_abs a.position_size) } := by
  have hp : InI 128 a.position_size := aW.2.2.2.2.2.2.2.1
  have hab : InU 128 (i128_unsigned_abs a.position_size) := by
    unfold i128_unsigned_abs InU InI at *
    have h127 : (2 : Int) ^ (128 - 1) = 170141183460469231731687303715884105728 := by rfl
    have h128 : (2 : Nat) ^ 128 = 340282366920938463463374607431768211456 := by rfl
    rw [h127] at hp; rw [h128]; omega
  unfold RiskEngine.WF at *
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24x, a25⟩ := h
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, ?_, a25⟩
  show max _ _ < 2 ^ 128
  unfold InU at a24x hab
  omega

theorem WF_acct_mem (M : Nat) (E : RiskEngine) (a : Account) (h : RiskEngine.WF M E)
    (ha : a ∈ E.accounts) : a.WF :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 a ha

/-! ## Step lemmas -/

theorem pm_accrue (e e' : RiskEngine) (now o : Nat) (h : accrue_funding e now o = .ok e') :
    e'.params = e.params := by
  unfold accrue_funding at h; dsimp only at h; vpure

theorem pm_rate (e e' : RiskEngine) (r : Int) (h : set_funding_rate_for_next_interval e r = .ok e') :
    e'.params = e.params := by
  unfold set_funding_rate_for_next_interval at h; vpure

theorem pm_mark (M : Nat) (e e' : RiskEngine) (idx o : Nat) (h : settle_mark_to_oracle M e idx o = .ok e') :
    e'.params = e.params := by
  unfold settle_mark_to_oracle at h; vpure

theorem touch_force_NP (M idx now o : Nat) (p : RiskParams) (E : RiskEngine) (h : E.params = p) :
    NP p (touch_account_for_force_realize M idx now o) E := by
  unfold touch_account_for_force_realize
  refine NP_liftStep_bind _ _ _ h (fun e1 h1 => ?_)
  have h1' := (pm_touch _ _ _ _ h1).trans h
  refine NP_liftStep_bind _ _ _ h1' (fun e2 h2 => ?_)
  exact fee_NP _ _ _ _ _ ((pm_mark _ _ _ _ _ h2).trans h1')

/-- Each counter of the crank loop is at most the number of accounts processed so far
    (`colada.rs:1752–1858`: every visit counts the account first, then bumps each counter at most
    once). -/
def Cnt (s : CrankLoop) : Prop :=
  s.num_liquidations ≤ s.accounts_processed ∧ s.num_liq_errors ≤ s.accounts_processed ∧
  s.force_realize_closed ≤ s.accounts_processed ∧ s.force_realize_errors ≤ s.accounts_processed

theorem Inv_lifetime (M : Nat) (p : RiskParams) (E : RiskEngine) (h : Inv M p E) :
    Inv M p { E with lifetime_force_realize_closes := u64_sat_add E.lifetime_force_realize_closes 1 } :=
  ⟨h.1, WF_lifetime_frc M E h.2⟩

theorem Inv_lpmax (M : Nat) (p : RiskParams) (E : RiskEngine) (a : Account) (h : Inv M p E) (aW : a.WF) :
    Inv M p { E with lp_max_abs_sweep := max E.lp_max_abs_sweep (i128_unsigned_abs a.position_size) } :=
  ⟨h.1, WF_lpmax M E a h.2 aW⟩

theorem NPQ_accountAt_Inv {β : Type} (M idx : Nat) (p : RiskParams) (f : Account → EngM β)
    (E : RiskEngine) (hi : idx < M) (hE : Inv M p E) (h : ∀ a, a.WF → NPQ (Inv M p) (f a) E) :
    NPQ (Inv M p) (accountAt idx >>= f) E :=
  NPQ_accountAt_bind idx f E (by rw [WF_size _ _ hE.2]; exact hi)
    (fun a ha => h a (WF_acct_mem M E a hE.2 ha))

/-! ## The callees of a visit, in the `Inv` form -/

section callees
variable (M idx now o : Nat) (p : RiskParams) (E : RiskEngine)

theorem fee_Q (hn : InU 64 now) (hE : Inv M p E) : NPQ (Inv M p) (fee_best_effortM M idx now) E :=
  Inv_of (fee_NP _ _ _ _ _ hE.1) (fee_best_effortM_WF _ _ _ _ hE.2 hn)

theorem touch_Q (hE : Inv M p E) : NPQ (Inv M p) (liftStep (fun e => touch_account M e idx)) E :=
  Inv_of (NP_liftStep _ _ hE.1 (fun e1 h1 => (pm_touch _ _ _ _ h1).trans hE.1))
    (AllPost_liftStep _ _ _ hE.2 (fun e2 h2 => touch_account_WF M E e2 idx hE.2 h2))

theorem liq_Q (hb : p.liquidation_fee_bps ≤ 10000) (hn : InU 64 now) (hE : Inv M p E) :
    NPQ (Inv M p) (liquidate_at_oracle M idx now o) E := by
  have h := liquidate_at_oracle_no_panic M idx now o E (by rw [hE.1]; exact hb)
  rw [hE.1] at h
  exact Inv_of h (liquidate_WF _ _ _ _ _ hE.2 hn)

theorem touch_liq_Q (hn : InU 64 now) (ho : InU 64 o) (hE : Inv M p E) :
    NPQ (Inv M p) (touch_account_for_liquidation M idx now o) E :=
  Inv_of (touch_liq_NP _ _ _ _ _ _ hE.1) (touch_liq_WF _ _ _ _ _ hE.2 hn ho)

theorem touch_force_Q (hn : InU 64 now) (ho : InU 64 o) (hE : Inv M p E) :
    NPQ (Inv M p) (touch_account_for_force_realize M idx now o) E :=
  Inv_of (touch_force_NP _ _ _ _ _ _ hE.1) (touch_force_WF _ _ _ _ _ hE.2 hn ho)

theorem close_Q (hi : idx < M) (ho : InU 64 o) (hE : Inv M p E) :
    NPQ (Inv M p) (oracle_close_position_core M idx o) E :=
  Inv_of (close_core_NP _ _ _ _ _ hE.1) (close_core_WF _ _ _ _ hE.2 hi ho)

theorem warm_Q (hE : Inv M p E) : Inv M p (settle_warmup_to_capital_for_crank M E idx) := by
  refine ⟨?_, warmup_for_crank_WF _ _ _ hE.2⟩
  unfold settle_warmup_to_capital_for_crank
  split
  · rename_i e' heq; exact (pm_warmup _ _ _ _ heq).trans hE.1
  · exact hE.1

end callees

set_option hygiene false in
/-- Walk a crank body: no panic, `Inv` on every outcome. -/
macro "fkv_step" : tactic => `(tactic| first
  | (with_reducible refine NPQ_pure _ _ (by assumption))
  | (with_reducible refine NPQ_ite _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine NPQ_get_bind _ _ ?_)
  | (with_reducible refine NPQ_tryR_bind _ _ _ (fee_Q _ _ _ _ _ hn (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine NPQ_tryR_bind _ _ _ (touch_Q _ _ _ _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine NPQ_tryR_bind _ _ _ (liq_Q _ _ _ _ _ _ hb hn (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine NPQ_tryR_bind _ _ _ (touch_liq_Q _ _ _ _ _ _ hn ho (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine NPQ_tryR_bind _ _ _ (touch_force_Q _ _ _ _ _ _ hn ho (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine NPQ_tryR_bind _ _ _ (close_Q _ _ _ _ _ hi ho (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine NPQ_modify_bind _ _ _ (warm_Q _ _ _ _ (by assumption)) (fun _ => ?_))
  | (with_reducible refine NPQ_modify_bind _ _ _ (Inv_lifetime _ _ _ (by assumption)) (fun _ => ?_))
  | (with_reducible refine NPQ_modify_bind _ _ _ (Inv_lpmax _ _ _ _ (by assumption) (by assumption)) (fun _ => ?_))
  | (with_reducible refine NPQ_modify _ _ (Inv_lpmax _ _ _ _ (by assumption) (by assumption)))
  | (with_reducible refine NPQ_accountAt_Inv _ _ _ _ _ hi (by assumption) (fun _ _ => ?_))
  | (with_reducible refine NPQ_strict_chkU_bind _ _ _ _ (by unfold Cnt ACCOUNTS_PER_CRANK at *; (try dsimp only); omega) ?_)
  | split)

set_option maxHeartbeats 2000000 in
/-- One visit of an occupied slot (`colada.rs:1773–1858`) never panics, and leaves an engine
    with the same parameters, every field within its width. -/
theorem crank_visit_NP (M idx now o : Nat) (fra : Bool) (s : CrankLoop) (p : RiskParams)
    (hb : p.liquidation_fee_bps ≤ 10000) (hn : InU 64 now) (ho : InU 64 o) (hi : idx < M)
    (hc : Cnt s) (hap : s.accounts_processed < ACCOUNTS_PER_CRANK) (E : RiskEngine)
    (hE : Inv M p E) : NPQ (Inv M p) (crank_visit M idx now o fra s) E := by
  simp only [crank_visit]
  repeat' fkv_step

end CrankNP

end ColadaEngine.Percolator
