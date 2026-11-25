/-
  The keeper crank never panics, part 3: the whole of `keeper_crank` (`colada.rs:1703`).
-/
import ColadaEngine.Percolator.Proofs.CrankNP2

namespace ColadaEngine.Percolator
open KeeperLocal

namespace CrankNP
open KaniFB

set_option autoImplicit false

/-- `Inv`, and the crank cursor is a slot of the slab. -/
def KQ (M : Nat) (p : RiskParams) (e : RiskEngine) : Prop := Inv M p e ∧ e.crank_cursor < M

theorem NPQ_liftStep_bind_K {β : Type} {M : Nat} {p : RiskParams} (g : RiskEngine → Result RiskEngine)
    (f : Unit → EngM β) (e : RiskEngine) (he : KQ M p e) (hs : ∀ e1, g e = .ok e1 → KQ M p e1)
    (h : ∀ e1, KQ M p e1 → NPQ (Inv M p) (f ()) e1) : NPQ (Inv M p) (liftStep g >>= f) e :=
  NPQ_liftStep_bind g f e he.1 (fun e1 h1 => h e1 (hs e1 h1))

theorem NPQ_set_bind_K {β : Type} {M : Nat} {p : RiskParams} (x : RiskEngine) (f : PUnit → EngM β)
    (e : RiskEngine) (hx : KQ M p x) (h : KQ M p x → NPQ (Inv M p) (f ()) x) :
    NPQ (Inv M p) (set x >>= f) e :=
  NPQ_set_bind x f e hx.1 (fun _ => h hx)

theorem NPQ_get_bind_K {β : Type} {M : Nat} {p : RiskParams} (f : RiskEngine → EngM β) (e : RiskEngine)
    (he : KQ M p e) (h : KQ M p e → NPQ (Inv M p) (f e) e) : NPQ (Inv M p) (get >>= f) e :=
  NPQ_get_bind f e (h he)

theorem fee_cursor (M idx now : Nat) (E : RiskEngine) :
    AllPost (fee_best_effortM M idx now) E (fun e' => e'.crank_cursor = E.crank_cursor) := by
  unfold fee_best_effortM
  refine AllPost_get_bind _ _ _ ?_
  split
  · rename_i r e' q heq
    intro r2 e2 hx; rw [exec_set] at hx; cases hx
    exact settle_for_crank_cursor _ _ _ _ _ _ heq
  · intro r2 e2 hx; cases hx; rfl

theorem NPQ_tryR_fee_K {β : Type} {M : Nat} {p : RiskParams} (idx now : Nat) (hn : InU 64 now)
    (f : Except RiskError Unit → EngM β) (e : RiskEngine) (he : KQ M p e)
    (h : ∀ r e1, KQ M p e1 → NPQ (Inv M p) (f r) e1) :
    NPQ (Inv M p) (tryR (fee_best_effortM M idx now) >>= f) e := by
  have hm := NPQ_and (fee_Q M idx now p e hn he.1) (fee_cursor M idx now e)
  intro r e' hx
  rw [exec_bind, exec_tryR] at hx
  cases hh : (fee_best_effortM M idx now).exec e with
  | mk r1 s =>
    rw [hh] at hx
    have hs := hm _ _ hh
    have hk : KQ M p s := ⟨hs.2.1, by rw [hs.2.2]; exact he.2⟩
    cases r1 with
    | ok a => exact h _ s hk r e' hx
    | error x =>
      cases x with
      | err x => exact h _ s hk r e' hx
      | panic => exact absurd rfl hs.1

theorem cur_set_slot (e e' : RiskEngine) (now : Nat) (h : set_current_slot_monotonic e now = .ok e') :
    e'.crank_cursor = e.crank_cursor := by
  unfold set_current_slot_monotonic at h; vpure

theorem cur_accrue (e e' : RiskEngine) (now o : Nat) (h : accrue_funding e now o = .ok e') :
    e'.crank_cursor = e.crank_cursor := by
  unfold accrue_funding at h; dsimp only at h; vpure

theorem cur_rate (e e' : RiskEngine) (r : Int) (h : set_funding_rate_for_next_interval e r = .ok e') :
    e'.crank_cursor = e.crank_cursor := by
  unfold set_funding_rate_for_next_interval at h; vpure

theorem ks_set_slot {M : Nat} {p : RiskParams} {e e1 : RiskEngine} {now : Nat}
    (h1 : set_current_slot_monotonic e now = .ok e1) (hn : InU 64 now) (he : KQ M p e) : KQ M p e1 :=
  ⟨⟨(pm_set_slot _ _ _ h1).trans he.1.1, set_slot_WF _ _ _ _ he.1.2 hn h1⟩,
    by rw [cur_set_slot _ _ _ h1]; exact he.2⟩

theorem ks_accrue {M : Nat} {p : RiskParams} {e e1 : RiskEngine} {now o : Nat}
    (h1 : accrue_funding e now o = .ok e1) (hn : InU 64 now) (he : KQ M p e) : KQ M p e1 :=
  ⟨⟨(pm_accrue _ _ _ _ h1).trans he.1.1, accrue_funding_WF _ _ _ _ _ he.1.2 hn h1⟩,
    by rw [cur_accrue _ _ _ _ h1]; exact he.2⟩

theorem ks_rate {M : Nat} {p : RiskParams} {e e1 : RiskEngine} {r : Int}
    (h1 : set_funding_rate_for_next_interval e r = .ok e1) (hr : InI 64 r) (he : KQ M p e) : KQ M p e1 :=
  ⟨⟨(pm_rate _ _ _ h1).trans he.1.1, set_funding_rate_WF _ _ _ _ he.1.2 hr h1⟩,
    by rw [cur_rate _ _ _ h1]; exact he.2⟩

theorem ks_sweep_start {M : Nat} {p : RiskParams} {E : RiskEngine} {now : Nat} (hn : InU 64 now)
    (he : KQ M p E) : KQ M p { E with last_full_sweep_start_slot := now, lp_max_abs_sweep := 0 } :=
  ⟨⟨he.1.1, WF_sweep_start _ _ _ hn he.1.2⟩, he.2⟩

theorem ks_last_crank {M : Nat} {p : RiskParams} {E : RiskEngine} {now : Nat} (hn : InU 64 now)
    (he : KQ M p E) : KQ M p { E with last_crank_slot := now } :=
  ⟨⟨he.1.1, WF_last_crank _ _ _ hn he.1.2⟩, he.2⟩

theorem loop_K (M now o : Nat) (fra : Bool) (p : RiskParams) (hb : p.liquidation_fee_bps ≤ 10000)
    (hn : InU 64 now) (ho : InU 64 o) (hM : 0 < M) (E : RiskEngine) (he : KQ M p E) :
    NPQ (Inv M p) (crank_loop M now o fra M
      { idx := E.crank_cursor, slots_scanned := 0, accounts_processed := 0,
        liq_budget := LIQ_BUDGET_PER_CRANK, force_realize_budget := FORCE_REALIZE_BUDGET_PER_CRANK,
        num_liquidations := 0, num_liq_errors := 0, force_realize_closed := 0,
        force_realize_errors := 0, sweep_complete := false }) E :=
  crank_loop_NP M now o fra p hb hn ho hM M _ E he.1 he.2 ⟨Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0⟩

theorem Inv_cursor {M : Nat} {p : RiskParams} {E : RiskEngine} (v : Nat) (h : Inv M p E) :
    Inv M p { E with crank_cursor := usize_as_u16 v } := ⟨h.1, WF_cursor_set _ _ _ h.2⟩

theorem Inv_sweep_done {M : Nat} {p : RiskParams} {E : RiskEngine} {now : Nat} (hn : InU 64 now)
    (h : Inv M p E) : Inv M p { E with last_full_sweep_completed_slot := now, sweep_start_idx := E.crank_cursor, lp_max_abs := E.lp_max_abs_sweep } :=
  ⟨h.1, WF_sweep_done _ _ _ hn h.2⟩

set_option hygiene false in
macro "fkk_step" : tactic => `(tactic| first
  | (with_reducible refine NPQ_pure _ _ (by assumption))
  | (with_reducible refine NPQ_ite _ _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (with_reducible refine NPQ_get_bind_K _ _ (by assumption) (fun _ => ?_))
  | (with_reducible refine NPQ_get_bind _ _ ?_)
  | (with_reducible refine NPQ_liftStep_bind_K _ _ _ (by assumption) (fun _ h1 => ks_set_slot h1 hn (by assumption)) (fun _ _ => ?_))
  | (with_reducible refine NPQ_liftStep_bind_K _ _ _ (by assumption) (fun _ h1 => ks_accrue h1 hn (by assumption)) (fun _ _ => ?_))
  | (with_reducible refine NPQ_liftStep_bind_K _ _ _ (by assumption) (fun _ h1 => ks_rate h1 hr (by assumption)) (fun _ _ => ?_))
  | (with_reducible refine NPQ_set_bind_K _ _ _ (ks_sweep_start hn (by assumption)) (fun _ => ?_))
  | (with_reducible refine NPQ_set_bind_K _ _ _ (ks_last_crank hn (by assumption)) (fun _ => ?_))
  | (with_reducible refine NPQ_tryR_fee_K _ _ hn _ _ (by assumption) (fun _ _ _ => ?_))
  | (with_reducible refine NPQ_pure_bind' _ _ _ ?_)
  | (with_reducible refine NPQ_bind _ _ _ (loop_K _ _ _ _ _ hb hn ho hM _ (by assumption)) (fun _ _ _ => ?_))
  | (with_reducible refine NPQ_modify_bind _ _ _ (Inv_cursor _ (by assumption)) (fun _ => ?_))
  | (with_reducible refine NPQ_modify_bind _ _ _ (Inv_sweep_done hn (by assumption)) (fun _ => ?_))
  | (with_reducible refine NPQ_bind _ _ _ (gc_NP _ hMk _ _ (by assumption)) (fun _ _ _ => ?_))
  | split)

set_option maxHeartbeats 4000000 in
/-- `keeper_crank` (`colada.rs:1703`) never panics: no bitmap word or slab entry it reads is
    missing and no loop counter overflows, whatever the accounts hold, the caller, the slot, the
    oracle and the rate. -/
theorem keeper_crank_NP (M caller now o : Nat) (rate : Int) (ap : Bool) (hMk : MaxAccountsOk M)
    (e : RiskEngine) (h : RiskEngine.WF M e) (hcur : e.crank_cursor < M)
    (hb : e.params.liquidation_fee_bps ≤ 10000) (hn : InU 64 now) (hr : InI 64 rate) :
    NPQ (Inv M e.params) (keeper_crank M caller now o rate ap) e := by
  have hM : 0 < M := by obtain ⟨k, rfl, _⟩ := hMk; exact Nat.two_pow_pos k
  have hK : KQ M e.params e := ⟨⟨rfl, h⟩, hcur⟩
  generalize e.params = p at hK hb ⊢
  unfold keeper_crank
  simp only
  refine NPQ_ite _ _ _ _ (fun _ => NPQ_throw_bind _ _ _ hK.1) (fun hc => ?_)
  have ho : InU 64 o := by
    unfold InU MAX_ORACLE_PRICE at *
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by rfl
    rw [h64]; omega
  repeat' fkk_step

end CrankNP

end ColadaEngine.Percolator
