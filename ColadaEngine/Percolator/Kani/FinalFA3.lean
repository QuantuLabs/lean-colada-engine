/-
  Kani harnesses 44 `proof_keeper_crank_advances_slot_monotonically` (`kani.rs:2285`) and 45
  `proof_keeper_crank_best_effort_settle` (`kani.rs:2338`): the crank's `is_ok()`, error half.
  On every engine in the harnesses' situation (valid oracle, clock not going back, no stored
  funding rate, a funding rate within the cap) `keeper_crank` (`Crank.lean`, `colada.rs:1703`)
  never returns an `Err(RiskError)`; whatever the caller's fee settlement, liquidation or dust
  collection does is counted, never returned (lane Q2's `NoErr` lemmas).
-/
import ColadaEngine.Percolator.Kani.Part2Q2b

namespace ColadaEngine.Percolator.Kani.FinalFA3
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal
set_option autoImplicit false

/-- No `Err(RiskError)` from `m` started in state `e` satisfies anything but `Q`. -/
def ErrAt {α : Type} (m : EngM α) (e : RiskEngine) (Q : RiskError → Prop) : Prop :=
  ∀ r e', m.exec e = (.error (.err r), e') → Q r

theorem ErrAt_of_ErrIn {α : Type} {m : EngM α} {Q : RiskError → Prop} (e : RiskEngine)
    (h : ErrIn m Q) : ErrAt m e Q := fun r e' hx => h e r e' hx

theorem ErrAt_ite {α : Type} {c : Prop} [Decidable c] {a b : EngM α} {e : RiskEngine}
    {Q : RiskError → Prop} (ha : c → ErrAt a e Q) (hb : ¬c → ErrAt b e Q) :
    ErrAt (if c then a else b) e Q := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

theorem ErrAt_get_bind {β : Type} {f : RiskEngine → EngM β} {e : RiskEngine}
    {Q : RiskError → Prop} (h : ErrAt (f e) e Q) : ErrAt (get >>= f) e Q := by
  intro r e' hx; rw [exec_bind, exec_get] at hx; exact h r e' hx

theorem ErrAt_set_bind {β : Type} {x : RiskEngine} {f : PUnit → EngM β} {e : RiskEngine}
    {Q : RiskError → Prop} (h : ErrAt (f ()) x Q) : ErrAt (set x >>= f) e Q := by
  intro r e' hx; rw [exec_bind, exec_set] at hx; exact h r e' hx

/-- A step that succeeds from `e` hands the continuation its new state. -/
theorem ErrAt_liftStep_bind {β : Type} {g : RiskEngine → Result RiskEngine}
    {f : Unit → EngM β} {e e2 : RiskEngine} {Q : RiskError → Prop} (hg : g e = .ok e2)
    (h : ErrAt (f ()) e2 Q) : ErrAt (liftStep g >>= f) e Q := by
  intro r e' hx
  have k : (liftStep g).exec e = (.ok (), e2) := by
    unfold liftStep
    rw [exec_bind, exec_get]
    dsimp only
    rw [hg]
    exact exec_set _ _
  rw [exec_bind, k] at hx
  exact h r e' hx

/-- With a zero rate the funding index moves by exactly 0 (`colada.rs:2425`). -/
theorem fd0 (p dt : Int) : funding_delta p 0 dt = some 0 := by
  have h0 : chkI 128 0 = some 0 := by decide
  simp only [funding_delta, i128_checked_mul, i128_checked_div, Int.mul_zero, h0]
  simp [h0]

/-- With no stored funding rate (`RiskEngine::new`), funding accrual (`colada.rs:2400`) never
    fails once the clock has not gone back and the oracle is valid: the index stays put and only
    the funding clock moves. `hfi`: the index is an `i128` (`RiskEngine.WF`). -/
theorem accrue_zero_rate_ok (e : RiskEngine) (now o : Nat) (hlf : e.last_funding_slot ≤ now)
    (ho : ¬(o = 0 ∨ o > MAX_ORACLE_PRICE)) (hr0 : e.funding_rate_bps_per_slot_last = 0)
    (hfi : InI 128 e.funding_index_qpb_e6) :
    ∃ e2, accrue_funding e now o = .ok e2 ∧ e2.funding_rate_bps_per_slot_last = 0 ∧
      e2.params = e.params := by
  have hv : KeeperLocal.validate_funding_rate e 0 = .ok () := by
    unfold KeeperLocal.validate_funding_rate; rw [if_neg (by simp [i64_unsigned_abs])]
  have ha : i128_checked_add e.funding_index_qpb_e6 0 = some e.funding_index_qpb_e6 := by
    unfold i128_checked_add chkI
    simp only [Int.add_zero]
    unfold InI at hfi
    rw [if_pos hfi]
  unfold accrue_funding
  rw [if_neg (show ¬ now < e.last_funding_slot by omega)]
  simp only [ho, if_false, hr0, hv, fd0, ha]
  split
  · exact ⟨e, rfl, hr0, rfl⟩
  · split
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨_, rfl, rfl, rfl⟩

/-- The accrual step of the crank prologue, with no stored rate, hands on a state with the same
    parameters. -/
theorem ErrAt_accrue_bind {β : Type} {f : Unit → EngM β} {E : RiskEngine} {now o : Nat}
    {Q : RiskError → Prop} (hlf : E.last_funding_slot ≤ now)
    (ho : ¬(o = 0 ∨ o > MAX_ORACLE_PRICE)) (hr0 : E.funding_rate_bps_per_slot_last = 0)
    (hfi : InI 128 E.funding_index_qpb_e6)
    (h : ∀ E2 : RiskEngine, E2.params = E.params → ErrAt (f ()) E2 Q) :
    ErrAt (liftStep (fun e => accrue_funding e now o) >>= f) E Q := by
  obtain ⟨E2, hacc, -, hp2⟩ := accrue_zero_rate_ok E now o hlf ho hr0 hfi
  exact ErrAt_liftStep_bind hacc (h E2 hp2)

attribute [local irreducible] ErrIn NoErr crank_loop garbage_collect_dust tryR in
/-- Harnesses 44 and 45, error half of `result.is_ok()`, for every engine, every `MAX_ACCOUNTS`,
    every caller and every account population (including an undercollateralized caller whose fees
    exceed its capital, harness 45): the keeper crank never returns an `Err(RiskError)`. No user's
    state can block the permissionless crank.
    Hypotheses, each the harnesses' situation: `ho` a valid oracle (they pass 10^6); `hcs`, `hlf`
    the clock does not go back (100 → 200, 0 → 100 000); `hr0` no stored funding rate
    (`RiskEngine::new`); `hrate` the new rate within the cap (they pass 0); `hfi` the funding
    index an `i128` (`RiskEngine.WF`). A panic (index outside the slab, counter overflow) is the
    separate no-panic question. -/
theorem keeper_crank_no_risk_error (M caller_idx now_slot oracle_price : Nat) (funding_rate : Int)
    (allow_panic : Bool) (e : RiskEngine)
    (ho : ¬(oracle_price = 0 ∨ oracle_price > MAX_ORACLE_PRICE))
    (hcs : e.current_slot ≤ now_slot) (hlf : e.last_funding_slot ≤ now_slot)
    (hr0 : e.funding_rate_bps_per_slot_last = 0)
    (hrate : i64_unsigned_abs funding_rate ≤ KeeperLocal.effective_max_funding_rate_bps_per_slot e)
    (hfi : InI 128 e.funding_index_qpb_e6) :
    ∀ r e', (keeper_crank M caller_idx now_slot oracle_price funding_rate allow_panic).exec e ≠
      (.error (.err r), e') := by
  intro r e' hx
  suffices h : ErrAt (keeper_crank M caller_idx now_slot oracle_price funding_rate allow_panic) e
      (fun _ => False) from h r e' hx
  unfold keeper_crank
  dsimp only
  refine ErrAt_ite (fun h => absurd h ho) (fun _ => ?_)
  have h1 : KeeperLocal.set_current_slot_monotonic e now_slot = .ok { e with current_slot := now_slot } := by
    unfold KeeperLocal.set_current_slot_monotonic; rw [if_neg (by omega)]
  refine ErrAt_liftStep_bind h1 ?_
  refine ErrAt_get_bind ?_
  refine ErrAt_ite (fun _ => ErrAt_set_bind ?_) (fun _ => ?_)
  all_goals
    refine ErrAt_accrue_bind (by exact hlf) ho (by exact hr0) (by exact hfi) (fun E2 hp2 => ?_)
    have hset : set_funding_rate_for_next_interval E2 funding_rate =
        .ok { E2 with funding_rate_bps_per_slot_last := funding_rate } := by
      unfold set_funding_rate_for_next_interval KeeperLocal.validate_funding_rate
      rw [if_neg (by
        unfold KeeperLocal.effective_max_funding_rate_bps_per_slot
        unfold KeeperLocal.effective_max_funding_rate_bps_per_slot at hrate
        rw [hp2]; exact Nat.not_lt.mpr hrate)]
    refine ErrAt_liftStep_bind hset ?_
    refine ErrAt_of_ErrIn _ ?_
    repeat' first
      | (intro _)
      | exact ErrIn_of_NoErr _ (NoErr_crank_loop _ _ _ _ _ _)
      | exact ErrIn_of_NoErr _ (NoErr_garbage_collect_dust _)
      | exact ErrIn_of_NoErr _ (NoErr_tryR _)
      | exact ErrIn_of_NoErr _ NoErr_get
      | exact ErrIn_of_NoErr _ (NoErr_set _)
      | exact ErrIn_of_NoErr _ (NoErr_modify _)
      | exact ErrIn_of_NoErr _ (NoErr_pure _)
      | (apply ErrIn_bind)
      | (apply ErrIn_ite)
      | split

end ColadaEngine.Percolator.Kani.FinalFA3
