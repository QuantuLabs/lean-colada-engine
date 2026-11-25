/-
  Kani harnesses 1–49, lane P3: harness 44 `proof_keeper_crank_advances_slot_monotonically`
  (`kani.rs:2285`), its garbage-collection budget clause, over the keeper-crank model of wt/h
  (`Crank.lean`, `KeeperLocal.garbage_collect_dust`), harness 45 `proof_keeper_crank_best_effort_settle`, and harness 19
  `funding_p5_bounded_operations_no_overflow` (`Funding.lean`).
-/
import ColadaEngine.Percolator.Proofs.Keeper

namespace ColadaEngine.Percolator.Kani.Part1P3
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal
set_option autoImplicit false

/-- Helper: a postcondition of the first step's value feeds the continuation. -/
theorem OkPost_bind_post' {α β : Type} (m : EngM α) (f : α → EngM β) (P : α → Prop) (Q : β → Prop)
    (hm : OkPost m P) (hf : ∀ a, P a → OkPost (f a) Q) : OkPost (m >>= f) Q := by
  intro e b e' hx
  rw [exec_bind] at hx
  cases h1 : m.exec e with
  | mk r s =>
    rw [h1] at hx
    cases r with
    | ok a => exact hf a (hm e a s h1) s b e' hx
    | error x => cases hx

/-- Helper. -/
theorem OkPost_have {β : Type} (J : Unit → EngM β) (B : (Unit → EngM β) → EngM β) (P : β → Prop)
    (hJ : ∀ u, OkPost (J u) P) (hB : ∀ j : Unit → EngM β, (∀ u, OkPost (j u) P) → OkPost (B j) P) :
    OkPost (have jp := J; B jp) P := hB J hJ

/-- Helper. -/
theorem OkPost_ite' {β : Type} (c : Prop) [Decidable c] (a b : EngM β) (P : β → Prop)
    (ha : OkPost a P) (hb : OkPost b P) : OkPost (if c then a else b) P := by
  split
  · exact ha
  · exact hb

/-- The dust scan of `garbage_collect_dust` (`colada.rs:1578–1634`) never queues more than
    `GC_CLOSE_BUDGET` slots for freeing, whatever the slab holds and however many slots it scans:
    the budget check at the top of each iteration is the only way a slot is appended. -/
theorem gc_scan_len (M start : Nat) (l : List Nat) :
    ∀ acc : List Nat, acc.length ≤ GC_CLOSE_BUDGET →
      OkPost (gc_scan M start l acc) (fun r => r.length ≤ GC_CLOSE_BUDGET) := by
  induction l with
  | nil => intro acc h; exact OkPost_pure _ _ h
  | cons offset rest ih =>
    intro acc h
    unfold gc_scan
    split
    · exact OkPost_pure _ _ h
    rename_i hlt
    have h2 : (acc ++ [(start + offset) &&& ACCOUNT_IDX_MASK M]).length ≤ GC_CLOSE_BUDGET := by
      simp only [List.length_append, List.length_singleton]; omega
    generalize (start + offset) &&& ACCOUNT_IDX_MASK M = idx at h2 ⊢
    have hr := ih acc h
    have hr2 := ih _ h2
    clear ih h2 h hlt
    show OkPost (usedWord (idx >>> 6) >>= _) _
    apply OkPost_bind; intro w
    dsimp only
    repeat' (first
      | exact hr
      | exact hr2
      | (refine OkPost_ite' _ _ _ _ ?_ ?_)
      | (refine OkPost_bind _ _ _ (fun _ => ?_))
      | split)

/-- `garbage_collect_dust` (`colada.rs:1568`) frees at most `GC_CLOSE_BUDGET` (32) accounts per
    call, for every slab size and every state. -/
theorem gc_len (M : Nat) : OkPost (garbage_collect_dust M) (fun n => n ≤ GC_CLOSE_BUDGET) := by
  unfold garbage_collect_dust
  refine OkPost_bind _ _ _ (fun _ => ?_)
  refine OkPost_bind_post' _ _ _ _ (gc_scan_len M _ _ [] (by decide)) (fun l hl => ?_)
  refine OkPost_bind _ _ _ (fun _ => ?_)
  refine OkPost_bind _ _ _ (fun _ => ?_)
  exact OkPost_pure _ _ hl

/-- Harness 44, GC clause, for every engine, every `MAX_ACCOUNTS`, every caller, slot, oracle and
    rate: a successful `keeper_crank` (`colada.rs:1703`) reports at most `GC_CLOSE_BUDGET` accounts
    freed by garbage collection, so one crank can never sweep away more than 32 slots (the compute
    budget the Rust sizes the crank for). No hypothesis. -/
theorem keeper_crank_gc_budget (M caller now o : Nat) (rate : Int) (ap : Bool) :
    OkPost (keeper_crank M caller now o rate ap) (fun r => r.num_gc_closed ≤ GC_CLOSE_BUDGET) := by
  unfold keeper_crank
  dsimp only
  repeat' (first
    | (refine OkPost_bind_post' _ _ _ _ (gc_len M) (fun n hn => ?_)
       refine OkPost_bind _ _ _ (fun _ => ?_)
       exact OkPost_pure _ _ hn)
    | (refine OkPost_ite' _ _ _ _ ?_ ?_)
    | (refine OkPost_bind _ _ _ (fun _ => ?_))
    | (intro e a e' hx; cases hx)
    | split)

/-- Helper. -/
theorem OkSt_of_OkPost {α : Type} (m : EngM α) (e : RiskEngine) (P : α → Prop) (h : OkPost m P) :
    OkSt m e (fun r _ => P r) := fun a e' hx => h e a e' hx

/-- Helper: the clock write leaves `last_crank_slot` alone and sets `current_slot`. -/
theorem lc_slot (E E' : RiskEngine) (now : Nat) (h : set_current_slot_monotonic E now = .ok E') :
    E'.last_crank_slot = E.last_crank_slot ∧ E'.current_slot = now := by
  unfold set_current_slot_monotonic at h; split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

/-- Helper: funding accrual (`colada.rs:2419`) touches neither clock field. -/
theorem lc_accrue (E E' : RiskEngine) (now o : Nat) (h : accrue_funding E now o = .ok E') :
    E'.last_crank_slot = E.last_crank_slot ∧ E'.current_slot = E.current_slot := by
  unfold accrue_funding at h
  try dsimp only at h
  repeat' (first | (cases h <;> exact ⟨rfl, rfl⟩) | split at h)

/-- Helper: storing the next funding rate touches neither clock field. -/
theorem lc_rate (E E' : RiskEngine) (r : Int) (h : set_funding_rate_for_next_interval E r = .ok E') :
    E'.last_crank_slot = E.last_crank_slot ∧ E'.current_slot = E.current_slot := by
  unfold set_funding_rate_for_next_interval at h
  try dsimp only at h
  repeat' (first | (cases h <;> exact ⟨rfl, rfl⟩) | split at h)

/-- Harness 44, `advanced` clause, for every engine, slab size, caller, oracle and rate: a
    successful `keeper_crank` (`colada.rs:1703`) reports `advanced` exactly when the requested slot
    is past the previous `last_crank_slot` (`colada.rs:1738`); the clock write, the sweep-start
    reset and funding accrual cannot change that answer. Keepers paid per advancing crank are paid
    exactly for advancing ones. No hypothesis (Kani fixed 100 → 200). -/
theorem keeper_crank_advanced (M caller now o : Nat) (rate : Int) (ap : Bool) (e : RiskEngine) :
    OkSt (keeper_crank M caller now o rate ap) e
      (fun r _ => r.advanced = decide (now > e.last_crank_slot)) := by
  unfold keeper_crank
  dsimp only
  refine OkSt_ite _ _ _ _ _ (fun _ => OkSt_throw_bind _ _ _ _) (fun _ => ?_)
  refine OkSt_bind _ _ _ _ ?_
  intro _ E1 h1
  have k1 := lc_slot _ _ _ (liftStep_exec_ok _ _ _ _ h1)
  refine OkSt_get_bind _ _ _ ?_
  refine OkSt_ite _ _ _ _ _ (fun _ => OkSt_set_bind _ _ _ _ ?_) (fun _ => ?_)
  all_goals
    refine OkSt_bind _ _ _ _ ?_
    intro _ E2 h2
    have k2 := lc_accrue _ _ _ _ (liftStep_exec_ok _ _ _ _ h2)
    refine OkSt_bind _ _ _ _ ?_
    intro _ E3 h3
    have k3 := lc_rate _ _ _ (liftStep_exec_ok _ _ _ _ h3)
    have hL : E3.last_crank_slot = e.last_crank_slot := by rw [k3.1, k2.1]; exact k1.1
    refine OkSt_get_bind _ _ _ ?_
    refine OkSt_of_OkPost _ _ _ ?_
    repeat' (first
      | (refine OkPost_pure _ _ ?_; show decide _ = _; rw [hL])
      | (refine OkPost_ite' _ _ _ _ ?_ ?_)
      | (refine OkPost_bind _ _ _ (fun _ => ?_))
      | (intro e a e' hx; cases hx)
      | split)

/-- Harness 45 (`colada.rs:1744–1750`), its real content for every state: the caller's
    best-effort maintenance settle inside `keeper_crank` can never fail the crank. Wrapped in
    `tryR`, it always returns `Ok`: `Ok (Ok ())` with the settled state, or `Ok (Err e)` with the
    state untouched (that error only sets `caller_settle_ok = false`). An undercollateralized
    caller cannot block maintenance for everyone. No hypothesis. -/
theorem caller_settle_never_fails (M idx now : Nat) (e : RiskEngine) :
    (tryR (fee_best_effortM M idx now)).exec e =
      match settle_maintenance_fee_best_effort_for_crank M e idx now with
      | .ok (e', _) => (.ok (.ok ()), e')
      | .error err => (.ok (.error err), e) := by
  rw [exec_tryR]
  have hm : (fee_best_effortM M idx now).exec e =
      match settle_maintenance_fee_best_effort_for_crank M e idx now with
      | .ok (e', _) => (.ok (), e')
      | .error err => (.error (.err err), e) := by
    unfold fee_best_effortM
    rw [exec_bind, exec_get]
    dsimp only
    split
    · rename_i heq; rw [heq]; exact exec_set _ _
    · rename_i heq; rw [heq]; rfl
  rw [hm]
  cases settle_maintenance_fee_best_effort_for_crank M e idx now with
  | ok p => rfl
  | error err => rfl

/-- Helper: the funding-rate cap check (`colada.rs:693`) can only refuse with `Overflow`. -/
theorem val_err (e : RiskEngine) (r : Int) (err : RiskError)
    (h : KeeperLocal.validate_funding_rate e r = .error err) : err = .Overflow := by
  unfold KeeperLocal.validate_funding_rate at h
  split at h
  · cases h; rfl
  · cases h

/-- Harness 19, error clause, first step: storing a funding rate (`colada.rs:2457`) can only fail
    with `Overflow` (rate above the cap). No hypothesis. -/
theorem rate_err_overflow (e : RiskEngine) (r : Int) (err : RiskError)
    (h : set_funding_rate_for_next_interval e r = .error err) : err = .Overflow := by
  unfold set_funding_rate_for_next_interval at h
  split at h
  · cases h; exact val_err _ _ _ ‹_›
  · cases h

/-- Harness 19, error clause, for every state, oracle and elapsed time: funding accrual
    (`colada.rs:2400`) can only fail with `Overflow`, never with any other error and never by
    panicking (the model has no panic path here). Hypothesis `hnow`: the clock does not go back
    (`now ≥ last_funding_slot`; otherwise the Rust returns `Unauthorized`, which Kani never sees
    because it fixes `last_funding_slot = 0`); every caller first passes
    `set_current_slot_monotonic`, and `last_funding_slot ≤ current_slot` is kept by the crank. -/
theorem accrue_err_overflow (e : RiskEngine) (now o : Nat) (err : RiskError)
    (hnow : e.last_funding_slot ≤ now) (h : accrue_funding e now o = .error err) : err = .Overflow := by
  unfold accrue_funding at h
  rw [if_neg (by omega)] at h
  dsimp only at h
  repeat' (first | (cases h <;> rfl) | (cases h; exact val_err _ _ _ ‹_›) | split at h)

/-- Harness 19, positive clause, exact form, for every value: when `|oracle × rate × dt| ≥ 10^4`, a
    successful accrual (`colada.rs:2400`) moves the global funding index by exactly
    `trunc(oracle × rate × dt / 10^4)`, which is nonzero, so funding is really charged.
    Kani's literal clause ("the index changes whenever dt > 0 and rate ≠ 0") holds only within
    its bounds (`price > 10^6`). Hypothesis `hbig` is the threshold of the truncating division by
    `10^4`, nothing else. -/
theorem accrue_index_moves (e e' : RiskEngine) (now o : Nat)
    (hbig : 10000 ≤ ((o : Int) * e.funding_rate_bps_per_slot_last * (u64_sat_sub now e.last_funding_slot : Nat)).natAbs)
    (h : accrue_funding e now o = .ok e') :
    e'.funding_index_qpb_e6 = e.funding_index_qpb_e6 +
      ((o : Int) * e.funding_rate_bps_per_slot_last * (u64_sat_sub now e.last_funding_slot : Nat)).tdiv 10000 ∧
    e'.funding_index_qpb_e6 ≠ e.funding_index_qpb_e6 := by
  unfold accrue_funding at h
  simp only at h
  by_cases h1 : now < e.last_funding_slot
  · simp only [h1, ↓reduceIte] at h; cases h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : u64_sat_sub now e.last_funding_slot = 0
    · rw [h2] at hbig; simp at hbig
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : o = 0 ∨ o > MAX_ORACLE_PRICE
      · simp only [h3, ↓reduceIte] at h; cases h
      · simp only [h3, ↓reduceIte] at h
        cases hv : KeeperLocal.validate_funding_rate e e.funding_rate_bps_per_slot_last with
        | error => simp only [hv] at h; cases h
        | ok u =>
          cases u
          simp only [hv] at h
          by_cases h4 : u64_sat_sub now e.last_funding_slot > FUNDING_MAX_DT
          · simp only [h4, ↓reduceIte] at h
            by_cases h5 : e.funding_rate_bps_per_slot_last = 0
            · rw [h5] at hbig; simp at hbig
            · rw [if_neg h5] at h; cases h
          · simp only [h4, ↓reduceIte] at h
            cases hd : funding_delta (↑o) e.funding_rate_bps_per_slot_last ↑(u64_sat_sub now e.last_funding_slot) with
            | none => simp only [hd] at h; cases h
            | some delta =>
              simp only [hd] at h
              cases ha : i128_checked_add e.funding_index_qpb_e6 delta with
              | none => simp only [ha] at h; cases h
              | some fi =>
                simp only [ha] at h; cases h
                have hfi : fi = e.funding_index_qpb_e6 + delta := chkI_some2 ha
                have hD := funding_delta_some hd
                refine ⟨by rw [hfi, hD], ?_⟩
                show fi ≠ _
                have hdz : delta ≠ 0 := by
                  rw [hD]
                  generalize (o : Int) * e.funding_rate_bps_per_slot_last * ((u64_sat_sub now e.last_funding_slot : Nat) : Int) = v at *
                  by_cases hv0 : 0 ≤ v
                  · rw [tdiv_e4_nonneg _ hv0]; omega
                  · rw [tdiv_e4_nonpos _ (by omega)]; omega
                omega

end ColadaEngine.Percolator.Kani.Part1P3
