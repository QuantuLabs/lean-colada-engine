/-
  Kani harness 89 (`proof_keeper_crank_preserves_inv`, kani.rs:4416): the harness's fixture is rebuilt on
  the executable model at `MAX_ACCOUNTS = 4` (`kani.rs:43`) and the kernel runs `keeper_crank`
  for every slot the harness admits, with the canonical invariant checked by
  `canonCheck` (`FinalFF.lean`) before and after.
-/
import ColadaEngine.Percolator.Kani.FinalFF2

namespace ColadaEngine.Percolator.KaniFM
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-! ## Harness 89 -/

/-- `kani.rs:4417–4424`: vault 100 000, slot 100, last crank at 50; one user (slot 0) with
    capital 10 000 written directly; `recompute_aggregates`. -/
def h89Pre : Option (RiskEngine × Nat) := do
  let e ← RiskEngine.new 4 kaniTestParams
  let e := { e with vault := 100000, current_slot := 100, last_crank_slot := 50 }
  let (e, caller) ← (add_user e 0).toOption
  let e := setAcct e caller { acct e caller with capital := 10000 }
  pure (recompute_aggregates 4 e, caller)

/-- The invariant holds before, the crank at `now` succeeds (the harness's `assert_ok!`), and
    afterwards the invariant holds and `last_crank_slot = now`. -/
def h89Check (now : Nat) : Bool :=
  match h89Pre with
  | some (e, caller) =>
    canonCheck 4 e &&
    match (keeper_crank 4 caller now 1000000 0 false).exec e with
    | (.ok _, e') => canonCheck 4 e' && decide (e'.last_crank_slot = now)
    | (.error _, _) => false
  | none => false

theorem h89Check_all : allFrom (fun x => h89Check x.toNat) 100 101 = true := by decide +kernel

theorem h89Check_sound {now : Nat} (h : h89Check now = true) :
    ∃ e caller, h89Pre = some (e, caller) ∧ CanonInv 4 e ∧
      ∃ out e', (keeper_crank 4 caller now 1000000 0 false).exec e = (.ok out, e') ∧
        CanonInv 4 e' ∧ e'.last_crank_slot = now := by
  unfold h89Check at h
  split at h
  · next e caller hp =>
    rw [Bool.and_eq_true] at h
    refine ⟨e, caller, hp, canonCheck_sound h.1, ?_⟩
    have h2 := h.2
    split at h2
    · next out e' hx =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨out, e', hx, canonCheck_sound h2.1, h2.2⟩
    · cases h2
  · cases h

/-- **Harness 89 holds as stated**: for every `now_slot` the harness admits (`50 < now ≤ 200`
    and `now ≥ current_slot = 100`, its `kani::assume`s), the one-account engine satisfies the
    canonical invariant, `keeper_crank(caller, now, 10^6, 0, false)` succeeds, and afterwards the
    canonical invariant holds — `c_tot + insurance ≤ vault`, exact aggregates, free list, cursors,
    every account's PA1/PA2/PA4 — and `last_crank_slot = now`. -/
theorem kani89_keeper_crank_preserves_inv {now : Nat} (h1 : 100 ≤ now) (h2 : now ≤ 200) :
    ∃ e caller, h89Pre = some (e, caller) ∧ CanonInv 4 e ∧
      ∃ out e', (keeper_crank 4 caller now 1000000 0 false).exec e = (.ok out, e') ∧
        CanonInv 4 e' ∧ e'.last_crank_slot = now := by
  apply h89Check_sound
  have := allFrom_sound h89Check_all (now : Int) (by omega) (by omega)
  simpa using this

end ColadaEngine.Percolator.KaniFM
