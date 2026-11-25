/-
  Kani harness 97 (`proof_crank_with_funding_preserves_inv`, kani.rs:4755): the harness's
  fixture is rebuilt on the executable model at `MAX_ACCOUNTS = 4` (`kani.rs:43`) and the kernel
  runs `keeper_crank` for every funding rate the harness admits, with the canonical invariant
  checked by `canonCheck` (`FinalFF.lean`) before and after.
-/
import ColadaEngine.Percolator.Kani.FinalFF2

namespace ColadaEngine.Percolator.KaniFM
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-! ## Harness 97 -/

/-- `kani.rs:4756–4772`: vault 100 000, insurance 10 000, slot 100, last crank and sweep start at
    50; user (slot 0) deposits 10 000, LP (slot 1, matcher `[1; 32]`) 50 000; the user buys 50 at
    10^6 from the LP. -/
def h97Pre : Option (Result (RiskEngine × Nat)) := do
  let e ← RiskEngine.new 4 kaniTestParams
  let e := { e with vault := 100000, insurance_fund := { e.insurance_fund with balance := 10000 },
                    current_slot := 100, last_crank_slot := 50,
                    last_full_sweep_start_slot := 50 }
  let (e, user) ← (add_user e 0).toOption
  let (e, lp) ← (add_lp e (Array.replicate 32 1) ZERO32 0).toOption
  pure do
    let e ← deposit 4 e user 10000 100
    let e ← deposit 4 e lp 50000 100
    let e ← execute_trade 4 NoOpMatcher e lp user 100 1000000 50
    pure (e, user)

/-- The API-built state satisfies the invariant, the crank with funding rate `r` succeeds, and
    afterwards the invariant holds and `last_crank_slot = 100`. -/
def h97Check (r : Int) : Bool :=
  match h97Pre with
  | some (.ok (e, user)) =>
    canonCheck 4 e &&
    match (keeper_crank 4 user 100 1000000 r false).exec e with
    | (.ok _, e') => canonCheck 4 e' && decide (e'.last_crank_slot = 100)
    | (.error _, _) => false
  | _ => false

theorem h97c0 : allFrom h97Check (-99) 50 = true := by decide +kernel
theorem h97c1 : allFrom h97Check (-49) 50 = true := by decide +kernel
theorem h97c2 : allFrom h97Check 1 50 = true := by decide +kernel
theorem h97c3 : allFrom h97Check 51 49 = true := by decide +kernel

theorem h97Check_all {r : Int} (h1 : -100 < r) (h2 : r < 100) : h97Check r = true := by
  by_cases a : r < -49
  · exact allFrom_sound h97c0 r (by omega) (by omega)
  by_cases b : r < 1
  · exact allFrom_sound h97c1 r (by omega) (by omega)
  by_cases c : r < 51
  · exact allFrom_sound h97c2 r (by omega) (by omega)
  · exact allFrom_sound h97c3 r (by omega) (by omega)

theorem h97Check_sound {r : Int} (h : h97Check r = true) :
    ∃ e user, h97Pre = some (.ok (e, user)) ∧ CanonInv 4 e ∧
      ∃ out e', (keeper_crank 4 user 100 1000000 r false).exec e = (.ok out, e') ∧
        CanonInv 4 e' ∧ e'.last_crank_slot = 100 := by
  unfold h97Check at h
  split at h
  · next e user hp =>
    rw [Bool.and_eq_true] at h
    refine ⟨e, user, hp, canonCheck_sound h.1, ?_⟩
    have h2 := h.2
    split at h2
    · next out e' hx =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨out, e', hx, canonCheck_sound h2.1, h2.2⟩
    · cases h2
  · cases h

/-- **Harness 97 holds as stated**: for every funding rate `−100 < r < 100` (the harness's
    `kani::assume`), the state built through the public API (two deposits and a trade that opens
    ±50) satisfies the canonical invariant, `keeper_crank(user, 100, 10^6, r, false)` succeeds,
    and afterwards the canonical invariant holds and `last_crank_slot = 100`. -/
theorem kani97_crank_with_funding_preserves_inv {r : Int} (h1 : -100 < r) (h2 : r < 100) :
    ∃ e user, h97Pre = some (.ok (e, user)) ∧ CanonInv 4 e ∧
      ∃ out e', (keeper_crank 4 user 100 1000000 r false).exec e = (.ok out, e') ∧
        CanonInv 4 e' ∧ e'.last_crank_slot = 100 :=
  h97Check_sound (h97Check_all h1 h2)

end ColadaEngine.Percolator.KaniFM
