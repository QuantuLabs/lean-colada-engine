/-
  `percolator/tests/kani.rs` harness 118 (`proof_gap3_conservation_crank_funding_positions`): a
  keeper crank with a funding rate over an open position, evaluated by the kernel on the
  executable model at `MAX_ACCOUNTS = 4`.
-/
import ColadaEngine.Percolator.Kani.FinalFF2
import ColadaEngine.Percolator.Kani.FinalFNe

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- `kani.rs:6297–6313`: vault 200 000, insurance 10 000, slot 100, last crank and sweep start at
    50; user deposits 30 000, LP 100 000, the user buys 100 at 10^6. -/
def h118Pre : Option (Result (RiskEngine × Nat × Nat)) := do
  let e ← RiskEngine.new 4 kaniTestParams
  let e := { e with vault := 200000, insurance_fund := { e.insurance_fund with balance := 10000 },
                    current_slot := 100, last_crank_slot := 50,
                    last_full_sweep_start_slot := 50 }
  let (e, user) ← (add_user e 0).toOption
  let (e, lp) ← (add_lp e (Array.replicate 32 1) ZERO32 0).toOption
  pure do
    let e ← deposit 4 e user 30000 100
    let e ← deposit 4 e lp 100000 100
    let e ← execute_trade 4 NoOpMatcher e lp user 100 1000000 100
    pure (e, user, lp)

/-- The two `let _ = touch_account(..)` calls: an error leaves the state as it was. -/
def touchKeep (e : RiskEngine) (i : Nat) : RiskEngine :=
  match Percolator.touch_account 4 e i with
  | .ok e' => e'
  | .error _ => e

/-- `true` when the crank at slot 150, oracle `o`, rate `fr` succeeds and, after both touches,
    the canonical invariant and `conservation_fast_no_funding` hold. -/
def h118Check (o : Nat) (fr : Int) : Bool :=
  match h118Pre with
  | some (.ok (e, user, lp)) =>
    match (keeper_crank 4 user 150 o fr false).exec e with
    | (.ok _, e') =>
      let e'' := touchKeep (touchKeep e' user) lp
      canonCheck 4 e'' && conservationFast e''
    | (.error _, _) => false
  | _ => false

/-- The oracle prices at which every admitted funding rate is evaluated: both ends of the
    harness's range, its centre and the two quarter points. -/
def h118Oracles : List Nat := [900000, 950000, 1000000, 1050000, 1100000]

theorem h118_o0 : allFrom (h118Check 900000) (-49) 99 = true := by decide +kernel
theorem h118_o1 : allFrom (h118Check 950000) (-49) 99 = true := by decide +kernel
theorem h118_o2 : allFrom (h118Check 1000000) (-49) 99 = true := by decide +kernel
theorem h118_o3 : allFrom (h118Check 1050000) (-49) 99 = true := by decide +kernel
theorem h118_o4 : allFrom (h118Check 1100000) (-49) 99 = true := by decide +kernel

theorem h118Check_sound {o : Nat} {fr : Int} (h : h118Check o fr = true) :
    ∃ e user lp, h118Pre = some (.ok (e, user, lp)) ∧
      ∃ out e', (keeper_crank 4 user 150 o fr false).exec e = (.ok out, e') ∧
        CanonInv 4 (touchKeep (touchKeep e' user) lp) ∧
        conservationFast (touchKeep (touchKeep e' user) lp) = true := by
  unfold h118Check at h
  split at h
  · next e user lp hp =>
    refine ⟨e, user, lp, hp, ?_⟩
    split at h
    · next out e' hx =>
      simp only [Bool.and_eq_true] at h
      exact ⟨out, e', hx, canonCheck_sound h.1, h.2⟩
    · cases h
  · cases h

/-- **Harness 118 at five oracle prices, for every funding rate** (Kani: oracle in
    `[900 000, 1 100 000]`, rate in `(−50, 50)`): after a user buys 100 from the LP at 10^6, a
    keeper crank at slot 150 that charges funding at any admitted rate and marks the position to
    an oracle of 900 000, 950 000, 10^6, 1 050 000 or 1 100 000 succeeds, and after the two
    `touch_account` calls the canonical invariant holds and the vault still covers capital plus
    insurance (`conservation_fast_no_funding`). Evaluated by the kernel; the other oracle prices of
    the harness's range are not covered. Hypotheses: `ho` the oracle is one of the five; `h1`,
    `h2` the harness's own bound on the rate. -/
theorem kani118_at_oracles {o : Nat} {fr : Int} (ho : o ∈ h118Oracles) (h1 : -50 < fr)
    (h2 : fr < 50) :
    ∃ e user lp, h118Pre = some (.ok (e, user, lp)) ∧
      ∃ out e', (keeper_crank 4 user 150 o fr false).exec e = (.ok out, e') ∧
        CanonInv 4 (touchKeep (touchKeep e' user) lp) ∧
        conservationFast (touchKeep (touchKeep e' user) lp) = true := by
  apply h118Check_sound
  have hr : (-49 : Int) ≤ fr ∧ fr < -49 + (99 : Nat) := by omega
  simp only [h118Oracles, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · exact allFrom_sound h118_o0 fr hr.1 hr.2
  · exact allFrom_sound h118_o1 fr hr.1 hr.2
  · exact allFrom_sound h118_o2 fr hr.1 hr.2
  · exact allFrom_sound h118_o3 fr hr.1 hr.2
  · exact allFrom_sound h118_o4 fr hr.1 hr.2

end ColadaEngine.Percolator.Kani.FN
