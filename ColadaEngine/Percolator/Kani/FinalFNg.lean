/-
  `percolator/tests/kani.rs` harness 119 (`proof_gap3_multi_step_lifecycle_conservation`), steps 3
  and 4 (crank with funding, closing trade) and the final touches, evaluated by the kernel on the
  executable model at `MAX_ACCOUNTS = 4`.
-/
import ColadaEngine.Percolator.Kani.FinalFF3
import ColadaEngine.Percolator.Kani.FinalFNf

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- `true` when, after steps 1–2 of the harness, the crank at slot 50 (oracle `o`, rate `fr`)
    succeeds with the canonical invariant, the closing trade of −100 at slot 50 and oracle `o`
    succeeds with the canonical invariant, and after both touches the vault covers capital plus
    insurance. -/
def h119Check (o : Nat) (fr : Int) : Bool :=
  match h119Deposits with
  | some (.ok (e, user, lp)) =>
    match execute_trade 4 NoOpMatcher e lp user 0 1000000 100 with
    | .ok e1 =>
      match (keeper_crank 4 user 50 o fr false).exec e1 with
      | (.ok _, e2) =>
        canonCheck 4 e2 &&
        match execute_trade 4 NoOpMatcher e2 lp user 50 o (-100) with
        | .ok e3 => canonCheck 4 e3 && conservationFast (touchKeep (touchKeep e3 user) lp)
        | .error _ => false
      | (.error _, _) => false
    | .error _ => false
  | _ => false

theorem h119Check_sound {o : Nat} {fr : Int} (h : h119Check o fr = true) :
    ∃ e user lp e1, h119Deposits = some (.ok (e, user, lp)) ∧
      execute_trade 4 NoOpMatcher e lp user 0 1000000 100 = .ok e1 ∧
      ∃ out e2, (keeper_crank 4 user 50 o fr false).exec e1 = (.ok out, e2) ∧ CanonInv 4 e2 ∧
        ∃ e3, execute_trade 4 NoOpMatcher e2 lp user 50 o (-100) = .ok e3 ∧ CanonInv 4 e3 ∧
          conservationFast (touchKeep (touchKeep e3 user) lp) = true := by
  unfold h119Check at h
  split at h
  · next e user lp hp =>
    split at h
    · next e1 h1 =>
      split at h
      · next out e2 h2 =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨hc2, h⟩ := h
        split at h
        · next e3 h3 =>
          simp only [Bool.and_eq_true] at h
          exact ⟨e, user, lp, e1, hp, h1, out, e2, h2, canonCheck_sound hc2, e3, h3,
            canonCheck_sound h.1, h.2⟩
        · cases h
      · cases h
    · cases h
  · cases h

/-- The oracle prices at which every admitted funding rate is evaluated: both ends of the
    harness's range, its centre and the two quarter points. -/
def h119Oracles : List Nat := [950000, 975000, 1000000, 1025000, 1050000]

theorem h119_o0 : allFrom (h119Check 950000) (-9) 19 = true := by decide +kernel
theorem h119_o1 : allFrom (h119Check 975000) (-9) 19 = true := by decide +kernel
theorem h119_o2 : allFrom (h119Check 1000000) (-9) 19 = true := by decide +kernel
theorem h119_o3 : allFrom (h119Check 1025000) (-9) 19 = true := by decide +kernel
theorem h119_o4 : allFrom (h119Check 1050000) (-9) 19 = true := by decide +kernel

/-- **Harness 119, steps 3 and 4, at five oracle prices and every funding rate** (Kani: oracle in
    `[950 000, 1 050 000]`, rate in `(−10, 10)`): after the deposits and the opening trade of
    steps 1–2, the keeper crank at slot 50 that charges funding at any admitted rate and marks to
    an oracle of 950 000, 975 000, 10^6, 1 025 000 or 1 050 000 succeeds with the canonical
    invariant ("INV after crank"), the closing trade of −100 at that oracle succeeds with the
    canonical invariant ("INV after close trade"), and after the two `touch_account` calls the
    vault still covers capital plus insurance (`conservation_fast_no_funding`). Evaluated by the
    kernel; the other oracle prices of the range are not covered. Hypotheses: `ho` the oracle is
    one of the five; `h1`, `h2` the harness's own bound on the rate. -/
theorem kani119_steps34_at_oracles {o : Nat} {fr : Int} (ho : o ∈ h119Oracles) (h1 : -10 < fr)
    (h2 : fr < 10) :
    ∃ e user lp e1, h119Deposits = some (.ok (e, user, lp)) ∧
      execute_trade 4 NoOpMatcher e lp user 0 1000000 100 = .ok e1 ∧
      ∃ out e2, (keeper_crank 4 user 50 o fr false).exec e1 = (.ok out, e2) ∧ CanonInv 4 e2 ∧
        ∃ e3, execute_trade 4 NoOpMatcher e2 lp user 50 o (-100) = .ok e3 ∧ CanonInv 4 e3 ∧
          conservationFast (touchKeep (touchKeep e3 user) lp) = true := by
  apply h119Check_sound
  have hr : (-9 : Int) ≤ fr ∧ fr < -9 + (19 : Nat) := by omega
  simp only [h119Oracles, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · exact allFrom_sound h119_o0 fr hr.1 hr.2
  · exact allFrom_sound h119_o1 fr hr.1 hr.2
  · exact allFrom_sound h119_o2 fr hr.1 hr.2
  · exact allFrom_sound h119_o3 fr hr.1 hr.2
  · exact allFrom_sound h119_o4 fr hr.1 hr.2

end ColadaEngine.Percolator.Kani.FN
