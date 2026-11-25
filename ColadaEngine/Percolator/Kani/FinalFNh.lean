/-
  `percolator/tests/kani.rs` harness 79 (`proof_execute_trade_preserves_inv`): the trade succeeds
  (the harness's non-vacuity `assert_ok!`), evaluated by the kernel on the executable model at
  `MAX_ACCOUNTS = 4` for every admitted size at five oracle prices.
-/
import ColadaEngine.Percolator.Kani.FinalFNg

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- `true` when the size is the excluded 0 or the harness's trade at oracle `o` succeeds. -/
def h79Ok (o : Nat) (size : Int) : Bool :=
  size == 0 ||
    match h79Setup with
    | some (e, user, lp) =>
      match execute_trade 4 NoOpMatcher e lp user 100 o size with
      | .ok _ => true
      | .error _ => false
    | none => false

theorem h79Ok_sound {o : Nat} {size : Int} (hs : size ≠ 0) (h : h79Ok o size = true) :
    ∃ e user lp e', h79Setup = some (e, user, lp) ∧
      execute_trade 4 NoOpMatcher e lp user 100 o size = .ok e' := by
  unfold h79Ok at h
  simp only [Bool.or_eq_true, beq_iff_eq, hs, false_or] at h
  split at h
  · next e user lp hp =>
    split at h
    · next e' h1 => exact ⟨e, user, lp, e', hp, h1⟩
    · cases h
  · cases h

/-- The oracle prices at which every admitted size is evaluated: both ends of the harness's range,
    its centre and the two quarter points. -/
def h79Oracles : List Nat := [900000, 950000, 1000000, 1050000, 1100000]

theorem h79_o0 : allFrom (h79Ok 900000) (-100) 201 = true := by decide +kernel
theorem h79_o1 : allFrom (h79Ok 950000) (-100) 201 = true := by decide +kernel
theorem h79_o2 : allFrom (h79Ok 1000000) (-100) 201 = true := by decide +kernel
theorem h79_o3 : allFrom (h79Ok 1050000) (-100) 201 = true := by decide +kernel
theorem h79_o4 : allFrom (h79Ok 1100000) (-100) 201 = true := by decide +kernel

/-- **Harness 79's trade succeeds at five oracle prices, for every size** (Kani: size in
    `[−100, 100]` without 0, oracle in `[900 000, 1 100 000]`): on the harness's state the trade
    through `NoOpMatcher` at an oracle of 900 000, 950 000, 10^6, 1 050 000 or 1 100 000 succeeds
    for every admitted size, so `kani79_inv_positions` applies to an actual post-state there.
    Evaluated by the kernel; the other oracle prices of the range are not covered. Hypotheses:
    `ho` the oracle is one of the five; `h1`, `h2`, `h0` the harness's own bounds on the size. -/
theorem kani79_ok_at_oracles {o : Nat} {size : Int} (ho : o ∈ h79Oracles) (h1 : -100 ≤ size)
    (h2 : size ≤ 100) (h0 : size ≠ 0) :
    ∃ e user lp e', h79Setup = some (e, user, lp) ∧
      execute_trade 4 NoOpMatcher e lp user 100 o size = .ok e' := by
  apply h79Ok_sound h0
  have hr : (-100 : Int) ≤ size ∧ size < -100 + (201 : Nat) := by omega
  simp only [h79Oracles, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl
  · exact allFrom_sound h79_o0 size hr.1 hr.2
  · exact allFrom_sound h79_o1 size hr.1 hr.2
  · exact allFrom_sound h79_o2 size hr.1 hr.2
  · exact allFrom_sound h79_o3 size hr.1 hr.2
  · exact allFrom_sound h79_o4 size hr.1 hr.2

end ColadaEngine.Percolator.Kani.FN
