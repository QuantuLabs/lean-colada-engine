/-
  `percolator/tests/kani.rs` harness 79: the kernel evaluation of `FinalFNh.lean` at twelve more
  oracle prices (a grid of step 12 500).
-/
import ColadaEngine.Percolator.Kani.FinalFNj

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

theorem h79_p0 : allFrom (h79Ok 912500) (-100) 201 = true := by decide +kernel
theorem h79_p1 : allFrom (h79Ok 925000) (-100) 201 = true := by decide +kernel
theorem h79_p2 : allFrom (h79Ok 937500) (-100) 201 = true := by decide +kernel
theorem h79_p3 : allFrom (h79Ok 962500) (-100) 201 = true := by decide +kernel
theorem h79_p4 : allFrom (h79Ok 975000) (-100) 201 = true := by decide +kernel
theorem h79_p5 : allFrom (h79Ok 987500) (-100) 201 = true := by decide +kernel
theorem h79_p6 : allFrom (h79Ok 1012500) (-100) 201 = true := by decide +kernel
theorem h79_p7 : allFrom (h79Ok 1025000) (-100) 201 = true := by decide +kernel
theorem h79_p8 : allFrom (h79Ok 1037500) (-100) 201 = true := by decide +kernel
theorem h79_p9 : allFrom (h79Ok 1062500) (-100) 201 = true := by decide +kernel
theorem h79_p10 : allFrom (h79Ok 1075000) (-100) 201 = true := by decide +kernel
theorem h79_p11 : allFrom (h79Ok 1087500) (-100) 201 = true := by decide +kernel

/-- The seventeen oracle prices of harness 79's grid: `[900 000, 1 100 000]` in steps of 12 500. -/
def h79Grid : List Nat := [900000, 912500, 925000, 937500, 950000, 962500, 975000, 987500, 1000000, 1012500, 1025000, 1037500, 1050000, 1062500, 1075000, 1087500, 1100000]

/-- **Harness 79's trade succeeds on a grid of seventeen oracle prices, for every size** (Kani:
    size in `[−100, 100]` without 0, oracle in `[900 000, 1 100 000]`): as `kani79_ok_at_oracles`,
    at every oracle price `900 000 + 12 500·k`, `k ≤ 16`. Evaluated by the kernel; prices between
    grid points are not covered. Hypotheses: `ho` the oracle is on the grid; `h1`, `h2`, `h0` the
    harness's own bounds on the size. -/
theorem kani79_ok_grid {o : Nat} {size : Int} (ho : o ∈ h79Grid) (h1 : -100 ≤ size)
    (h2 : size ≤ 100) (h0 : size ≠ 0) :
    ∃ e user lp e', h79Setup = some (e, user, lp) ∧
      execute_trade 4 NoOpMatcher e lp user 100 o size = .ok e' := by
  apply h79Ok_sound h0
  have hr : (-100 : Int) ≤ size ∧ size < -100 + (201 : Nat) := by omega
  simp only [h79Grid, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact allFrom_sound h79_o0 size hr.1 hr.2
  · exact allFrom_sound h79_p0 size hr.1 hr.2
  · exact allFrom_sound h79_p1 size hr.1 hr.2
  · exact allFrom_sound h79_p2 size hr.1 hr.2
  · exact allFrom_sound h79_o1 size hr.1 hr.2
  · exact allFrom_sound h79_p3 size hr.1 hr.2
  · exact allFrom_sound h79_p4 size hr.1 hr.2
  · exact allFrom_sound h79_p5 size hr.1 hr.2
  · exact allFrom_sound h79_o2 size hr.1 hr.2
  · exact allFrom_sound h79_p6 size hr.1 hr.2
  · exact allFrom_sound h79_p7 size hr.1 hr.2
  · exact allFrom_sound h79_p8 size hr.1 hr.2
  · exact allFrom_sound h79_o3 size hr.1 hr.2
  · exact allFrom_sound h79_p9 size hr.1 hr.2
  · exact allFrom_sound h79_p10 size hr.1 hr.2
  · exact allFrom_sound h79_p11 size hr.1 hr.2
  · exact allFrom_sound h79_o4 size hr.1 hr.2

end ColadaEngine.Percolator.Kani.FN
