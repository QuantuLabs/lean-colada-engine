/-
  `percolator/tests/kani.rs` harness 117: the kernel evaluation of `FinalFNi.lean` extended to the
  25 pairs of oracle prices from a grid of step 100 000.
-/
import ColadaEngine.Percolator.Kani.FinalFNk

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

theorem h117_q0 : allFrom (h117Ok 800000 900000) 50 151 = true := by decide +kernel
theorem h117_q1 : allFrom (h117Ok 800000 1100000) 50 151 = true := by decide +kernel
theorem h117_q2 : allFrom (h117Ok 900000 800000) 50 151 = true := by decide +kernel
theorem h117_q3 : allFrom (h117Ok 900000 900000) 50 151 = true := by decide +kernel
theorem h117_q4 : allFrom (h117Ok 900000 1000000) 50 151 = true := by decide +kernel
theorem h117_q5 : allFrom (h117Ok 900000 1100000) 50 151 = true := by decide +kernel
theorem h117_q6 : allFrom (h117Ok 900000 1200000) 50 151 = true := by decide +kernel
theorem h117_q7 : allFrom (h117Ok 1000000 900000) 50 151 = true := by decide +kernel
theorem h117_q8 : allFrom (h117Ok 1000000 1100000) 50 151 = true := by decide +kernel
theorem h117_q9 : allFrom (h117Ok 1100000 800000) 50 151 = true := by decide +kernel
theorem h117_q10 : allFrom (h117Ok 1100000 900000) 50 151 = true := by decide +kernel
theorem h117_q11 : allFrom (h117Ok 1100000 1000000) 50 151 = true := by decide +kernel
theorem h117_q12 : allFrom (h117Ok 1100000 1100000) 50 151 = true := by decide +kernel
theorem h117_q13 : allFrom (h117Ok 1100000 1200000) 50 151 = true := by decide +kernel
theorem h117_q14 : allFrom (h117Ok 1200000 900000) 50 151 = true := by decide +kernel
theorem h117_q15 : allFrom (h117Ok 1200000 1100000) 50 151 = true := by decide +kernel

/-- The five oracle prices of each trade in harness 117's grid: `[800 000, 1 200 000]` in steps of
    100 000. -/
def h117Grid : List Nat := [800000, 900000, 1000000, 1100000, 1200000]

/-- **Harness 117's two trades succeed on a grid of 25 oracle pairs, for every size** (Kani: both
    oracles in `[800 000, 1 200 000]`, size in `[50, 200]`): as `kani117_ok_at_oracles`, with each
    oracle in `800 000 + 100 000·k`, `k ≤ 4`. Evaluated by the kernel; other pairs are not covered.
    Hypotheses: `h1`, `h2` the oracles are on the grid; `hs1`, `hs2` the harness's bounds on the
    size. -/
theorem kani117_ok_grid {o1 o2 : Nat} {size : Int} (h1 : o1 ∈ h117Grid) (h2 : o2 ∈ h117Grid)
    (hs1 : 50 ≤ size) (hs2 : size ≤ 200) :
    ∃ e user lp e1 e2, h117Setup = some (e, user, lp) ∧
      execute_trade 4 NoOpMatcher e lp user 100 o1 size = .ok e1 ∧
      execute_trade 4 NoOpMatcher e1 lp user 100 o2 (-size) = .ok e2 := by
  apply h117Ok_sound
  have hr : (50 : Int) ≤ size ∧ size < 50 + (151 : Nat) := by omega
  simp only [h117Grid, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl | rfl
  · exact allFrom_sound h117_00 size hr.1 hr.2
  · exact allFrom_sound h117_q0 size hr.1 hr.2
  · exact allFrom_sound h117_01 size hr.1 hr.2
  · exact allFrom_sound h117_q1 size hr.1 hr.2
  · exact allFrom_sound h117_02 size hr.1 hr.2
  · exact allFrom_sound h117_q2 size hr.1 hr.2
  · exact allFrom_sound h117_q3 size hr.1 hr.2
  · exact allFrom_sound h117_q4 size hr.1 hr.2
  · exact allFrom_sound h117_q5 size hr.1 hr.2
  · exact allFrom_sound h117_q6 size hr.1 hr.2
  · exact allFrom_sound h117_10 size hr.1 hr.2
  · exact allFrom_sound h117_q7 size hr.1 hr.2
  · exact allFrom_sound h117_11 size hr.1 hr.2
  · exact allFrom_sound h117_q8 size hr.1 hr.2
  · exact allFrom_sound h117_12 size hr.1 hr.2
  · exact allFrom_sound h117_q9 size hr.1 hr.2
  · exact allFrom_sound h117_q10 size hr.1 hr.2
  · exact allFrom_sound h117_q11 size hr.1 hr.2
  · exact allFrom_sound h117_q12 size hr.1 hr.2
  · exact allFrom_sound h117_q13 size hr.1 hr.2
  · exact allFrom_sound h117_20 size hr.1 hr.2
  · exact allFrom_sound h117_q14 size hr.1 hr.2
  · exact allFrom_sound h117_21 size hr.1 hr.2
  · exact allFrom_sound h117_q15 size hr.1 hr.2
  · exact allFrom_sound h117_22 size hr.1 hr.2

end ColadaEngine.Percolator.Kani.FN
