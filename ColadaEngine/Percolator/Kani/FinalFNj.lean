/-
  `percolator/tests/kani.rs` harnesses 118 and 119: the kernel evaluation of `FinalFNf.lean` and
  `FinalFNg.lean` at twelve more oracle prices each (a grid of step 12 500, resp. 6 250).
-/
import ColadaEngine.Percolator.Kani.FinalFNi

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

theorem h118_p0 : allFrom (h118Check 912500) (-49) 99 = true := by decide +kernel
theorem h118_p1 : allFrom (h118Check 925000) (-49) 99 = true := by decide +kernel
theorem h118_p2 : allFrom (h118Check 937500) (-49) 99 = true := by decide +kernel
theorem h118_p3 : allFrom (h118Check 962500) (-49) 99 = true := by decide +kernel
theorem h118_p4 : allFrom (h118Check 975000) (-49) 99 = true := by decide +kernel
theorem h118_p5 : allFrom (h118Check 987500) (-49) 99 = true := by decide +kernel
theorem h118_p6 : allFrom (h118Check 1012500) (-49) 99 = true := by decide +kernel
theorem h118_p7 : allFrom (h118Check 1025000) (-49) 99 = true := by decide +kernel
theorem h118_p8 : allFrom (h118Check 1037500) (-49) 99 = true := by decide +kernel
theorem h118_p9 : allFrom (h118Check 1062500) (-49) 99 = true := by decide +kernel
theorem h118_p10 : allFrom (h118Check 1075000) (-49) 99 = true := by decide +kernel
theorem h118_p11 : allFrom (h118Check 1087500) (-49) 99 = true := by decide +kernel

theorem h119_p0 : allFrom (h119Check 956250) (-9) 19 = true := by decide +kernel
theorem h119_p1 : allFrom (h119Check 962500) (-9) 19 = true := by decide +kernel
theorem h119_p2 : allFrom (h119Check 968750) (-9) 19 = true := by decide +kernel
theorem h119_p3 : allFrom (h119Check 981250) (-9) 19 = true := by decide +kernel
theorem h119_p4 : allFrom (h119Check 987500) (-9) 19 = true := by decide +kernel
theorem h119_p5 : allFrom (h119Check 993750) (-9) 19 = true := by decide +kernel
theorem h119_p6 : allFrom (h119Check 1006250) (-9) 19 = true := by decide +kernel
theorem h119_p7 : allFrom (h119Check 1012500) (-9) 19 = true := by decide +kernel
theorem h119_p8 : allFrom (h119Check 1018750) (-9) 19 = true := by decide +kernel
theorem h119_p9 : allFrom (h119Check 1031250) (-9) 19 = true := by decide +kernel
theorem h119_p10 : allFrom (h119Check 1037500) (-9) 19 = true := by decide +kernel
theorem h119_p11 : allFrom (h119Check 1043750) (-9) 19 = true := by decide +kernel

/-- The seventeen oracle prices of harness 118's grid: `[900 000, 1 100 000]` in steps of 12 500. -/
def h118Grid : List Nat := [900000, 912500, 925000, 937500, 950000, 962500, 975000, 987500, 1000000, 1012500, 1025000, 1037500, 1050000, 1062500, 1075000, 1087500, 1100000]

/-- The seventeen oracle prices of harness 119's grid: `[950 000, 1 050 000]` in steps of 6 250. -/
def h119Grid : List Nat := [950000, 956250, 962500, 968750, 975000, 981250, 987500, 993750, 1000000, 1006250, 1012500, 1018750, 1025000, 1031250, 1037500, 1043750, 1050000]

/-- **Harness 118 on a grid of seventeen oracle prices, for every funding rate** (Kani: oracle in
    `[900 000, 1 100 000]`, rate in `(−50, 50)`): as `kani118_at_oracles`, at every oracle price
    `900 000 + 12 500·k`, `k ≤ 16`. Evaluated by the kernel; prices between grid points are not
    covered. Hypotheses: `ho` the oracle is on the grid; `h1`, `h2` the harness's bound on the
    rate. -/
theorem kani118_grid {o : Nat} {fr : Int} (ho : o ∈ h118Grid) (h1 : -50 < fr) (h2 : fr < 50) :
    ∃ e user lp, h118Pre = some (.ok (e, user, lp)) ∧
      ∃ out e', (keeper_crank 4 user 150 o fr false).exec e = (.ok out, e') ∧
        CanonInv 4 (touchKeep (touchKeep e' user) lp) ∧
        conservationFast (touchKeep (touchKeep e' user) lp) = true := by
  apply h118Check_sound
  have hr : (-49 : Int) ≤ fr ∧ fr < -49 + (99 : Nat) := by omega
  simp only [h118Grid, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact allFrom_sound h118_o0 fr hr.1 hr.2
  · exact allFrom_sound h118_p0 fr hr.1 hr.2
  · exact allFrom_sound h118_p1 fr hr.1 hr.2
  · exact allFrom_sound h118_p2 fr hr.1 hr.2
  · exact allFrom_sound h118_o1 fr hr.1 hr.2
  · exact allFrom_sound h118_p3 fr hr.1 hr.2
  · exact allFrom_sound h118_p4 fr hr.1 hr.2
  · exact allFrom_sound h118_p5 fr hr.1 hr.2
  · exact allFrom_sound h118_o2 fr hr.1 hr.2
  · exact allFrom_sound h118_p6 fr hr.1 hr.2
  · exact allFrom_sound h118_p7 fr hr.1 hr.2
  · exact allFrom_sound h118_p8 fr hr.1 hr.2
  · exact allFrom_sound h118_o3 fr hr.1 hr.2
  · exact allFrom_sound h118_p9 fr hr.1 hr.2
  · exact allFrom_sound h118_p10 fr hr.1 hr.2
  · exact allFrom_sound h118_p11 fr hr.1 hr.2
  · exact allFrom_sound h118_o4 fr hr.1 hr.2

/-- **Harness 119, steps 3–4, on a grid of seventeen oracle prices, for every funding rate**
    (Kani: oracle in `[950 000, 1 050 000]`, rate in `(−10, 10)`): as
    `kani119_steps34_at_oracles`, at every oracle price `950 000 + 6 250·k`, `k ≤ 16`. Evaluated by
    the kernel; prices between grid points are not covered. Hypotheses: `ho` the oracle is on the
    grid; `h1`, `h2` the harness's bound on the rate. -/
theorem kani119_steps34_grid {o : Nat} {fr : Int} (ho : o ∈ h119Grid) (h1 : -10 < fr)
    (h2 : fr < 10) :
    ∃ e user lp e1, h119Deposits = some (.ok (e, user, lp)) ∧
      execute_trade 4 NoOpMatcher e lp user 0 1000000 100 = .ok e1 ∧
      ∃ out e2, (keeper_crank 4 user 50 o fr false).exec e1 = (.ok out, e2) ∧ CanonInv 4 e2 ∧
        ∃ e3, execute_trade 4 NoOpMatcher e2 lp user 50 o (-100) = .ok e3 ∧ CanonInv 4 e3 ∧
          conservationFast (touchKeep (touchKeep e3 user) lp) = true := by
  apply h119Check_sound
  have hr : (-9 : Int) ≤ fr ∧ fr < -9 + (19 : Nat) := by omega
  simp only [h119Grid, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact allFrom_sound h119_o0 fr hr.1 hr.2
  · exact allFrom_sound h119_p0 fr hr.1 hr.2
  · exact allFrom_sound h119_p1 fr hr.1 hr.2
  · exact allFrom_sound h119_p2 fr hr.1 hr.2
  · exact allFrom_sound h119_o1 fr hr.1 hr.2
  · exact allFrom_sound h119_p3 fr hr.1 hr.2
  · exact allFrom_sound h119_p4 fr hr.1 hr.2
  · exact allFrom_sound h119_p5 fr hr.1 hr.2
  · exact allFrom_sound h119_o2 fr hr.1 hr.2
  · exact allFrom_sound h119_p6 fr hr.1 hr.2
  · exact allFrom_sound h119_p7 fr hr.1 hr.2
  · exact allFrom_sound h119_p8 fr hr.1 hr.2
  · exact allFrom_sound h119_o3 fr hr.1 hr.2
  · exact allFrom_sound h119_p9 fr hr.1 hr.2
  · exact allFrom_sound h119_p10 fr hr.1 hr.2
  · exact allFrom_sound h119_p11 fr hr.1 hr.2
  · exact allFrom_sound h119_o4 fr hr.1 hr.2

end ColadaEngine.Percolator.Kani.FN
