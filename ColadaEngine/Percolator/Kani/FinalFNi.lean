/-
  `percolator/tests/kani.rs` harness 117: both trades succeed (the harness's non-vacuity
  `assert!(res.is_ok())`), evaluated by the kernel on the executable model at `MAX_ACCOUNTS = 4`
  for every admitted size at nine pairs of oracle prices.
-/
import ColadaEngine.Percolator.Kani.FinalFNh

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- `true` when, on the harness's state, the opening trade of `size` at `o1` and the closing
    trade of `−size` at `o2` both succeed. -/
def h117Ok (o1 o2 : Nat) (size : Int) : Bool :=
  match h117Setup with
  | some (e, user, lp) =>
    match execute_trade 4 NoOpMatcher e lp user 100 o1 size with
    | .ok e1 =>
      match execute_trade 4 NoOpMatcher e1 lp user 100 o2 (-size) with
      | .ok _ => true
      | .error _ => false
    | .error _ => false
  | none => false

theorem h117Ok_sound {o1 o2 : Nat} {size : Int} (h : h117Ok o1 o2 size = true) :
    ∃ e user lp e1 e2, h117Setup = some (e, user, lp) ∧
      execute_trade 4 NoOpMatcher e lp user 100 o1 size = .ok e1 ∧
      execute_trade 4 NoOpMatcher e1 lp user 100 o2 (-size) = .ok e2 := by
  unfold h117Ok at h
  split at h
  · next e user lp hp =>
    split at h
    · next e1 h1 =>
      split at h
      · next e2 h2 => exact ⟨e, user, lp, e1, e2, hp, h1, h2⟩
      · cases h
    · cases h
  · cases h

/-- The oracle prices of each trade: both ends of the harness's range and its centre. -/
def h117Oracles : List Nat := [800000, 1000000, 1200000]

theorem h117_00 : allFrom (h117Ok 800000 800000) 50 151 = true := by decide +kernel
theorem h117_01 : allFrom (h117Ok 800000 1000000) 50 151 = true := by decide +kernel
theorem h117_02 : allFrom (h117Ok 800000 1200000) 50 151 = true := by decide +kernel
theorem h117_10 : allFrom (h117Ok 1000000 800000) 50 151 = true := by decide +kernel
theorem h117_11 : allFrom (h117Ok 1000000 1000000) 50 151 = true := by decide +kernel
theorem h117_12 : allFrom (h117Ok 1000000 1200000) 50 151 = true := by decide +kernel
theorem h117_20 : allFrom (h117Ok 1200000 800000) 50 151 = true := by decide +kernel
theorem h117_21 : allFrom (h117Ok 1200000 1000000) 50 151 = true := by decide +kernel
theorem h117_22 : allFrom (h117Ok 1200000 1200000) 50 151 = true := by decide +kernel

/-- **Harness 117's two trades succeed at nine pairs of oracle prices, for every size** (Kani: both
    oracles in `[800 000, 1 200 000]`, size in `[50, 200]`): on the harness's state, opening `size`
    at `oracle_1` and closing it at `oracle_2` both succeed when each oracle is 800 000, 10^6 or
    1 200 000, so `kani117` applies to actual post-states there. Evaluated by the kernel; the other
    oracle prices are not covered. Hypotheses: `h1`, `h2` the oracles are among the three; `hs1`,
    `hs2` the harness's own bounds on the size. -/
theorem kani117_ok_at_oracles {o1 o2 : Nat} {size : Int} (h1 : o1 ∈ h117Oracles)
    (h2 : o2 ∈ h117Oracles) (hs1 : 50 ≤ size) (hs2 : size ≤ 200) :
    ∃ e user lp e1 e2, h117Setup = some (e, user, lp) ∧
      execute_trade 4 NoOpMatcher e lp user 100 o1 size = .ok e1 ∧
      execute_trade 4 NoOpMatcher e1 lp user 100 o2 (-size) = .ok e2 := by
  apply h117Ok_sound
  have hr : (50 : Int) ≤ size ∧ size < 50 + (151 : Nat) := by omega
  simp only [h117Oracles, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
  · exact allFrom_sound h117_00 size hr.1 hr.2
  · exact allFrom_sound h117_01 size hr.1 hr.2
  · exact allFrom_sound h117_02 size hr.1 hr.2
  · exact allFrom_sound h117_10 size hr.1 hr.2
  · exact allFrom_sound h117_11 size hr.1 hr.2
  · exact allFrom_sound h117_12 size hr.1 hr.2
  · exact allFrom_sound h117_20 size hr.1 hr.2
  · exact allFrom_sound h117_21 size hr.1 hr.2
  · exact allFrom_sound h117_22 size hr.1 hr.2

end ColadaEngine.Percolator.Kani.FN
