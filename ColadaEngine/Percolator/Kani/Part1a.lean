/-
  Kani harnesses 1–49 of `percolator/tests/kani.rs` (part a): width lemmas and harness 12.
-/
import ColadaEngine.Percolator.Types

namespace ColadaEngine.Percolator.Kani.Part1
open ColadaEngine.Percolator
set_option autoImplicit false

/-! ## Width helpers -/

theorem satU128_of_le {x : Int} (h0 : 0 ≤ x) (h : x ≤ (U128_MAX : Int)) : satU 128 x = x.toNat := by
  unfold satU U128_MAX at *
  generalize (2 : Nat) ^ 128 = N at *
  split <;> (try split) <;> omega

theorem satU128_le_max (x : Int) : satU 128 x ≤ U128_MAX := by
  unfold satU U128_MAX
  generalize (2 : Nat) ^ 128 = N
  split <;> (try split) <;> omega

theorem satU128_mono {x y : Int} (h : x ≤ y) : satU 128 x ≤ satU 128 y := by
  unfold satU
  generalize (2 : Nat) ^ 128 = N
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem satU64_mono {x y : Int} (h : x ≤ y) : satU 64 x ≤ satU 64 y := by
  unfold satU
  generalize (2 : Nat) ^ 64 = N
  split <;> split <;> (try split) <;> (try split) <;> omega

/-! ## Harness 12 `saturating_arithmetic_prevents_overflow` (`kani.rs:979`) -/

/-- A saturating `u128` sum never comes out below either operand, and a saturating difference
    never comes out above the minuend: no balance can wrap around through these helpers.
    `ha`/`hb`: both operands are `u128` values (the Rust type). -/
theorem saturating_add_ge (a b : Nat) (ha : InU 128 a) (hb : InU 128 b) :
    a ≤ u128_sat_add a b ∧ b ≤ u128_sat_add a b := by
  unfold u128_sat_add satU InU at *
  generalize (2 : Nat) ^ 128 = N at *
  constructor <;> (split <;> (try split) <;> omega)

/-- See `saturating_add_ge`. -/
theorem saturating_sub_le (a b : Nat) (ha : InU 128 a) : u128_sat_sub a b ≤ a := by
  unfold u128_sat_sub satU InU at *
  generalize (2 : Nat) ^ 128 = N at *
  split <;> (try split) <;> omega

end ColadaEngine.Percolator.Kani.Part1
