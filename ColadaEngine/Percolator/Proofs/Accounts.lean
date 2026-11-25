/-
  Proofs about the account slab, the haircut and the fee operations
  (`Percolator/Aggregates.lean`, `Accounts.lean`, `Fees.lean`).
-/
import ColadaEngine.Percolator.Fees

namespace ColadaEngine.Percolator

/-! ## Saturating arithmetic below the bound is exact -/

theorem u128_sat_add_eq {a b : Nat} (h : a + b ≤ U128_MAX) : u128_sat_add a b = a + b := by
  unfold u128_sat_add satU U128_MAX at *
  split <;> (try split) <;> omega

theorem u128_sat_add_le (a b : Nat) : u128_sat_add a b ≤ a + b := by
  unfold u128_sat_add satU
  split <;> (try split) <;> omega

theorem u128_sat_sub_eq {a b : Nat} (h : a ≤ U128_MAX) : u128_sat_sub a b = a - b := by
  unfold u128_sat_sub satU U128_MAX at *
  split <;> (try split) <;> omega

theorem u128_checked_add_isSome {a b : Nat} (h : (u128_checked_add a b).isSome = true) :
    a + b ≤ U128_MAX := by
  unfold u128_checked_add chkU at h
  unfold U128_MAX
  split at h <;> simp_all <;> omega

theorem mul_u128_le (a b : Nat) : mul_u128 a b ≤ a * b := by
  unfold mul_u128 u128_sat_mul satU
  split <;> (try split) <;> omega

/-! ## Haircut -/

/-- The haircut is a fraction in `[0, 1]` with a non-zero denominator: no account is ever
    credited more than its full positive PnL, and the division never fails. -/
theorem haircut_ratio_le_one (e : RiskEngine) :
    (haircut_ratio e).1 ≤ (haircut_ratio e).2 ∧ 0 < (haircut_ratio e).2 := by
  by_cases h : e.pnl_pos_tot = 0
  · simp [haircut_ratio, h]
  · simp only [haircut_ratio, h, ite_false]
    exact ⟨Nat.min_le_right _ _, Nat.pos_of_ne_zero h⟩

/-- When some account has profit, the haircut numerator never exceeds the vault surplus
    `V − (C_tot + I)` (zero when there is none): positive PnL is only paid out of tokens that are
    neither capital nor insurance. Hypotheses: the vault is a `u128` (`RiskEngine.WF`);
    `pnl_pos_tot ≠ 0` selects the branch where the ratio is computed (else it is `(1, 1)`). -/
theorem haircut_num_le_residual (e : RiskEngine) (hv : e.vault ≤ U128_MAX)
    (hp : e.pnl_pos_tot ≠ 0) :
    (haircut_ratio e).1 ≤ e.vault - (e.c_tot + e.insurance_fund.balance) := by
  have hs2 : u128_sat_add e.c_tot e.insurance_fund.balance = e.c_tot + e.insurance_fund.balance ∨
      u128_sat_add e.c_tot e.insurance_fund.balance = U128_MAX := by
    unfold u128_sat_add satU U128_MAX; split <;> (try split) <;> omega
  simp only [haircut_ratio, hp, ite_false, signed_residual]
  unfold U128_MAX at *
  by_cases hge : e.vault ≥ u128_sat_add e.c_tot e.insurance_fund.balance
  · simp only [hge, ite_true]
    omega
  · simp only [hge, ite_false, Bool.false_eq_true]
    omega

/-- An account's haircut profit never exceeds its actual positive PnL. -/
theorem effective_pos_pnl_le (e : RiskEngine) (pnl : Int) :
    effective_pos_pnl e pnl ≤ clamp_pos_i128 pnl := by
  unfold effective_pos_pnl clamp_pos_i128
  have ⟨h1, h2⟩ := haircut_ratio_le_one e
  split
  · simp
  · rename_i hpnl
    simp only [show pnl > 0 from by omega, ite_true]
    split
    · simp
    · have hm := mul_u128_le pnl.toNat (haircut_ratio e).1
      calc mul_u128 pnl.toNat (haircut_ratio e).1 / (haircut_ratio e).2
          ≤ pnl.toNat * (haircut_ratio e).1 / (haircut_ratio e).2 := Nat.div_le_div_right hm
        _ ≤ pnl.toNat * (haircut_ratio e).2 / (haircut_ratio e).2 :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ h1)
        _ = pnl.toNat := Nat.mul_div_cancel _ h2
theorem satI_ge (x : Int) : I128_MIN ≤ satI 128 x := by
  unfold satI I128_MIN; split <;> (try split) <;> omega
theorem satI_le (x : Int) : satI 128 x ≤ I128_MAX := by
  unfold satI I128_MAX; split <;> (try split) <;> omega
/-- A saturating `i128` result is either below the exact value (and in range) or the minimum. -/
theorem satI_cases (x : Int) : (satI 128 x ≤ x ∧ I128_MIN ≤ satI 128 x) ∨ satI 128 x = I128_MIN := by
  unfold satI I128_MIN; split <;> (try split) <;> omega

/-- An account's effective equity (capital, minus losses, plus haircut profit) never exceeds
    its un-haircut equity `max(0, capital + pnl)`, for every input, saturation included: the
    haircut and the clamps only ever take value away. -/
theorem effective_equity_le (e : RiskEngine) (a : Account) :
    effective_equity e a ≤ ((a.capital : Int) + a.pnl).toNat := by
  have hf := effective_pos_pnl_le e a.pnl
  have hb : (0 < a.pnl ∧ (clamp_pos_i128 a.pnl : Int) = a.pnl) ∨
      (a.pnl ≤ 0 ∧ clamp_pos_i128 a.pnl = 0) := by
    unfold clamp_pos_i128; split <;> omega
  have hm : (a.pnl ≤ 0 ∧ min a.pnl 0 = a.pnl) ∨ (0 < a.pnl ∧ min a.pnl 0 = 0) := by
    by_cases h : a.pnl ≤ 0
    · exact Or.inl ⟨h, Int.min_eq_left h⟩
    · exact Or.inr ⟨by omega, Int.min_eq_right (by omega)⟩
  have hc1 : u128_to_i128_clamped a.capital ≤ a.capital := by
    unfold u128_to_i128_clamped; split <;> omega
  have hc2 : u128_to_i128_clamped (effective_pos_pnl e a.pnl) ≤ effective_pos_pnl e a.pnl := by
    unfold u128_to_i128_clamped; split <;> omega
  have hc3 : 0 ≤ u128_to_i128_clamped (effective_pos_pnl e a.pnl) := by
    unfold u128_to_i128_clamped I128_MAX; split <;> omega
  have hc4 : u128_to_i128_clamped (effective_pos_pnl e a.pnl) ≤ I128_MAX := by
    unfold u128_to_i128_clamped; split <;> omega
  unfold effective_equity i128_sat_add
  dsimp only
  generalize u128_to_i128_clamped a.capital = c at *
  generalize u128_to_i128_clamped (effective_pos_pnl e a.pnl) = f at *
  generalize min a.pnl 0 = n at *
  have hs1 := satI_cases (c + n)
  generalize satI 128 (c + n) = s1 at *
  have hs2 := satI_cases (s1 + f)
  generalize satI 128 (s1 + f) = s2 at *
  unfold I128_MIN I128_MAX at *
  split <;> omega
end ColadaEngine.Percolator
