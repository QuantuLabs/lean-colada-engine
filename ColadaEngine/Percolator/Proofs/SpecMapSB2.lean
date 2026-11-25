/-
  §6.3 of `percolator/spec.md` (fee-debt sweep) on the executable model's
  `pay_fee_debt_from_capital` (`Percolator/Utilities.lean`, `colada.rs:1319`), the copy that
  `touch_account_full`, `deposit` and the warmup conversion call. The clause map is
  `docs/SPEC_MAP_SB.md`.
-/
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.SpecMapSB
open ColadaEngine.Percolator ColadaEngine.Percolator.Local
set_option autoImplicit false

theorem neg_i128_to_u128_eq (v : Int) (hmin : I128_MIN < v) (hneg : v < 0) :
    neg_i128_to_u128 v = (-v).toNat := by
  unfold neg_i128_to_u128 i128_as_u128 wrapU
  rw [if_neg (by omega)]
  unfold I128_MIN at hmin
  rw [Int.emod_eq_of_lt (by omega) (by omega)]

theorem u128_as_i128_small (p : Nat) (h : p < 2 ^ 127) : u128_as_i128 p = p := by
  unfold u128_as_i128 wrapI wrapU
  have h2 : ((p : Int) % ((2 ^ 128 : Nat) : Int)) = p := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [h2, Int.toNat_natCast]
  rw [if_pos (by simpa using h)]

/-- §6.3 "After any operation that increases `C_i` ... `pay = min(debt, C_i)`; `C_i -= pay`;
    `fee_credits_i += pay`; `I += pay`": the sweep moves exactly `min(debt, capital)` from the
    account's principal to the insurance fund and reduces its fee debt by the same amount — the
    account is never charged more than it owes or holds, and every unit taken pays debt down.
    Hypotheses: the slot is inside the slab (`accounts.size = MAX_ACCOUNTS`, and every caller
    checks `is_used`); `fee_credits` is above `i128::MIN`, so the payment is below `2^127` and the
    `pay as i128` cast (`colada.rs:1333`) is exact; the insurance balance does not saturate (it is
    bounded by the vault, a `u128` of token amounts); the capital is a `u128`. -/
theorem pay_fee_debt_exact (e : RiskEngine) (i : Nat) (hi : i < e.accounts.size)
    (hneg : (acc e i).fee_credits < 0) (hmin : I128_MIN < (acc e i).fee_credits)
    (hins : e.insurance_fund.balance + (-(acc e i).fee_credits).toNat < 2 ^ 128)
    (hcap : (acc e i).capital < 2 ^ 128) :
    let p := min (-(acc e i).fee_credits).toNat (acc e i).capital
    let e' := pay_fee_debt_from_capital e i
    (acc e' i).capital = (acc e i).capital - p ∧
      (acc e' i).fee_credits = (acc e i).fee_credits + p ∧
      e'.insurance_fund.balance = e.insurance_fund.balance + p := by
  intro p e'
  have hd := neg_i128_to_u128_eq _ hmin hneg
  unfold I128_MIN at hmin
  have hp127 : p < 2 ^ 127 := by omega
  by_cases hc : (acc e i).capital = 0
  · have hp0 : p = 0 := by omega
    have : e' = e := by
      simp only [e', pay_fee_debt_from_capital, hc, ne_eq, not_true_eq_false, and_false, ite_false]
    rw [this, hp0]; simp
  · have hpos : 0 < p := by omega
    have hpdef : min (neg_i128_to_u128 (acc e i).fee_credits) (acc e i).capital = p := by
      rw [hd]
    simp only [e', pay_fee_debt_from_capital, hneg, ne_eq, hc, not_false_eq_true, and_self,
      ite_true, hpdef, hpos]
    rw [acc_modAcc, if_pos ⟨rfl, by simpa [creditInsurance, set_capital, modAcc, setAcc] using hi⟩]
    have hcap' : acc (creditInsurance (set_capital e i (u128_sat_sub (acc e i).capital p)) p) i =
        { acc e i with capital := u128_sat_sub (acc e i).capital p } := by
      show acc (set_capital e i (u128_sat_sub (acc e i).capital p)) i = _
      exact acc_set_capital_self hi
    rw [hcap']
    have hsub : u128_sat_sub (acc e i).capital p = (acc e i).capital - p := by
      unfold u128_sat_sub satU; split <;> (try split) <;> omega
    refine ⟨?_, ?_, ?_⟩
    · exact hsub
    · show i128_sat_add (acc e i).fee_credits (u128_as_i128 p) = _
      rw [u128_as_i128_small p hp127]
      unfold i128_sat_add satI; split <;> (try split) <;> omega
    · show u128_sat_add (set_capital e i (u128_sat_sub (acc e i).capital p)).insurance_fund.balance p = _
      show u128_sat_add e.insurance_fund.balance p = _
      unfold u128_sat_add satU; split <;> (try split) <;> omega

end ColadaEngine.Percolator.SpecMapSB
