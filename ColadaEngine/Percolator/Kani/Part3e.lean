/-
  Kani harnesses 99–147 (continued): the settled account after `settle_warmup_to_capital`
  (harness 105, the clause about account A), on the trading model with its own proofs.
-/
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator ColadaEngine.Percolator.Local

theorem u128_as_i128_le_self (x : Nat) : u128_as_i128 x ≤ x := by
  unfold u128_as_i128 wrapI wrapU
  have hr : ((x : Int) % ((2 ^ 128 : Nat) : Int)).toNat ≤ x := by omega
  generalize ((x : Int) % ((2 ^ 128 : Nat) : Int)).toNat = r at *
  dsimp only
  split <;> omega

/-- A write through `modAcc` that keeps the PnL field keeps every account's PnL. -/
theorem pnl_modAcc {e : RiskEngine} {i j : Nat} {f : Account → Account}
    (hf : ∀ a, (f a).pnl = a.pnl) : (acc (modAcc e i f) j).pnl = (acc e j).pnl := by
  rw [acc_modAcc]
  split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf _
  · rfl

theorem pnl_set_pnl_self {e : RiskEngine} {i : Nat} {p : Int} :
    (acc (set_pnl e i p) i).pnl = if i < e.accounts.size then p else 0 := by
  unfold set_pnl; dsimp only; rw [acc_modAcc]
  by_cases hb : i < e.accounts.size
  · simp [hb]
  · simp only [hb, and_false, ite_false]
    show (acc e i).pnl = 0
    rw [acc_oob hb]; rfl

theorem pnl_pay_fee_debt {e : RiskEngine} {i : Nat} :
    (acc (pay_fee_debt_from_capital e i) i).pnl = (acc e i).pnl := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · rw [pnl_modAcc, creditInsurance_acc, set_capital_pnl]
      intro _; rfl
    · rfl
  · rfl

/-- After loss settlement the account's PnL is never negative: what capital cannot pay is
    written off. -/
theorem settleLossCore_pnl_nonneg (e : RiskEngine) (i : Nat) :
    0 ≤ (acc (settleLossCore e i) i).pnl := by
  unfold settleLossCore
  split
  · dsimp only
    split
    · rw [pnl_set_pnl_self]; split <;> exact Int.le_refl 0
    · omega
  · omega

/-- Profit conversion never drives a non-negative PnL below zero: it removes at most the
    vested, unreserved profit. -/
theorem warmupConvertCore_pnl_nonneg (e : RiskEngine) (i : Nat) (h0 : 0 ≤ (acc e i).pnl) :
    0 ≤ (acc (warmupConvertCore e i) i).pnl := by
  unfold warmupConvertCore
  dsimp only
  split
  · rename_i hp
    rw [pnl_modAcc, pnl_modAcc]
    rotate_left
    · intro _; rfl
    · intro _; rfl
    split
    · rw [pnl_pay_fee_debt, set_capital_pnl, pnl_set_pnl_self]
      split
      · have hx : min (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
            (warmup_cap_for e (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
              (acc e i).warmup_slope_per_step
              (u64_sat_sub e.current_slot (acc e i).warmup_started_at_slot)) ≤ (acc e i).pnl.toNat :=
          Nat.le_trans (Nat.min_le_left _ _) u128_sat_sub_le
        have := u128_as_i128_le_self (min (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
            (warmup_cap_for e (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
              (acc e i).warmup_slope_per_step
              (u64_sat_sub e.current_slot (acc e i).warmup_started_at_slot)))
        omega
      · exact Int.le_refl 0
    · exact h0
  · exact h0

/-- Harness 105 (`kani.rs:5475`), clause on the settled account: after `settle_warmup_to_capital`
    the account never keeps a negative PnL — its loss is paid from its own capital and the rest
    written off, and profit conversion never overdraws. (Kani asserted the weaker
    `pnl ≥ 0 ∨ capital = 0`.) No hypothesis: every engine, every slot, every value. -/
theorem settle_warmup_pnl_nonneg {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : settle_warmup_to_capital M e i = .ok e') : 0 ≤ (acc e' i).pnl := by
  rw [settle_warmup_to_capital_eq h]
  exact warmupConvertCore_pnl_nonneg _ i (settleLossCore_pnl_nonneg e i)

/-! ## Profit conversion payout (harness 106) -/

/-- The vested, unreserved profit that `warmupConvertCore` converts (`colada.rs:3518–3528`). -/
def vested (e : RiskEngine) (i : Nat) : Nat :=
  min (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
    (warmup_cap_for e (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
      (acc e i).warmup_slope_per_step (u64_sat_sub e.current_slot (acc e i).warmup_started_at_slot))

/-- The capital paid for converting `x` of profit (`colada.rs:3530–3535`). -/
def payout (e : RiskEngine) (x : Nat) : Nat :=
  if (haircut_ratio e).2 = 0 then x else mul_u128 x (haircut_ratio e).1 / (haircut_ratio e).2

theorem capital_set_capital_self {e : RiskEngine} {i c : Nat} (hi : i < e.accounts.size) :
    (acc (set_capital e i c) i).capital = c := by
  unfold set_capital; dsimp only; rw [acc_modAcc]; simp [hi]

theorem fee_credits_set_pnl {e : RiskEngine} {i j : Nat} {p : Int} :
    (acc (set_pnl e i p) j).fee_credits = (acc e j).fee_credits := by
  unfold set_pnl; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl

theorem fee_credits_set_capital {e : RiskEngine} {i j c : Nat} :
    (acc (set_capital e i c) j).fee_credits = (acc e j).fee_credits := by
  unfold set_capital; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl

theorem pay_fee_debt_noop {e : RiskEngine} {i : Nat} (h : 0 ≤ (acc e i).fee_credits) :
    pay_fee_debt_from_capital e i = e := by
  unfold pay_fee_debt_from_capital; dsimp only
  rw [if_neg (by omega)]

theorem capital_modAcc {e : RiskEngine} {i j : Nat} {f : Account → Account}
    (hf : ∀ a, (f a).capital = a.capital) : (acc (modAcc e i f) j).capital = (acc e j).capital := by
  rw [acc_modAcc]
  split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf _
  · rfl

theorem size_set_pnl' {e : RiskEngine} {i : Nat} {p : Int} :
    (set_pnl e i p).accounts.size = e.accounts.size := by
  unfold set_pnl modAcc setAcc; simp

/-- Harness 106 (`kani.rs:5548`), the effect on the account. When an account in profit, with no
    fee debt, settles its warmup and `x = vested` profit is due, its PnL falls by exactly `x` and
    its capital rises by exactly `payout x` (the haircut share) — for every value. Kani fixed
    `x = pnl ≤ 250`, capital ≤ 500, vault ≤ 2000. Hypotheses: slot in the slab; the account is in
    profit (`0 < pnl`, the branch the harness takes); `0 ≤ fee_credits` (no debt to sweep, as in the
    harness); `0 < x`. -/
theorem settle_warmup_payout {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : settle_warmup_to_capital M e i = .ok e') (hi : i < e.accounts.size)
    (hp : 0 < (acc e i).pnl) (hf : 0 ≤ (acc e i).fee_credits) (hx : 0 < vested e i) :
    (acc e' i).capital = add_u128 (acc e i).capital (payout e (vested e i)) ∧
      (acc e' i).pnl = (acc e i).pnl - u128_as_i128 (vested e i) := by
  rw [settle_warmup_to_capital_eq h]
  have hl : settleLossCore e i = e := by unfold settleLossCore; rw [if_neg (by omega)]
  rw [hl]
  unfold warmupConvertCore
  simp only [show (acc e i).pnl > 0 from hp, ite_true]
  unfold vested at hx
  simp only [hx, ite_true]
  unfold payout vested
  generalize hX : min (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
    (warmup_cap_for e (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
      (acc e i).warmup_slope_per_step (u64_sat_sub e.current_slot (acc e i).warmup_started_at_slot)) = x
  generalize hY : (if (haircut_ratio e).2 = 0 then x
    else mul_u128 x (haircut_ratio e).1 / (haircut_ratio e).2) = y
  have hfc : 0 ≤ (acc (set_capital (set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i
      (add_u128 (acc (set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i).capital y)) i).fee_credits := by
    rw [fee_credits_set_capital, fee_credits_set_pnl]; exact hf
  rw [pay_fee_debt_noop hfc]
  constructor
  · rw [capital_modAcc, capital_modAcc,
      capital_set_capital_self (by rw [size_set_pnl']; exact hi), set_pnl_capital]
    · intro _; rfl
    · intro _; rfl
  · rw [pnl_modAcc, pnl_modAcc, set_capital_pnl, pnl_set_pnl_self, if_pos hi]
    · intro _; rfl
    · intro _; rfl

theorem mul_u128_le_self (a b : Nat) : mul_u128 a b ≤ a * b := by
  unfold mul_u128 u128_sat_mul satU
  rw [← Int.natCast_mul]
  generalize a * b = m
  split <;> (try split) <;> omega

/-- Harness 106, "payout must not exceed claim": converting `x` of profit never credits more
    than `x` of capital, for every value. No hypothesis. -/
theorem payout_le (e : RiskEngine) (x : Nat) : payout e x ≤ x := by
  unfold payout
  split
  · exact Nat.le_refl _
  · rename_i hd
    have h12 : (haircut_ratio e).1 ≤ (haircut_ratio e).2 := by
      unfold haircut_ratio; split
      · exact Nat.le_refl _
      · exact Nat.min_le_right _ _
    calc mul_u128 x (haircut_ratio e).1 / (haircut_ratio e).2
        ≤ x * (haircut_ratio e).1 / (haircut_ratio e).2 := Nat.div_le_div_right (mul_u128_le_self _ _)
      _ ≤ x * (haircut_ratio e).2 / (haircut_ratio e).2 := Nat.div_le_div_right (Nat.mul_le_mul_left _ h12)
      _ = x := Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd)

/-- Harness 106, non-vacuity clause: when the vault surplus `vault ∸ c_tot ∸ insurance` is below
    the total profit, every conversion of `x > 0` loses part of it to the haircut
    (`payout x < x`) — for every value. Hypothesis: the vault is a `u128` (`RiskEngine.WF`). -/
theorem payout_lt_when_underbacked (e : RiskEngine) (x : Nat) (hx : 0 < x)
    (hv : e.vault ≤ 2 ^ 128 - 1)
    (hres : e.vault - e.c_tot - e.insurance_fund.balance < e.pnl_pos_tot) :
    payout e x < x := by
  have hp : e.pnl_pos_tot ≠ 0 := by omega
  have h2 : (haircut_ratio e).2 = e.pnl_pos_tot := by simp [haircut_ratio, hp]
  have h1 : (haircut_ratio e).1 < e.pnl_pos_tot := by
    have hs2 : u128_sat_add e.c_tot e.insurance_fund.balance = e.c_tot + e.insurance_fund.balance ∨
        (u128_sat_add e.c_tot e.insurance_fund.balance = 2 ^ 128 - 1 ∧
          e.c_tot + e.insurance_fund.balance > 2 ^ 128 - 1) := by
      unfold u128_sat_add satU; split <;> (try split) <;> omega
    simp only [haircut_ratio, hp, ite_false, signed_residual]
    by_cases hge : e.vault ≥ u128_sat_add e.c_tot e.insurance_fund.balance
    · simp only [hge, ite_true]
      have : e.vault - u128_sat_add e.c_tot e.insurance_fund.balance ≤
          e.vault - e.c_tot - e.insurance_fund.balance := by
        rcases hs2 with h | ⟨h, h'⟩ <;> omega
      exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
    · simp only [hge, ite_false, Bool.false_eq_true]
      exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega)
  unfold payout
  rw [if_neg (by omega), h2]
  have hlt : x * (haircut_ratio e).1 < x * e.pnl_pos_tot := Nat.mul_lt_mul_of_pos_left h1 hx
  exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hp)).2
    (Nat.lt_of_le_of_lt (mul_u128_le_self _ _) hlt)

end ColadaEngine.Percolator.Kani
