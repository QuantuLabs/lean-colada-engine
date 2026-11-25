/-
  §6.2 of `percolator/spec.md` (profit conversion) on the executable model's
  `warmupConvertCore` (`Percolator/Trading.lean`, `colada.rs:3515–3562`). The clause map is
  `docs/SPEC_MAP_SB.md`.
-/
import ColadaEngine.Percolator.Proofs.SpecMapSB2

namespace ColadaEngine.Percolator.SpecMapSB
open ColadaEngine.Percolator ColadaEngine.Percolator.Local
set_option autoImplicit false

theorem acc_set_pnl_self' {e : RiskEngine} {i : Nat} {p : Int} (hi : i < e.accounts.size) :
    acc (set_pnl e i p) i = { acc e i with pnl := p } := by
  unfold set_pnl; dsimp only; rw [acc_modAcc]
  rw [ite_cond_eq_true _ _ (eq_true ⟨rfl, hi⟩)]; rfl

theorem size_set_pnl {e : RiskEngine} {i : Nat} {p : Int} :
    (set_pnl e i p).accounts.size = e.accounts.size := by
  simp [set_pnl, modAcc, setAcc]

theorem size_set_capital {e : RiskEngine} {i c : Nat} :
    (set_capital e i c).accounts.size = e.accounts.size := by
  simp [set_capital, modAcc, setAcc]

/-- §6.2 "Compute conversion payout `y` using the pre-conversion haircut ratio ... `y = x` if
    `PNL_pos_tot == 0`, else `floor(x · h_num / h_den)`; `set_pnl(i, PNL_i − x)`; `C_i += y`":
    when `x` of matured profit converts, the account's junior claim falls by exactly `x` and its
    protected principal rises by exactly the haircut payout `y`, computed from the ratio BEFORE
    the account's own PnL and capital move — the converting account cannot raise its own payout
    by the conversion itself. Stated for an account without fee debt (with debt, the sweep of
    §6.3, `pay_fee_debt_exact`, follows). Hypotheses: slot inside the slab; PnL an `i128`
    (`pnl < 2^127`); the new capital fits `u128` (it is bounded by the vault). -/
theorem conversion_exact (e : RiskEngine) (i : Nat) (hi : i < e.accounts.size)
    (hpos : 0 < (acc e i).pnl) (hp127 : (acc e i).pnl < 2 ^ 127)
    (hfc : 0 ≤ (acc e i).fee_credits) :
    let a := acc e i
    let avail := u128_sat_sub a.pnl.toNat a.reserved_pnl
    let x := min avail (warmup_cap_for e avail a.warmup_slope_per_step
      (u64_sat_sub e.current_slot a.warmup_started_at_slot))
    let h := haircut_ratio e
    let y := if h.2 = 0 then x else mul_u128 x h.1 / h.2
    0 < x → a.capital + y < 2 ^ 128 →
    (acc (warmupConvertCore e i) i).pnl = a.pnl - x ∧
      (acc (warmupConvertCore e i) i).capital = a.capital + y := by
  intro a avail x h y hx hfit
  have hap : a.pnl = (acc e i).pnl := rfl
  have hxa : x ≤ avail := Nat.min_le_left _ _
  have havail : avail ≤ a.pnl.toNat := by
    show u128_sat_sub a.pnl.toNat a.reserved_pnl ≤ _
    unfold u128_sat_sub satU; split <;> (try split) <;> omega
  have hx127 : x < 2 ^ 127 := by omega
  have hcast : u128_as_i128 x = x := u128_as_i128_small x hx127
  unfold warmupConvertCore
  simp only [show (acc e i).pnl > 0 from hpos, ite_true]
  rw [if_pos (show x > 0 from hx)]
  rw [hcast]
  generalize hE1 : set_pnl e i ((acc e i).pnl - (x : Int)) = e1
  have h1 : acc e1 i = { acc e i with pnl := (acc e i).pnl - x } := by
    rw [← hE1]; exact acc_set_pnl_self' hi
  have hs1 : e1.accounts.size = e.accounts.size := by rw [← hE1]; exact size_set_pnl
  have hadd : add_u128 (acc e1 i).capital y = a.capital + y := by
    rw [h1]; show u128_sat_add a.capital y = _
    unfold u128_sat_add satU; split <;> (try split) <;> omega
  rw [hadd]
  generalize hE2 : set_capital e1 i (a.capital + y) = e2
  have h2 : acc e2 i = { acc e i with pnl := (acc e i).pnl - x, capital := a.capital + y } := by
    rw [← hE2, acc_set_capital_self (by omega), h1]
  have hs2 : e2.accounts.size = e.accounts.size := by rw [← hE2, size_set_capital, hs1]
  have h3 : pay_fee_debt_from_capital e2 i = e2 := by
    unfold pay_fee_debt_from_capital
    rw [h2]; simp only
    rw [if_neg (by omega)]
  rw [h3]
  have hsm : ∀ (E : RiskEngine) (f : Account → Account), (modAcc E i f).accounts.size =
      E.accounts.size := by intro E f; simp [modAcc, setAcc]
  simp only [acc_modAcc, hsm, hs2, hi, and_self, ite_true, h2]
  refine ⟨?_, ?_⟩ <;> first | trivial | rfl

end ColadaEngine.Percolator.SpecMapSB
