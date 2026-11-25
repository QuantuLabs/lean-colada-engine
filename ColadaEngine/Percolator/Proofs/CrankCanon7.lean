/-
  LEAN-FQ: the crank's copy of the warmup settlement is the trading model's.
-/
import ColadaEngine.Percolator.Proofs.CrankCanon6

namespace ColadaEngine.Percolator.FQ
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3

/-- The loss half of the crank's warmup settlement (`colada.rs:3497–3513`) is the trading model's
    `settleLossCore`: the same loss is paid from capital and the same remainder written off. -/
theorem warmLoss_eq_core (e : RiskEngine) (idx : Nat) : warmLoss e idx = settleLossCore e idx := by
  unfold warmLoss settleLossCore lossPayStep
  simp only [acc_eq_acct, local_set_pnl_copy_eq, local_set_capital_copy_eq]
  rfl

/-- The profit half (`colada.rs:3515–3562`) is the trading model's `warmupConvertCore` whenever the
    account's PnL is below `2^127`: the same matured profit leaves PnL and the same haircut amount
    enters capital (`pnl - x` and `pnl - (x as i128)` agree since `x ≤ pnl < 2^127`). -/
theorem warmProfit_eq_core (e : RiskEngine) (idx : Nat) (hw : (acct e idx).pnl < 2 ^ 127) :
    warmProfit e idx = .ok (warmupConvertCore e idx) := by
  unfold warmProfit warmupConvertCore
  simp only [acc_eq_acct, local_set_pnl_copy_eq, local_set_capital_copy_eq, local_modAcc_eq,
    local_pay_fee_debt_from_capital_copy_eq, local_haircut_ratio_copy_eq, local_warmup_cap_for_copy_eq,
    Local.availGross, keeper_acct_copy_eq, keeper_setAcct_copy_eq, keeper_set_pnl_copy_eq,
    keeper_set_capital_copy_eq, keeper_pay_fee_debt_from_capital_copy_eq, keeper_haircut_ratio_copy_eq,
    keeper_warmup_cap_for_copy_eq]
  by_cases hp : (acct e idx).pnl > 0
  · have hx : min (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl)
        (warmup_cap_for e (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl)
          (acct e idx).warmup_slope_per_step
          (u64_sat_sub e.current_slot (acct e idx).warmup_started_at_slot)) < 2 ^ 127 := by
      have h1 := Nat.min_le_left (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl)
        (warmup_cap_for e (u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl)
          (acct e idx).warmup_slope_per_step
          (u64_sat_sub e.current_slot (acct e idx).warmup_started_at_slot))
      have h2 : u128_sat_sub (acct e idx).pnl.toNat (acct e idx).reserved_pnl ≤
          (acct e idx).pnl.toNat := by
        unfold u128_sat_sub satU; split <;> (try split) <;> omega
      omega
    simp only [hp, ↓reduceIte, Q3.u128_as_i128_small hx]
    rfl
  · simp only [hp, ↓reduceIte]

/-- **The crank settles warmup exactly as the trading model does.** For every state whose account
    PnL is an `i128` below `2^127` (`RiskEngine.WF`), the crank's copy of
    `settle_warmup_to_capital` (`colada.rs:3490`, run by the crank through
    `settle_warmup_to_capital_for_crank`, `colada.rs:1310`) returns the same result as the trading
    model's, so the loss is paid and the matured profit converted to capital by the same amounts,
    and every theorem about the trading model's settlement (`FS.settle_warmup_loss_canon`,
    `Q6.settle_warmup_positive_canon`) applies to the crank's visit. -/
theorem keeper_settle_warmup_eq (M : Nat) {e : RiskEngine} {idx : Nat}
    (hsz : idx < e.accounts.size) (hmin : I128_MIN ≤ (acct e idx).pnl)
    (hw : (acct e idx).pnl < 2 ^ 127) :
    KeeperLocal.settle_warmup_to_capital M e idx = Percolator.settle_warmup_to_capital M e idx := by
  have hw' : (acct (settleLossCore e idx) idx).pnl < 2 ^ 127 := by
    by_cases hneg : (acct e idx).pnl < 0
    · have h0 := (settleLossCore_negative e idx hsz (by rw [acc_eq_acct]; exact hmin)
        (by rw [acc_eq_acct]; exact hneg)).1
      rw [acc_eq_acct] at h0; omega
    · rw [(settleLossCore_nonneg_keeps hsz).2.2.2 (by rw [acc_eq_acct]; omega)]; exact hw
  rw [settle_warmup_split, warmLoss_eq_core, warmProfit_eq_core _ _ hw']
  unfold Percolator.settle_warmup_to_capital
  simp only [keeper_is_used_copy_eq, local_is_used_copy_eq]
  rfl

end ColadaEngine.Percolator.FQ
