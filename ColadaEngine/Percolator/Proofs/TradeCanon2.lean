/-
  The per-account invariant (`kani.rs:373`, `PerAcct`) of the two traders through the
  after-commit phase of `execute_trade` (`colada.rs:3428–3449`, model `tradeAfter`).
-/
import ColadaEngine.Percolator.Proofs.TradeCanon
import ColadaEngine.Percolator.Kani.Part2Q3b
import ColadaEngine.Percolator.Kani.Part3R2b

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

theorem res_modAcc {e : RiskEngine} {i j : Nat} {f : Account → Account}
    (hf : ∀ a, (f a).reserved_pnl = a.reserved_pnl) :
    (Local.acc (Local.modAcc e i f) j).reserved_pnl = (Local.acc e j).reserved_pnl :=
  (modAcc_sameRes hf).res j

theorem clamp_lt {p : Int} (h : p < 2 ^ 127) : clamp_pos_i128 p < 2 ^ 127 := by
  unfold clamp_pos_i128; split <;> omega

/-- The slope update (`colada.rs:2354`) leaves the account satisfying `PerAcct` when its reserve
    is covered and its PnL and position are `i128` values other than `i128::MIN`: the new slope is
    at most the positive PnL, below `2^127`. -/
theorem update_warmup_slope_pa {M : Nat} {e e' : RiskEngine} {i : Nat}
    (hi : i < e.accounts.size)
    (hr : (Local.acc e i).reserved_pnl ≤ clamp_pos_i128 (Local.acc e i).pnl)
    (hn : (Local.acc e i).pnl ≠ I128_MIN) (hw : (Local.acc e i).pnl < 2 ^ 127)
    (hp : (Local.acc e i).position_size ≠ I128_MIN)
    (h : Local.update_warmup_slope M e i = .ok e') : PerAcct (Local.acc e' i) := by
  unfold Local.update_warmup_slope at h
  split at h
  · cases h
  cases h
  rw [Q3.modAcc_acc _ _ _ _ hi, if_pos rfl]
  refine ⟨hr, hn, hp, ?_⟩
  show (if e.params.warmup_period_slots > 0 then _ else _) ≠ U128_MAX
  have h1 := u128_sat_sub_le (clamp_pos_i128 (Local.acc e i).pnl) (Local.acc e i).reserved_pnl
  have h2 := clamp_lt hw
  have hU : (2 : Nat) ^ 127 < U128_MAX := by unfold U128_MAX; omega
  unfold sub_u128
  split
  · have := Nat.div_le_self (u128_sat_sub (clamp_pos_i128 (Local.acc e i).pnl)
      (Local.acc e i).reserved_pnl) e.params.warmup_period_slots
    omega
  · omega

/-- Loss settlement (`colada.rs:3462–3478`) leaves the PnL at `max(pnl, 0)`. -/
theorem settleLossCore_max {e : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hmin : I128_MIN ≤ (Local.acc e i).pnl) :
    (Local.acc (settleLossCore e i) i).pnl = max (Local.acc e i).pnl 0 := by
  by_cases hp : 0 ≤ (Local.acc e i).pnl
  · rw [(Q3.settleLossCore_nonneg_keeps hi).2.2.2 hp]; omega
  · rw [(settleLossCore_negative e i hi hmin (by omega)).1]; omega

/-- Profit conversion (`colada.rs:3515–3562`) keeps the reserve covered: the converted amount is
    at most `pnl − reserved`. -/
theorem warmupConvertCore_res {e : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hr : ((Local.acc e i).reserved_pnl : Int) ≤ (Local.acc e i).pnl)
    (hw : (Local.acc e i).pnl < 2 ^ 127) :
    ((Local.acc (warmupConvertCore e i) i).reserved_pnl : Int) ≤
      (Local.acc (warmupConvertCore e i) i).pnl := by
  unfold warmupConvertCore
  dsimp only
  split
  · have hle : (Local.acc e i).pnl.toNat ≤ U128_MAX := by unfold U128_MAX; omega
    rw [Kani.pnl_modAcc, Kani.pnl_modAcc, res_modAcc, res_modAcc]
    rotate_left
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    exact (Q3.convert_step hi (Nat.le_trans (Nat.min_le_left _ _)
      (Nat.le_of_eq (u128_sat_sub_eq hle))) hr hw).2.2.1
  · exact hr

end ColadaEngine.Percolator.TradeCanon
