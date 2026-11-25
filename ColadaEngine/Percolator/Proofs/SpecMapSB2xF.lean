/-
  Conv.5 of `percolator/spec.md` (§6.2: `w_start_i = current_slot`, then the slope update of
  §5.4) on the executable `warmupConvertCore` (`Percolator/Trading.lean`). The clause map is
  `docs/SPEC_MAP_SB.md`.
-/
import ColadaEngine.Percolator.Proofs.SpecMapSB3

namespace ColadaEngine.Percolator.SB2x
open ColadaEngine.Percolator ColadaEngine.Percolator.Local
set_option autoImplicit false

/-- `pay_fee_debt_from_capital` (`colada.rs:1319`) keeps the clock, the parameters and the slab size. -/
theorem pf_fields (e : RiskEngine) (i : Nat) :
    (pay_fee_debt_from_capital e i).current_slot = e.current_slot ∧
    (pay_fee_debt_from_capital e i).params = e.params ∧
    (pay_fee_debt_from_capital e i).accounts.size = e.accounts.size := by
  unfold pay_fee_debt_from_capital
  dsimp only
  split
  · split <;> simp [set_capital, modAcc, setAcc, creditInsurance]
  · simp

/-- **Conv.5** (`colada.rs:3546–3561`, the conversion step `warmupConvertCore` of the trading
    model). Whenever the account holds positive PnL, the conversion ends by restarting its
    warmup clock at `current_slot` and setting its slope to `floor(AvailGross / T)` computed on
    the PnL left AFTER the conversion: the profit still unconverted vests over a fresh full
    warmup period from now. Hypotheses: the slot is inside the slab (the Rust indexes
    `accounts[idx]` after the callers' `idx < MAX_ACCOUNTS` check) and `PNL_i > 0` (the branch
    the clause is about; with no profit nothing is written). -/
theorem conversion_restarts_clock (e : RiskEngine) (i : Nat) (hi : i < e.accounts.size)
    (hpos : 0 < (acc e i).pnl) :
    (acc (warmupConvertCore e i) i).warmup_started_at_slot = e.current_slot ∧
    (acc (warmupConvertCore e i) i).warmup_slope_per_step =
      (if e.params.warmup_period_slots > 0
       then availGross (acc (warmupConvertCore e i) i) / e.params.warmup_period_slots
       else availGross (acc (warmupConvertCore e i) i)) := by
  unfold warmupConvertCore
  simp only [show (acc e i).pnl > 0 from hpos, ite_true]
  generalize hE2 : (if _ > 0 then _ else e) = e2
  have h2 : e2.current_slot = e.current_slot ∧ e2.params = e.params ∧ e2.accounts.size = e.accounts.size := by
    rw [← hE2]; split
    · show _ ∧ _
      refine ⟨?_, ?_, ?_⟩
      · rw [(pf_fields _ _).1]; rfl
      · rw [(pf_fields _ _).2.1]; rfl
      · rw [(pf_fields _ _).2.2]; simp [set_capital, set_pnl, modAcc, setAcc]
    · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hc, hp, hs⟩ := h2
  have hi2 : i < e2.accounts.size := hs ▸ hi
  have hsz : ∀ (f : Account → Account), (modAcc e2 i f).accounts.size = e2.accounts.size := by
    intro f; simp [modAcc, setAcc]
  simp only [acc_modAcc, hi2, and_self, ite_true, hsz, true_and]
  refine ⟨hc, ?_⟩
  have hpm : ∀ (f : Account → Account), (modAcc e2 i f).params = e.params := fun _ => hp
  simp only [hpm]
  rfl

end ColadaEngine.Percolator.SB2x
