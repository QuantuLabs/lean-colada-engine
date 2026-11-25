/-
  Kani harness 23 `fast_frame_deposit_only_mutates_one_account_vault_and_warmup` (`kani.rs:1410`),
  final form: the third assertion, "insurance unchanged", over the `Vault` model (`deposit`,
  `colada.rs:2684`), under the harness's own parameters (`test_params`: maintenance fee 0) and
  its fresh account (no fee debt). The frame and vault assertions are `deposit_frame` (Part1c).
-/
import ColadaEngine.Percolator.Kani.Part1c

namespace ColadaEngine.Percolator.Kani.FinalFA2
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani.Part1
set_option autoImplicit false

/-- A step that leaves the insurance fund and account `i`'s fee credits untouched. -/
def Keeps (i : Nat) (e e' : RiskEngine) : Prop :=
  e'.insurance_fund = e.insurance_fund ∧ (Local.acc e' i).fee_credits = (Local.acc e i).fee_credits

theorem Keeps.rfl' {i : Nat} {e : RiskEngine} : Keeps i e e := ⟨rfl, rfl⟩

theorem Keeps.trans {i : Nat} {a b c : RiskEngine} (h1 : Keeps i a b) (h2 : Keeps i b c) :
    Keeps i a c := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem keeps_modAcc (e : RiskEngine) (i : Nat) (f : Account → Account)
    (hf : ∀ a, (f a).fee_credits = a.fee_credits) : Keeps i e (Local.modAcc e i f) := by
  refine ⟨rfl, ?_⟩
  unfold Local.acc Local.modAcc Local.setAcc
  by_cases h : i < e.accounts.size
  · simp [h, hf, Local.acc]
  · simp [h]

theorem keeps_set_capital (e : RiskEngine) (i c : Nat) : Keeps i e (Local.set_capital e i c) :=
  Keeps.trans ⟨rfl, rfl⟩ (keeps_modAcc _ _ _ (fun _ => rfl))

theorem keeps_set_pnl (e : RiskEngine) (i : Nat) (p : Int) : Keeps i e (Local.set_pnl e i p) :=
  Keeps.trans ⟨rfl, rfl⟩ (keeps_modAcc _ _ _ (fun _ => rfl))

/-- With no fee debt, the fee-debt sweep (`colada.rs:1319`) does nothing. -/
theorem pay_fee_debt_noop (e : RiskEngine) (i : Nat) (h : 0 ≤ (Local.acc e i).fee_credits) :
    Local.pay_fee_debt_from_capital e i = e := by
  unfold Local.pay_fee_debt_from_capital
  rw [if_neg (by omega)]

theorem keeps_pay_after {i : Nat} {e x : RiskEngine} (hk : Keeps i e x)
    (h : 0 ≤ (Local.acc e i).fee_credits) : Keeps i e (Local.pay_fee_debt_from_capital x i) := by
  rw [pay_fee_debt_noop x i (by rw [hk.2]; exact h)]; exact hk

/-- `Local.check_inflow` (`colada.rs:2690`) accepted: insurance fee revenue + the insurance share fits. -/
theorem check_inflow_rev {e : RiskEngine} {a ti tc cap : Nat}
    (hc : Local.check_inflow e a ti tc cap = .ok ()) :
    (u128_checked_add e.insurance_fund.fee_revenue ti).isSome = true := by
  unfold Local.check_inflow at hc
  dsimp only at hc
  split at hc
  · rename_i hok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1.2
  · cases hc

theorem sat_add_zero {a : Nat} (h : a ≤ U128_MAX) : u128_sat_add a 0 = a := by
  unfold u128_sat_add satU
  unfold U128_MAX at h
  rw [if_neg (by omega), if_neg (by omega)]
  omega

theorem lt_of_checked {a b : Nat} (h : (u128_checked_add a b).isSome = true) : a ≤ U128_MAX := by
  unfold u128_checked_add chkU at h
  unfold U128_MAX
  split at h
  · rename_i hh; have := Int.ofNat_lt.mp hh.2; omega
  · simp at h

/-- Settling a loss (`colada.rs:3462–3478`) moves only PnL and capital. -/
theorem keeps_settleLoss (e : RiskEngine) (i : Nat) : Keeps i e (settleLossCore e i) := by
  unfold settleLossCore lossPayStep
  dsimp only
  split
  · have key : ∀ x, Keeps i e x →
        Keeps i e (if (Local.acc x i).pnl < 0 then Local.set_pnl x i 0 else x) := fun x hx => by
      split
      · exact hx.trans (keeps_set_pnl _ _ _)
      · exact hx
    apply key
    split
    · exact (keeps_set_capital _ _ _).trans (keeps_set_pnl _ _ _)
    · exact Keeps.rfl'
  · exact Keeps.rfl'

/-- Converting matured profit (`colada.rs:3515–3562`) of an account without fee debt moves only
    PnL, capital and the warmup fields: its fee-debt sweep finds nothing to pay. -/
theorem keeps_warmupConvert (e : RiskEngine) (i : Nat) (h : 0 ≤ (Local.acc e i).fee_credits) :
    Keeps i e (warmupConvertCore e i) := by
  unfold warmupConvertCore
  dsimp only
  split
  · refine Keeps.trans ?_ (keeps_modAcc _ _ _ (fun _ => rfl))
    refine Keeps.trans ?_ (keeps_modAcc _ _ _ (fun _ => rfl))
    split
    · exact keeps_pay_after ((keeps_set_pnl _ _ _).trans (keeps_set_capital _ _ _)) h
    · exact Keeps.rfl'
  · exact Keeps.rfl'

theorem keeps_settle_warmup {M i : Nat} {e e' : RiskEngine} (hc : 0 ≤ (Local.acc e i).fee_credits)
    (h : settle_warmup_to_capital M e i = .ok e') : Keeps i e e' := by
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  · cases h
    have k1 := keeps_settleLoss e i
    exact k1.trans (keeps_warmupConvert _ _ (by rw [k1.2]; exact hc))

/-- With a zero per-slot fee and no fee debt, the deposit's fee step (`colada.rs:2696–2725`)
    keeps the credits non-negative and takes nothing for insurance. -/
theorem depositFeeCore_zero (a : Account) (amount now : Nat) (h : 0 ≤ a.fee_credits) :
    0 ≤ (depositFeeCore 0 a amount now).1.fee_credits ∧ (depositFeeCore 0 a amount now).2.2 = 0 := by
  unfold depositFeeCore
  have hz : i128_sat_sub a.fee_credits (u128_as_i128 (u128_sat_mul 0 (u64_sat_sub now a.last_fee_slot)))
      = satI 128 a.fee_credits := by
    simp [i128_sat_sub, u128_as_i128, u128_sat_mul, satU, wrapI, wrapU]
  have hs : 0 ≤ satI 128 a.fee_credits := by
    unfold satI; split
    · omega
    · split
      · simp
      · omega
  dsimp only
  split
  · rw [if_neg (by dsimp only; rw [hz]; omega)]
    exact ⟨by dsimp only; rw [hz]; exact hs, rfl⟩
  · rw [if_neg (by omega)]
    exact ⟨h, rfl⟩

/-- Harness 23, third assertion, for every engine, every `MAX_ACCOUNTS`, slot and amount: when the
    market charges no maintenance fee and the account owes no fee, a successful deposit leaves
    the insurance fund (balance and fee revenue) exactly as it was — a deposit cannot move money
    into or out of insurance.
    Hypotheses: `hfee` the harness's `test_params` (`maintenance_fee_per_slot = 0`); `hc0` the
    harness's fresh account (fee credits 0, so not negative). With a positive fee, the deposit
    first pays accrued fee debt into insurance, by design (`colada.rs:2696–2725`). -/
theorem deposit_insurance_unchanged {M : Nat} {e e' : RiskEngine} {idx amount now : Nat}
    (hfee : e.params.maintenance_fee_per_slot = 0) (hc0 : 0 ≤ (Local.acc e idx).fee_credits)
    (h : deposit M e idx amount now = .ok e') :
    e'.insurance_fund = e.insurance_fund := by
  have hci := (deposit_frame h).1
  obtain ⟨-, hins, -, -⟩ := check_inflow_fields hci
  unfold deposit at h
  obtain ⟨e1, hs, h⟩ := bind_ok h
  have he1 := slot_frame hs
  subst he1
  dsimp only at h
  cases hU : Local.is_used M { e with current_slot := now } idx
  · rw [if_pos (by simp [hU])] at h
    obtain ⟨u, hu, -⟩ := bind_ok h
    cases hu
  · rw [if_neg (by simp [hU])] at h
    obtain ⟨u2, -, h⟩ := bind_ok h
    obtain ⟨e6, hsw, h⟩ := bind_ok h
    have he' : e' = Local.pay_fee_debt_from_capital e6 idx := (Except.ok.inj h).symm
    subst he'
    rw [hfee] at hsw
    have hacc : Local.acc { e with current_slot := now } idx = Local.acc e idx := rfl
    obtain ⟨hpos, hpay⟩ := depositFeeCore_zero (Local.acc e idx) amount now hc0
    rw [hacc] at hsw
    generalize hd : depositFeeCore 0 (Local.acc e idx) amount now = d at hsw hpos hpay
    obtain ⟨a, rem, pay⟩ := d
    dsimp only at hsw hpos hpay
    subst hpay
    have hk1 : 0 ≤ (Local.acc (Local.setAcc { e with current_slot := now } idx a) idx).fee_credits := by
      unfold Local.acc Local.setAcc
      by_cases hi : idx < e.accounts.size
      · rw [Array.getElem?_setIfInBounds_self_of_lt hi]; exact hpos
      · rw [Array.getElem?_eq_none (by rw [Array.size_setIfInBounds]; exact Nat.le_of_not_lt hi)]
        exact Int.le_refl 0
    have hb := lt_of_checked hins
    have hr := lt_of_checked (check_inflow_rev hci)
    have hcr : (Local.creditInsurance (Local.setAcc { e with current_slot := now } idx a) 0).insurance_fund
        = e.insurance_fund := by
      unfold Local.creditInsurance
      show ({ balance := u128_sat_add e.insurance_fund.balance 0,
              fee_revenue := u128_sat_add e.insurance_fund.fee_revenue 0 } : InsuranceFund)
          = e.insurance_fund
      rw [sat_add_zero hb, sat_add_zero hr]
    have hk3 : 0 ≤ (Local.acc (Local.creditInsurance (Local.setAcc { e with current_slot := now } idx a) 0) idx).fee_credits :=
      hk1
    generalize Local.creditInsurance (Local.setAcc { e with current_slot := now } idx a) 0 = e3 at hsw hcr hk3
    have k4 : Keeps idx e3 (Local.set_capital { e3 with vault := add_u128 e3.vault amount } idx
        (add_u128 (Local.acc { e3 with vault := add_u128 e3.vault amount } idx).capital rem)) :=
      Keeps.trans ⟨rfl, rfl⟩ (keeps_set_capital _ _ _)
    have hc4 := hk3
    rw [← k4.2] at hc4
    have k5 := keeps_settle_warmup hc4 hsw
    rw [pay_fee_debt_noop _ _ (by rw [k5.2]; exact hc4), k5.1, k4.1, hcr]

end ColadaEngine.Percolator.Kani.FinalFA2
