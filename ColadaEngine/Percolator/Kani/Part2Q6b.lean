/-
  `percolator/tests/kani.rs` harness 82 (`proof_deposit_preserves_inv`, kani.rs:4100), money part,
  over wt/i's `deposit` (`Vault.lean`, colada.rs:2684). Imports wt/i's `Proofs/Trading.lean`.
-/
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator ColadaEngine.Percolator.Local

theorem settleLossCore_of_zero {e : RiskEngine} {i : Nat} (h : (acc e i).pnl = 0) :
    settleLossCore e i = e := by
  unfold settleLossCore; simp [h]

theorem warmupConvertCore_of_zero {e : RiskEngine} {i : Nat} (h : (acc e i).pnl = 0) :
    warmupConvertCore e i = e := by
  unfold warmupConvertCore; simp [h]

/-- The fee-debt sweep moves capital into insurance one for one (no saturation when the two fit
    in `u128`, which conservation `c_tot + insurance ≤ vault < 2^128` guarantees). -/
theorem pay_fee_debt_money {e : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hb : (acc e i).capital + e.insurance_fund.balance < 2 ^ 128) :
    (acc (pay_fee_debt_from_capital e i) i).capital +
        (pay_fee_debt_from_capital e i).insurance_fund.balance =
      (acc e i).capital + e.insurance_fund.balance := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · have hpl : min (neg_i128_to_u128 (acc e i).fee_credits) (acc e i).capital ≤
          (acc e i).capital := Nat.min_le_right _ _
      generalize min (neg_i128_to_u128 (acc e i).fee_credits) (acc e i).capital = pay at *
      rw [u128_sat_sub_spec (by omega), acc_modAcc]
      have hsz : (creditInsurance (set_capital e i ((acc e i).capital - pay)) pay).accounts.size =
          e.accounts.size := by simp [creditInsurance, set_capital, modAcc]
      rw [if_pos ⟨rfl, by rw [hsz]; exact hi⟩]
      simp only [creditInsurance_acc, acc_set_capital_self hi]
      have hI : (modAcc (creditInsurance (set_capital e i ((acc e i).capital - pay)) pay) i
          (fun a => { a with fee_credits := i128_sat_add a.fee_credits (u128_as_i128 pay) })).insurance_fund.balance
          = u128_sat_add e.insurance_fund.balance pay := rfl
      rw [hI, u128_sat_add_eq (by omega)]
      omega
    · rfl
  · rfl

/-- **A deposit into an account without PnL lands entirely in that account's capital or in
    insurance** (harness 82, generalised): `capital + insurance` rises by exactly `amount`, and the
    vault by exactly `amount` — nothing is lost, nothing is created, whatever maintenance-fee debt
    the deposit pays first. Kani's `cap_after = cap_before + amount` is the case where no fee is paid
    (insurance unchanged).
    Hypotheses: `hcons` — `c_tot + insurance ≤ vault < 2^128` and the account's capital is part of
    `c_tot` (Kani's `canonical_inv`: conservation and exact aggregates); `hi` — the slot is inside the
    slab (`RiskEngine.WF`: `accounts.size = MAX_ACCOUNTS`, and `deposit` checks `is_used`);
    `hp` — the account's PnL is 0 (the harness's fresh account; with PnL the deposit also settles
    loss or converts profit, covered by wt/i's `deposit_consAt`). -/
theorem deposit_flat_money {M : Nat} {e e' : RiskEngine} {idx amount now_slot : Nat}
    (hcons : ConsAt e idx) (hi : idx < e.accounts.size) (hp : (acc e idx).pnl = 0)
    (h : deposit M e idx amount now_slot = .ok e') :
    (acc e' idx).capital + e'.insurance_fund.balance =
        (acc e idx).capital + e.insurance_fund.balance + amount ∧
      e'.vault = e.vault + amount := by
  have hv := deposit_vault h
  refine ⟨?_, hv⟩
  have hc := hcons.cons; have hcap := hcons.cap; have hvl := hcons.vault
  unfold deposit at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨u, hin, e2, hw, rfl⟩ := h
  have hb := check_inflow_ok hin
  rw [settle_warmup_to_capital_eq hw] at hv ⊢
  generalize hd : depositFeeCore _ _ amount now_slot = d at *
  obtain ⟨a, rem, pay⟩ := d
  obtain ⟨hac, hap, hsum⟩ := depositFeeCore_spec hd
  dsimp only at hb hv ⊢
  -- the account after the fee step and the capital credit
  generalize hE : set_capital _ idx _ = E at hv ⊢
  have hEsz : idx < E.accounts.size := by
    rw [← hE]; simpa [set_capital, modAcc, creditInsurance, setAcc] using hi
  have hacc1 : acc (setAcc { e with current_slot := now_slot } idx a) idx = a := by
    rw [acc_setAcc]; exact if_pos ⟨rfl, hi⟩
  have hEacc : acc E idx = { a with capital := add_u128 a.capital rem } := by
    rw [← hE, acc_set_capital_self (by simpa [creditInsurance, setAcc] using hi)]
    exact congrArg (fun x : Account => { x with capital := add_u128 x.capital rem }) hacc1
  have hEins : E.insurance_fund.balance = u128_sat_add e.insurance_fund.balance pay := by
    rw [← hE]; rfl
  have hEp : (acc E idx).pnl = 0 := by rw [hEacc]; simp only; exact hap.trans hp
  rw [settleLossCore_of_zero hEp, warmupConvertCore_of_zero hEp]
  have hpay : pay ≤ amount := by omega
  have hins : u128_sat_add e.insurance_fund.balance pay = e.insurance_fund.balance + pay :=
    u128_sat_add_eq (by omega)
  have hcapE : add_u128 a.capital rem = (acc e idx).capital + rem := by
    have hac' : a.capital = (acc e idx).capital := hac
    unfold add_u128; rw [hac']; exact u128_sat_add_eq (by omega)
  rw [pay_fee_debt_money hEsz (by rw [hEacc, hEins]; simp only; rw [hcapE, hins]; omega),
    hEacc, hEins]
  simp only
  rw [hcapE, hins]
  omega

end ColadaEngine.Percolator.Q6
