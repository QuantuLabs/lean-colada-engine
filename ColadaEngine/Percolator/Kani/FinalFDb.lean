/-
  `percolator/tests/kani.rs` harness 82 (`proof_deposit_preserves_inv`, kani.rs:4103), its
  `cap_after == cap_before + amount` assertion, over `deposit` (`Vault.lean`, colada.rs:2684).
-/
import ColadaEngine.Percolator.Kani.Part2Q6b

namespace ColadaEngine.Percolator.FD
open ColadaEngine.Percolator ColadaEngine.Percolator.Local

/-- `colada.rs:2701–2725`: with no maintenance fee due since `last_fee_slot` and no fee debt, the
    fee step leaves the account as it is and the whole deposit is left for capital. -/
theorem depositFeeCore_noFee {fps amount now : Nat} {a : Account} (hf : 0 ≤ a.fee_credits)
    (hdt : now ≤ a.last_fee_slot) : depositFeeCore fps a amount now = (a, amount, 0) := by
  have h0 : u64_sat_sub now a.last_fee_slot = 0 := by
    unfold u64_sat_sub satU; split <;> (try split) <;> omega
  unfold depositFeeCore; simp only [h0]
  simp [show ¬ a.fee_credits < 0 by omega]

/-- **A deposit with no fee due lands entirely in capital** (harness 82's
    `cap_after == cap_before + amount`), for every capital, amount and state, not only Kani's fresh
    account and amount < 100 000; overflow is excluded by `deposit`'s own inflow gate
    (`check_inflow`, colada.rs:2691). Hypotheses: `hi` — the slot is inside the slab
    (`RiskEngine.WF`); `hp`, `hf`, `hdt` — the harness's account: PnL 0, no fee debt, no slot elapsed
    since its last fee (a fresh account at slot 0; with a fee due the deposit pays it into insurance
    first, `Q6.deposit_flat_money`). -/
theorem deposit_capital_exact {M : Nat} {e e' : RiskEngine} {idx amount now : Nat}
    (hi : idx < e.accounts.size) (hp : (acc e idx).pnl = 0)
    (hf : 0 ≤ (acc e idx).fee_credits) (hdt : now ≤ (acc e idx).last_fee_slot)
    (h : deposit M e idx amount now = .ok e') :
    (acc e' idx).capital = (acc e idx).capital + amount := by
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
  rw [settle_warmup_to_capital_eq hw]
  have hd : depositFeeCore e.params.maintenance_fee_per_slot
      (acc { e with current_slot := now } idx) amount now = (acc e idx, amount, 0) :=
    depositFeeCore_noFee hf hdt
  rw [hd]
  dsimp only at hb ⊢
  generalize hE : set_capital _ idx _ = E
  have hacc1 : acc (setAcc { e with current_slot := now } idx (acc e idx)) idx = acc e idx := by
    rw [acc_setAcc]; exact if_pos ⟨rfl, hi⟩
  have hEacc : acc E idx = { acc e idx with capital := add_u128 (acc e idx).capital amount } := by
    rw [← hE, acc_set_capital_self (by simpa [creditInsurance, setAcc] using hi)]
    exact congrArg (fun x : Account => { x with capital := add_u128 x.capital amount }) hacc1
  have hEp : (acc E idx).pnl = 0 := by rw [hEacc]; exact hp
  rw [Q6.settleLossCore_of_zero hEp, Q6.warmupConvertCore_of_zero hEp]
  have hnp : pay_fee_debt_from_capital E idx = E := by
    unfold pay_fee_debt_from_capital
    rw [if_neg (by rw [hEacc]; dsimp only; omega)]
  rw [hnp, hEacc]
  dsimp only
  have hb5 : (acc e idx).capital + amount < 2 ^ 128 := hb.2.2.2.2
  unfold add_u128; exact u128_sat_add_eq hb5

end ColadaEngine.Percolator.FD
