/-
  `execute_trade` settlement phase (`colada.rs:3079–3122`, model `tradeSettle`): funding,
  mark-to-oracle, warmup restart and maintenance fee for both sides keep the slab invariant.
-/
import ColadaEngine.Percolator.Proofs.TradeInvCommit

namespace ColadaEngine.Percolator.TradeInv
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani

/-- With `pnl_pos_tot ≤ 2^127`, adding the positive part of any `i128` PnL fits a `u128`. -/
theorem room_fit {P : Nat} {p : Int} (hP : P ≤ 2 ^ 127) (hp : p ≤ I128_MAX) :
    P + clamp_pos_i128 p ≤ U128_MAX := by
  unfold clamp_pos_i128 U128_MAX; unfold I128_MAX at hp; split <;> omega

theorem fundingPayStep_shape {e e' : RiskEngine} {i : Nat} {d : Int}
    (h : Local.fundingPayStep e i d = .ok e') :
    e' = e ∨ ∃ np : Int, np ≤ I128_MAX ∧ e' = Local.set_pnl e i np := by
  unfold Local.fundingPayStep at h
  split at h
  · simp only [ex_bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at h)
    · obtain ⟨_, _, _, _, np, hnp, rfl⟩ := h
      unfold Local.okOr at hnp; split at hnp
      · cases hnp; rename_i hc; exact Or.inr ⟨_, chkI_some_le' hc, rfl⟩
      · cases hnp
    · obtain ⟨_, _, np, hnp, rfl⟩ := h
      unfold Local.okOr at hnp; split at hnp
      · cases hnp; rename_i hc; exact Or.inr ⟨_, chkI_some_le' hc, rfl⟩
      · cases hnp
  · simp only [ex_pure_ok] at h; exact Or.inl h.symm

/-- **Funding settlement keeps the slab invariant** (`colada.rs:2479–2530`, `touch_account`):
    the payment moves only the account's PnL (and `pnl_pos_tot` with it), then the snapshot.
    Hypothesis: `hroom` — `pnl_pos_tot ≤ 2^127` before the write (`NoSat`; `set_pnl` adds
    saturating, `colada.rs:898`). -/
theorem local_touch_account_slab {M : Nat} {e e' : RiskEngine} {i : Nat} (hinv : SlabInv M e)
    (hroom : e.pnl_pos_tot ≤ 2 ^ 127) (h : Local.touch_account M e i = .ok e') :
    SlabInv M e' ∧ is_used M e i = true := by
  unfold Local.touch_account at h
  split at h
  · cases h
  rename_i hu
  have hu' : is_used M e i = true := by rw [← tl_is_used_eq]; simpa using hu
  refine ⟨?_, hu'⟩
  unfold Local.settle_account_funding at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨d, _, e1, h1, rfl⟩ := h
  have hs1 : SlabInv M e1 ∧ e1.used = e.used := by
    rcases fundingPayStep_shape h1 with rfl | ⟨np, hnp, rfl⟩
    · exact ⟨hinv, rfl⟩
    · rw [tl_set_pnl_eq]
      exact ⟨set_pnl_inv hinv hu' (room_fit hroom hnp), rfl⟩
  have hu1 : is_used M e1 i = true := by
    have : is_used M e1 i = is_used M e i := by unfold is_used; rw [hs1.2]
    rw [this]; exact hu'
  rw [tl_modAcc_eq]
  exact setAcct_inert_inv hs1.1 hu1 rfl rfl rfl rfl

/-- **Realising the mark keeps the slab invariant** (`colada.rs:2539`, `settle_mark_to_oracle`).
    Hypothesis: `hroom` as in `local_touch_account_slab`. -/
theorem local_settle_mark_slab {M : Nat} {e e' : RiskEngine} {i o : Nat} (hinv : SlabInv M e)
    (hroom : e.pnl_pos_tot ≤ 2 ^ 127) (h : Local.settle_mark_to_oracle M e i o = .ok e') :
    SlabInv M e' := by
  have hsz : i < e.accounts.size := by
    rw [hinv.2.2.2.1]; exact is_used_lt (settle_mark_ok_shape h).1
  have hagg := settle_mark_aggregates h hsz hinv.1 hroom
  have hcons := settle_mark_conservation h hinv.2.1
  rcases (settle_mark_ok_shape h).2 with h' | ⟨p, _, h'⟩ <;> subst h'
  · exact SlabInv_frame hinv hagg hcons rfl rfl rfl (size_setAcct _ _ _) rfl
  · exact SlabInv_frame hinv hagg hcons rfl rfl rfl (by simp [setAcct, set_pnl]) rfl

theorem set_capital_c_tot_down {e : RiskEngine} {i c : Nat} (hc : c ≤ (acct e i).capital)
    (hct : e.c_tot ≤ U128_MAX) :
    (Percolator.set_capital e i c).c_tot = e.c_tot - ((acct e i).capital - c) := by
  unfold Percolator.set_capital; dsimp only [setAcct]
  split
  · have h0 : c - (acct e i).capital = 0 := by omega
    rw [h0, u128_sat_add_eq (by omega)]; omega
  · rw [u128_sat_sub_eq hct]

/-- **The maintenance-fee charge keeps the slab invariant** (`colada.rs:1209–1240`): the fee
    debt is paid from capital into insurance, one for one. -/
theorem maintenanceFeeCharge_slab {M : Nat} {e : RiskEngine} {i now dt : Nat} (hinv : SlabInv M e)
    (hu : is_used M e i = true) : SlabInv M (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge; dsimp only
  have h1 := setAcct_inert_inv (M := M) (e := e) (idx := i) (a := { acct e i with
      last_fee_slot := now
      fee_credits := i128_sat_sub (acct e i).fee_credits
        (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) hinv hu rfl rfl rfl rfl
  rw [← tl_modAcc_eq e i (fun a => { a with
      last_fee_slot := now
      fee_credits := i128_sat_sub a.fee_credits
        (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) })] at h1
  have hu1 : is_used M (Local.modAcc e i fun a => { a with
      last_fee_slot := now
      fee_credits := i128_sat_sub a.fee_credits
        (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) i = true := hu
  generalize (Local.modAcc e i fun a => { a with
      last_fee_slot := now
      fee_credits := i128_sat_sub a.fee_credits
        (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) = e1 at h1 hu1 ⊢
  split
  · dsimp only
    rw [tl_acc_eq, tl_set_capital_eq]
    have hcons : Conservation e1 := h1.2.1
    have hvm : e1.vault ≤ U128_MAX := h1.2.2.2.2.2.2
    have hct : e1.c_tot ≤ U128_MAX := by unfold Conservation at hcons; omega
    have hcap := cap_le_c_tot h1.1 hu1
    have hpl : min (neg_i128_to_u128 (acct e1 i).fee_credits) (acct e1 i).capital ≤
        (acct e1 i).capital := Nat.min_le_right _ _
    generalize min (neg_i128_to_u128 (acct e1 i).fee_credits) (acct e1 i).capital = pay at *
    rw [u128_sat_sub_eq (by omega)]
    have h2 := set_capital_down_inv (c := (acct e1 i).capital - pay) h1 hu1 (Nat.sub_le _ _)
    have hct2 := set_capital_c_tot_down (i := i) (c := (acct e1 i).capital - pay) (Nat.sub_le _ _) hct
    have hu2 : is_used M (Percolator.set_capital e1 i ((acct e1 i).capital - pay)) i = true := hu1
    have h3 : SlabInv M (Local.creditInsurance
        (Percolator.set_capital e1 i ((acct e1 i).capital - pay)) pay) := by
      refine SlabInv_frame h2 h2.1 ?_ rfl rfl rfl rfl rfl
      unfold Conservation at hcons ⊢
      show (Percolator.set_capital e1 i ((acct e1 i).capital - pay)).c_tot +
        u128_sat_add (Percolator.set_capital e1 i ((acct e1 i).capital - pay)).insurance_fund.balance
          pay ≤ (Percolator.set_capital e1 i ((acct e1 i).capital - pay)).vault
      have hi : (Percolator.set_capital e1 i ((acct e1 i).capital - pay)).insurance_fund =
          e1.insurance_fund := rfl
      have hv : (Percolator.set_capital e1 i ((acct e1 i).capital - pay)).vault = e1.vault := rfl
      rw [hi, hv]
      have := u128_sat_add_le e1.insurance_fund.balance pay
      omega
    rw [tl_modAcc_eq]
    exact setAcct_inert_inv h3 hu2 rfl rfl rfl rfl
  · exact h1

/-- **The maintenance fee keeps the slab invariant** (`colada.rs:1190`,
    `settle_maintenance_fee`). -/
theorem local_settle_maintenance_fee_slab {M : Nat} {e e' : RiskEngine} {i now o paid : Nat}
    (hinv : SlabInv M e) (h : Local.settle_maintenance_fee M e i now o = .ok (e', paid)) :
    SlabInv M e' := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  rename_i hu
  have hu' : is_used M e i = true := by
    rw [← tl_is_used_eq]; simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      not_or, Bool.not_eq_false] at hu; exact hu.2
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hinv
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have t := maintenanceFeeCharge_slab (now := now)
      (dt := u64_sat_sub now (Local.acc e i).last_fee_slot) hinv hu'
    rw [h] at t; exact t

end ColadaEngine.Percolator.TradeInv
