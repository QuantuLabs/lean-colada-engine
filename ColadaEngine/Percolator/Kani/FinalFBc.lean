/-
  `percolator/tests/kani.rs` harness 55 (`proof_trading_credits_fee_to_user`, kani.rs:2650), end to
  end through `execute_trade` (`colada.rs:2978`), about wt/i's model (`Percolator/Trading.lean`)
  and the commit-stage theorem `tradeCommit_fee` (`Kani/Part2Q2.lean`).
-/
import ColadaEngine.Percolator.Kani.Part3R5

namespace ColadaEngine.Percolator.KaniFB

open ColadaEngine.Percolator ColadaEngine.Percolator.Local ColadaEngine.Percolator.Kani

/-! ## Non-negative credit balances are left alone (when no maintenance fee is charged) -/

/-- No non-negative `i128` credit balance changes from `e` to `e'`, and the parameters stay. -/
def Keep (e e' : RiskEngine) : Prop :=
  (∀ j, InR (acc e j).fee_credits → 0 ≤ (acc e j).fee_credits →
    (acc e' j).fee_credits = (acc e j).fee_credits) ∧ e'.params = e.params

theorem Keep.refl (e : RiskEngine) : Keep e e := ⟨fun _ _ _ => rfl, rfl⟩

theorem Keep.trans {a b c : RiskEngine} (h1 : Keep a b) (h2 : Keep b c) : Keep a c := by
  refine ⟨fun j hr hn => ?_, h2.2.trans h1.2⟩
  have e1 := h1.1 j hr hn
  rw [h2.1 j (by rw [e1]; exact hr) (by rw [e1]; exact hn), e1]

theorem keep_of_eq {e e' : RiskEngine} (h : ∀ j, (acc e' j).fee_credits = (acc e j).fee_credits)
    (hp : e'.params = e.params) : Keep e e' := ⟨fun j _ _ => h j, hp⟩

section steps
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem keep_modAcc {f : Account → Account}
    (hf : InR (acc e i).fee_credits → 0 ≤ (acc e i).fee_credits →
      (f (acc e i)).fee_credits = (acc e i).fee_credits) :
    Keep e (modAcc e i f) := by
  refine ⟨fun j hj hn => ?_, rfl⟩
  rw [acc_modAcc]
  split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf hj hn
  · rfl

theorem keep_modAcc_same {f : Account → Account} (hf : ∀ a, (f a).fee_credits = a.fee_credits) :
    Keep e (modAcc e i f) := keep_modAcc (fun _ _ => hf _)
theorem keep_set_pnl {p : Int} : Keep e (set_pnl e i p) :=
  keep_of_eq (fun _ => fee_credits_set_pnl) rfl
theorem keep_set_capital {c : Nat} : Keep e (set_capital e i c) :=
  keep_of_eq (fun _ => fee_credits_set_capital) rfl
theorem keep_creditInsurance {p : Nat} : Keep e (creditInsurance e p) := keep_of_eq (fun _ => rfl) rfl

theorem keep_pay_fee_debt : Keep e (pay_fee_debt_from_capital e i) := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · rename_i hneg _
      refine Keep.trans (Keep.trans keep_set_capital keep_creditInsurance) (keep_modAcc ?_)
      intro _ hn
      have hfc : (acc (creditInsurance (set_capital e i
          (u128_sat_sub (acc e i).capital (min (neg_i128_to_u128 (acc e i).fee_credits)
            (acc e i).capital))) (min (neg_i128_to_u128 (acc e i).fee_credits) (acc e i).capital))
          i).fee_credits = (acc e i).fee_credits := by
        rw [creditInsurance_acc, fee_credits_set_capital]
      rw [hfc] at hn
      exact absurd hneg.1 (Int.not_lt.mpr hn)
    · exact Keep.refl _
  · exact Keep.refl _

theorem fundingPayStep_keep {d : Int} (hs : fundingPayStep e i d = .ok e') : Keep e e' := by
  unfold fundingPayStep at hs
  split at hs
  · simp only [ex_bind_ok] at hs
    obtain ⟨_, _, hs⟩ := hs
    split at hs
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at hs)
    · obtain ⟨_, _, _, _, np, _, rfl⟩ := hs; exact keep_set_pnl
    · obtain ⟨_, _, np, _, rfl⟩ := hs; exact keep_set_pnl
  · simp only [ex_pure_ok] at hs; subst hs; exact Keep.refl _

theorem touch_account_keep (hs : touch_account M e i = .ok e') : Keep e e' := by
  unfold touch_account at hs
  split at hs
  · cases hs
  unfold settle_account_funding at hs
  simp only [ex_bind_ok, ex_pure_ok] at hs
  obtain ⟨_, _, e1, h1, rfl⟩ := hs
  exact (fundingPayStep_keep h1).trans (keep_modAcc_same fun _ => rfl)

theorem settle_mark_to_oracle_keep {o : Nat} (hs : settle_mark_to_oracle M e i o = .ok e') :
    Keep e e' := by
  unfold settle_mark_to_oracle at hs
  split at hs
  · cases hs
  split at hs
  · cases hs; exact keep_modAcc_same fun _ => rfl
  simp only [ex_bind_ok, ex_pure_ok, okOr_ok] at hs
  obtain ⟨_, _, np, _, rfl⟩ := hs
  exact keep_set_pnl.trans (keep_modAcc_same fun _ => rfl)

theorem update_warmup_slope_keep (hs : update_warmup_slope M e i = .ok e') : Keep e e' := by
  unfold update_warmup_slope at hs
  split at hs
  · cases hs
  · cases hs; exact keep_modAcc_same fun _ => rfl

theorem restartWarmupIf_keep {b : Bool} (hs : restartWarmupIf M e i b = .ok e') : Keep e e' := by
  unfold restartWarmupIf at hs
  split at hs
  · exact update_warmup_slope_keep hs
  · cases hs; exact Keep.refl _

/-- With no maintenance fee rate, the charge step leaves a non-negative credit balance alone:
    the charge is 0 and the debt repayment only runs on a negative balance. -/
theorem maintenanceFeeCharge_keep {now dt : Nat} (hr : e.params.maintenance_fee_per_slot = 0) :
    Keep e (maintenanceFeeCharge e i now dt).1 := by
  unfold maintenanceFeeCharge; dsimp only
  rw [hr]
  have h0 : u128_as_i128 (u128_sat_mul 0 dt) = 0 := by
    unfold u128_sat_mul satU u128_as_i128 wrapI wrapU; simp
  rw [h0]
  generalize hE : (modAcc e i fun a =>
      { a with last_fee_slot := now, fee_credits := i128_sat_sub a.fee_credits 0 }) = E
  have hk : Keep e E := by
    subst hE
    refine keep_modAcc fun h _ => ?_
    show i128_sat_sub (acc e i).fee_credits 0 = _
    unfold i128_sat_sub; rw [Int.sub_zero, satI_self h]
  split
  · rename_i hneg
    dsimp only
    refine hk.trans ((keep_set_capital.trans keep_creditInsurance).trans (keep_modAcc ?_))
    intro _ hn
    have hfc : (acc (creditInsurance (set_capital E i
        (u128_sat_sub (acc E i).capital (min (neg_i128_to_u128 (acc E i).fee_credits)
          (acc E i).capital))) (min (neg_i128_to_u128 (acc E i).fee_credits) (acc E i).capital))
        i).fee_credits = (acc E i).fee_credits := by
      rw [creditInsurance_acc, fee_credits_set_capital]
    rw [hfc] at hn
    exact absurd hneg (Int.not_lt.mpr hn)
  · exact hk

theorem settle_maintenance_fee_keep {now o paid : Nat} (hr : e.params.maintenance_fee_per_slot = 0)
    (hs : settle_maintenance_fee M e i now o = .ok (e', paid)) : Keep e e' := by
  unfold settle_maintenance_fee at hs
  split at hs
  · cases hs
  dsimp only at hs
  split at hs
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hs; rw [← hs.1]; exact Keep.refl _
  split at hs
  · cases hs
  · simp only [Except.ok.injEq] at hs
    have : e' = (maintenanceFeeCharge e i now (u64_sat_sub now (acc e i).last_fee_slot)).1 := by
      rw [hs]
    rw [this]; exact maintenanceFeeCharge_keep hr

theorem settleLossCore_keep : Keep e (settleLossCore e i) := by
  have hl : Keep e (lossPayStep e i) := by
    unfold lossPayStep; dsimp only
    split
    · exact keep_set_capital.trans keep_set_pnl
    · exact Keep.refl _
  unfold settleLossCore
  split
  · dsimp only
    split
    · exact hl.trans keep_set_pnl
    · exact hl
  · exact Keep.refl _

theorem settle_loss_only_keep (hs : settle_loss_only M e i = .ok e') : Keep e e' := by
  unfold settle_loss_only at hs
  split at hs
  · cases hs
  · cases hs; exact settleLossCore_keep

theorem warmupConvertCore_keep : Keep e (warmupConvertCore e i) := by
  unfold warmupConvertCore
  dsimp only
  split
  · refine Keep.trans ?_ (keep_modAcc_same fun _ => rfl)
    refine Keep.trans ?_ (keep_modAcc_same fun _ => rfl)
    split
    · exact (keep_set_pnl.trans keep_set_capital).trans keep_pay_fee_debt
    · exact Keep.refl _
  · exact Keep.refl _

theorem settle_warmup_to_capital_keep (hs : settle_warmup_to_capital M e i = .ok e') : Keep e e' := by
  unfold settle_warmup_to_capital at hs
  split at hs
  · cases hs
  · cases hs; exact settleLossCore_keep.trans warmupConvertCore_keep

end steps

section trade
variable {M : Nat} {e e' : RiskEngine}

theorem tradeSettle_keep {l u now o una lna : Nat} (hr : e.params.maintenance_fee_per_slot = 0)
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) : Keep e e' := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  have u6 := (touch_account_keep h1).trans <| (touch_account_keep h2).trans <|
    (settle_mark_to_oracle_keep h3).trans <| (settle_mark_to_oracle_keep h4).trans <|
    (restartWarmupIf_keep h5).trans (restartWarmupIf_keep h6)
  have u7 := settle_maintenance_fee_keep (by rw [u6.2]; exact hr) h7
  have u8 := settle_maintenance_fee_keep (by rw [u7.2, u6.2]; exact hr) h8
  exact u6.trans (u7.trans u8)

theorem tradeAfter_keep {l u una lna : Nat} {g : TradeLegs}
    (h : tradeAfter M e l u g una lna = .ok e') : Keep e e' := by
  unfold tradeAfter at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  exact (restartWarmupIf_keep h1).trans <| (restartWarmupIf_keep h2).trans <|
    (settle_loss_only_keep h3).trans <| (settle_loss_only_keep h4).trans <|
    (settle_warmup_to_capital_keep h5).trans <| (settle_warmup_to_capital_keep h6).trans <|
    (update_warmup_slope_keep h7).trans (update_warmup_slope_keep h)

end trade

end ColadaEngine.Percolator.KaniFB
