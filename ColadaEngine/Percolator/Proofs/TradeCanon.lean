/-
  `execute_trade` (`colada.rs:2978–3449`) never writes `reserved_pnl` and never changes the
  occupancy bitmap: every step of the trade, for every account.
-/
import ColadaEngine.Percolator.Proofs.TradeInvCrank

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator ColadaEngine.Percolator.Local

/-- Same occupancy bitmap, same slab length, same reserved PnL in every slot. -/
structure SameRes (e e' : RiskEngine) : Prop where
  used : e'.used = e.used
  size : e'.accounts.size = e.accounts.size
  res : ∀ j, (Local.acc e' j).reserved_pnl = (Local.acc e j).reserved_pnl

theorem SameRes.refl (e : RiskEngine) : SameRes e e := ⟨rfl, rfl, fun _ => rfl⟩
theorem SameRes.trans {a b c : RiskEngine} (h1 : SameRes a b) (h2 : SameRes b c) : SameRes a c :=
  ⟨h2.used.trans h1.used, h2.size.trans h1.size, fun j => (h2.res j).trans (h1.res j)⟩

section
variable {e : RiskEngine} {i : Nat}

theorem modAcc_sameRes {f : Account → Account} (hf : ∀ a, (f a).reserved_pnl = a.reserved_pnl) :
    SameRes e (Local.modAcc e i f) := by
  refine ⟨rfl, by simp [modAcc], fun j => ?_⟩
  rw [acc_modAcc]; split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf _
  · rfl

theorem set_pnl_sameRes {p : Int} : SameRes e (Local.set_pnl e i p) := by
  refine ⟨rfl, by simp [Local.set_pnl, Local.modAcc, Local.setAcc], fun j => ?_⟩
  unfold Local.set_pnl; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl

theorem set_capital_sameRes {c : Nat} : SameRes e (Local.set_capital e i c) := by
  refine ⟨rfl, by simp [Local.set_capital, Local.modAcc, Local.setAcc], fun j => ?_⟩
  unfold Local.set_capital; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl

theorem creditInsurance_sameRes {p : Nat} : SameRes e (Local.creditInsurance e p) :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem pay_fee_debt_sameRes : SameRes e (Local.pay_fee_debt_from_capital e i) := by
  unfold Local.pay_fee_debt_from_capital; dsimp only
  split
  · split
    · exact (set_capital_sameRes.trans creditInsurance_sameRes).trans
        (by refine modAcc_sameRes ?_; intro _; rfl)
    · exact SameRes.refl _
  · exact SameRes.refl _

theorem lossPayStep_sameRes : SameRes e (lossPayStep e i) := by
  unfold lossPayStep; dsimp only
  split
  · exact set_capital_sameRes.trans set_pnl_sameRes
  · exact SameRes.refl _

theorem settleLossCore_sameRes : SameRes e (settleLossCore e i) := by
  unfold settleLossCore; dsimp only
  split
  · split
    · exact lossPayStep_sameRes.trans set_pnl_sameRes
    · exact lossPayStep_sameRes
  · exact SameRes.refl _

theorem warmupConvertCore_sameRes : SameRes e (warmupConvertCore e i) := by
  unfold warmupConvertCore; dsimp only
  split
  · refine SameRes.trans (SameRes.trans ?_ (modAcc_sameRes ?_)) (modAcc_sameRes ?_)
    rotate_left; (intro _; rfl); (intro _; rfl)
    split
    · exact (set_pnl_sameRes.trans set_capital_sameRes).trans pay_fee_debt_sameRes
    · exact SameRes.refl _
  · exact SameRes.refl _

theorem maintenanceFeeCharge_sameRes {now dt : Nat} :
    SameRes e (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge; dsimp only
  have h0 : SameRes e (Local.modAcc e i fun a =>
      { a with last_fee_slot := now,
               fee_credits := i128_sat_sub a.fee_credits
                 (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) :=
    by refine modAcc_sameRes ?_; intro _; rfl
  split
  · dsimp only
    refine ((h0.trans set_capital_sameRes).trans creditInsurance_sameRes).trans (modAcc_sameRes ?_)
    intro _; rfl
  · exact h0

end

section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem update_warmup_slope_sameRes (h : Local.update_warmup_slope M e i = .ok e') : SameRes e e' := by
  unfold Local.update_warmup_slope at h
  split at h
  · cases h
  · cases h; refine modAcc_sameRes ?_; intro _; rfl

theorem restartWarmupIf_sameRes {b : Bool} (h : Local.restartWarmupIf M e i b = .ok e') :
    SameRes e e' := by
  unfold Local.restartWarmupIf at h
  split at h
  · exact update_warmup_slope_sameRes h
  · cases h; exact SameRes.refl _

theorem settle_loss_only_sameRes (h : settle_loss_only M e i = .ok e') : SameRes e e' := by
  unfold settle_loss_only at h
  split at h
  · cases h
  · cases h; exact settleLossCore_sameRes

theorem settle_warmup_sameRes (h : settle_warmup_to_capital M e i = .ok e') : SameRes e e' := by
  rw [settle_warmup_to_capital_eq h]
  exact settleLossCore_sameRes.trans warmupConvertCore_sameRes

theorem fundingPayStep_sameRes {d : Int} (h : Local.fundingPayStep e i d = .ok e') : SameRes e e' := by
  unfold Local.fundingPayStep at h
  split at h
  · simp only [ex_bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at h)
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact set_pnl_sameRes
    · obtain ⟨_, _, _, _, rfl⟩ := h; exact set_pnl_sameRes
  · simp only [ex_pure_ok] at h; subst h; exact SameRes.refl _

theorem touch_account_sameRes (h : Local.touch_account M e i = .ok e') : SameRes e e' := by
  unfold Local.touch_account at h
  split at h
  · cases h
  · unfold Local.settle_account_funding at h
    simp only [ex_bind_ok, ex_pure_ok] at h
    obtain ⟨_, _, e1, h1, rfl⟩ := h
    exact (fundingPayStep_sameRes h1).trans (by refine modAcc_sameRes ?_; intro _; rfl)

theorem settle_mark_sameRes {o : Nat} (h : Local.settle_mark_to_oracle M e i o = .ok e') :
    SameRes e e' := by
  unfold Local.settle_mark_to_oracle at h
  split at h
  · cases h
  split at h
  · cases h; refine modAcc_sameRes ?_; intro _; rfl
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact set_pnl_sameRes.trans (by refine modAcc_sameRes ?_; intro _; rfl)

theorem settle_maintenance_fee_sameRes {now o paid : Nat}
    (h : Local.settle_maintenance_fee M e i now o = .ok (e', paid)) : SameRes e e' := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact SameRes.refl _
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have : e' = (Local.maintenanceFeeCharge e i now (u64_sat_sub now (Local.acc e i).last_fee_slot)).1 := by
      rw [h]
    rw [this]; exact maintenanceFeeCharge_sameRes

end

section
variable {M : Nat} {e e' : RiskEngine}

/-- The settlement phase (`colada.rs:3079–3122`) writes no reserve and frees no slot. -/
theorem tradeSettle_sameRes {l u now o una lna : Nat}
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) : SameRes e e' := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  exact (touch_account_sameRes h1).trans <| (touch_account_sameRes h2).trans <|
    (settle_mark_sameRes h3).trans <| (settle_mark_sameRes h4).trans <|
    (restartWarmupIf_sameRes h5).trans <| (restartWarmupIf_sameRes h6).trans <|
    (settle_maintenance_fee_sameRes h7).trans (settle_maintenance_fee_sameRes h8)

/-- The after-commit phase (`colada.rs:3428–3449`) writes no reserve and frees no slot. -/
theorem tradeAfter_sameRes {l u una lna : Nat} {g : TradeLegs}
    (h : tradeAfter M e l u g una lna = .ok e') : SameRes e e' := by
  unfold tradeAfter at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  exact (restartWarmupIf_sameRes h1).trans <| (restartWarmupIf_sameRes h2).trans <|
    (settle_loss_only_sameRes h3).trans <| (settle_loss_only_sameRes h4).trans <|
    (settle_warmup_sameRes h5).trans <| (settle_warmup_sameRes h6).trans <|
    (update_warmup_slope_sameRes h7).trans (update_warmup_slope_sameRes h)

/-- The commit (`colada.rs:3350–3416`) writes no reserve and frees no slot. -/
theorem tradeCommit_sameRes {l u o fee : Nat} {ou ol : Int} {g : TradeLegs}
    (h : tradeCommit e l u o fee ou ol g = .ok e') : SameRes e e' := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  refine ⟨rfl, by simp, fun j => ?_⟩
  show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) j).reserved_pnl = _
  rw [acc_setAcc, acc_setAcc]
  split
  · rename_i hj; obtain ⟨rfl, _⟩ := hj; rfl
  · split
    · rename_i hj; obtain ⟨rfl, _⟩ := hj; rfl
    · rfl

end

end ColadaEngine.Percolator.TradeCanon
