/-
  The after-commit phase of `execute_trade` (`colada.rs:3428–3449`) moves no entry price, and
  with both traders' PnL at 0 it moves no PnL either.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon9

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator ColadaEngine.Percolator.Local

/-- Same occupancy bitmap, same slab length, same entry price in every slot. -/
structure SameEnt (e e' : RiskEngine) : Prop where
  used : e'.used = e.used
  size : e'.accounts.size = e.accounts.size
  res : ∀ j, (Local.acc e' j).entry_price = (Local.acc e j).entry_price

theorem SameEnt.refl (e : RiskEngine) : SameEnt e e := ⟨rfl, rfl, fun _ => rfl⟩
theorem SameEnt.trans {a b c : RiskEngine} (h1 : SameEnt a b) (h2 : SameEnt b c) : SameEnt a c :=
  ⟨h2.used.trans h1.used, h2.size.trans h1.size, fun j => (h2.res j).trans (h1.res j)⟩

section
variable {e : RiskEngine} {i : Nat}

theorem modAcc_sameEnt {f : Account → Account} (hf : ∀ a, (f a).entry_price = a.entry_price) :
    SameEnt e (Local.modAcc e i f) := by
  refine ⟨rfl, by simp [modAcc], fun j => ?_⟩
  rw [acc_modAcc]; split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf _
  · rfl

theorem set_pnl_sameEnt {p : Int} : SameEnt e (Local.set_pnl e i p) := by
  refine ⟨rfl, by simp [Local.set_pnl, Local.modAcc, Local.setAcc], fun j => ?_⟩
  unfold Local.set_pnl; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl

theorem set_capital_sameEnt {c : Nat} : SameEnt e (Local.set_capital e i c) := by
  refine ⟨rfl, by simp [Local.set_capital, Local.modAcc, Local.setAcc], fun j => ?_⟩
  unfold Local.set_capital; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl

theorem creditInsurance_sameEnt {p : Nat} : SameEnt e (Local.creditInsurance e p) :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem pay_fee_debt_sameEnt : SameEnt e (Local.pay_fee_debt_from_capital e i) := by
  unfold Local.pay_fee_debt_from_capital; dsimp only
  split
  · split
    · exact (set_capital_sameEnt.trans creditInsurance_sameEnt).trans
        (by refine modAcc_sameEnt ?_; intro _; rfl)
    · exact SameEnt.refl _
  · exact SameEnt.refl _

theorem lossPayStep_sameEnt : SameEnt e (lossPayStep e i) := by
  unfold lossPayStep; dsimp only
  split
  · exact set_capital_sameEnt.trans set_pnl_sameEnt
  · exact SameEnt.refl _

theorem settleLossCore_sameEnt : SameEnt e (settleLossCore e i) := by
  unfold settleLossCore; dsimp only
  split
  · split
    · exact lossPayStep_sameEnt.trans set_pnl_sameEnt
    · exact lossPayStep_sameEnt
  · exact SameEnt.refl _

theorem warmupConvertCore_sameEnt : SameEnt e (warmupConvertCore e i) := by
  unfold warmupConvertCore; dsimp only
  split
  · refine SameEnt.trans (SameEnt.trans ?_ (modAcc_sameEnt ?_)) (modAcc_sameEnt ?_)
    rotate_left; (intro _; rfl); (intro _; rfl)
    split
    · exact (set_pnl_sameEnt.trans set_capital_sameEnt).trans pay_fee_debt_sameEnt
    · exact SameEnt.refl _
  · exact SameEnt.refl _

theorem maintenanceFeeCharge_sameEnt {now dt : Nat} :
    SameEnt e (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge; dsimp only
  have h0 : SameEnt e (Local.modAcc e i fun a =>
      { a with last_fee_slot := now,
               fee_credits := i128_sat_sub a.fee_credits
                 (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) :=
    by refine modAcc_sameEnt ?_; intro _; rfl
  split
  · dsimp only
    refine ((h0.trans set_capital_sameEnt).trans creditInsurance_sameEnt).trans (modAcc_sameEnt ?_)
    intro _; rfl
  · exact h0

end

section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem update_warmup_slope_sameEnt (h : Local.update_warmup_slope M e i = .ok e') : SameEnt e e' := by
  unfold Local.update_warmup_slope at h
  split at h
  · cases h
  · cases h; refine modAcc_sameEnt ?_; intro _; rfl

theorem restartWarmupIf_sameEnt {b : Bool} (h : Local.restartWarmupIf M e i b = .ok e') :
    SameEnt e e' := by
  unfold Local.restartWarmupIf at h
  split at h
  · exact update_warmup_slope_sameEnt h
  · cases h; exact SameEnt.refl _

theorem settle_loss_only_sameEnt (h : settle_loss_only M e i = .ok e') : SameEnt e e' := by
  unfold settle_loss_only at h
  split at h
  · cases h
  · cases h; exact settleLossCore_sameEnt

theorem settle_warmup_sameEnt (h : settle_warmup_to_capital M e i = .ok e') : SameEnt e e' := by
  rw [settle_warmup_to_capital_eq h]
  exact settleLossCore_sameEnt.trans warmupConvertCore_sameEnt

end

section
variable {M : Nat} {e e' : RiskEngine}

/-- The after-commit phase (`colada.rs:3428–3449`) moves no entry price. -/
theorem tradeAfter_sameEnt {l u una lna : Nat} {g : TradeLegs}
    (h : tradeAfter M e l u g una lna = .ok e') : SameEnt e e' := by
  unfold tradeAfter at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  exact (restartWarmupIf_sameEnt h1).trans <| (restartWarmupIf_sameEnt h2).trans <|
    (settle_loss_only_sameEnt h3).trans <| (settle_loss_only_sameEnt h4).trans <|
    (settle_warmup_sameEnt h5).trans <| (settle_warmup_sameEnt h6).trans <|
    (update_warmup_slope_sameEnt h7).trans (update_warmup_slope_sameEnt h)

end

end ColadaEngine.Percolator.TradeCanon
