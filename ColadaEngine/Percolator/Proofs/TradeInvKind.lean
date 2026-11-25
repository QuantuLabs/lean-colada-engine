/-
  `execute_trade` settlement phase (`colada.rs:3079–3122`): no step rewrites an account's kind,
  so the LP and the user keep the kinds checked at `colada.rs:3011–3016` until the commit.
-/
import ColadaEngine.Percolator.Proofs.TradeInvSettle

namespace ColadaEngine.Percolator.TradeInv
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani

/-- The occupancy bitmap and every slot's account kind are unchanged. -/
def SameKind (e e' : RiskEngine) : Prop :=
  e'.used = e.used ∧ ∀ j, (Local.acc e' j).kind = (Local.acc e j).kind

theorem SameKind.refl (e : RiskEngine) : SameKind e e := ⟨rfl, fun _ => rfl⟩
theorem SameKind.trans {a b c : RiskEngine} (h1 : SameKind a b) (h2 : SameKind b c) :
    SameKind a c := ⟨h2.1.trans h1.1, fun j => (h2.2 j).trans (h1.2 j)⟩

section
variable {e : RiskEngine} {i : Nat}

theorem sk_modAcc {f : Account → Account} (hf : ∀ a, (f a).kind = a.kind) :
    SameKind e (Local.modAcc e i f) := by
  refine ⟨rfl, fun j => ?_⟩; rw [acc_modAcc]; split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf _
  · rfl

theorem sk_set_pnl {p : Int} : SameKind e (Local.set_pnl e i p) := by
  refine ⟨rfl, fun j => ?_⟩
  unfold Local.set_pnl; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl

theorem sk_set_capital {c : Nat} : SameKind e (Local.set_capital e i c) := by
  refine ⟨rfl, fun j => ?_⟩
  unfold Local.set_capital; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl

theorem sk_creditInsurance {p : Nat} : SameKind e (Local.creditInsurance e p) :=
  ⟨rfl, fun _ => rfl⟩

end

section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem sk_fundingPayStep {d : Int} (h : Local.fundingPayStep e i d = .ok e') : SameKind e e' := by
  rcases fundingPayStep_shape h with rfl | ⟨np, _, rfl⟩
  · exact SameKind.refl _
  · exact sk_set_pnl

theorem sk_touch_account (h : Local.touch_account M e i = .ok e') : SameKind e e' := by
  unfold Local.touch_account at h
  split at h
  · cases h
  unfold Local.settle_account_funding at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, e1, h1, rfl⟩ := h
  exact (sk_fundingPayStep h1).trans (sk_modAcc fun _ => rfl)

theorem sk_settle_mark {o : Nat} (h : Local.settle_mark_to_oracle M e i o = .ok e') :
    SameKind e e' := by
  unfold Local.settle_mark_to_oracle at h
  split at h
  · cases h
  split at h
  · cases h; exact sk_modAcc fun _ => rfl
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact sk_set_pnl.trans (sk_modAcc fun _ => rfl)

theorem sk_restartWarmupIf {b : Bool} (h : Local.restartWarmupIf M e i b = .ok e') :
    SameKind e e' := by
  unfold Local.restartWarmupIf at h
  split at h
  · unfold Local.update_warmup_slope at h
    split at h
    · cases h
    · cases h; exact sk_modAcc fun _ => rfl
  · cases h; exact SameKind.refl _

theorem sk_maintenanceFeeCharge {now dt : Nat} :
    SameKind e (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge; dsimp only
  have h0 : SameKind e (Local.modAcc e i fun a =>
      { a with
        last_fee_slot := now
        fee_credits := i128_sat_sub a.fee_credits
          (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) :=
    sk_modAcc fun _ => rfl
  split
  · dsimp only
    exact ((h0.trans sk_set_capital).trans sk_creditInsurance).trans (sk_modAcc fun _ => rfl)
  · exact h0

theorem sk_settle_maintenance_fee {now o paid : Nat}
    (h : Local.settle_maintenance_fee M e i now o = .ok (e', paid)) : SameKind e e' := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact SameKind.refl _
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have : e' = (Local.maintenanceFeeCharge e i now
        (u64_sat_sub now (Local.acc e i).last_fee_slot)).1 := by rw [h]
    rw [this]; exact sk_maintenanceFeeCharge

/-- The settlement phase of a trade keeps every account's kind. -/
theorem tradeSettle_sameKind {l u now o una lna : Nat}
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) : SameKind e e' := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  exact (sk_touch_account h1).trans <| (sk_touch_account h2).trans <|
    (sk_settle_mark h3).trans <| (sk_settle_mark h4).trans <|
    (sk_restartWarmupIf h5).trans <| (sk_restartWarmupIf h6).trans <|
    (sk_settle_maintenance_fee h7).trans (sk_settle_maintenance_fee h8)

end

end ColadaEngine.Percolator.TradeInv
