/-
  The `NoSat` hypothesis of the trade theorems for a fill at the oracle price between two flat
  traders (the first trade of harnesses 80, 81, 125, 126, 145–147): the settlement phase writes
  no PnL, so `pnl_pos_tot` and every PnL reach the fill unchanged, and the fill books no PnL.
-/
import ColadaEngine.Percolator.Kani.FinalFO
import ColadaEngine.Percolator.Kani.Part3R2

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator

/-- Same positive-PnL total and the same PnL in every slot. -/
def SamePnl (e e' : RiskEngine) : Prop :=
  e'.pnl_pos_tot = e.pnl_pos_tot ∧ ∀ j, (Local.acc e' j).pnl = (Local.acc e j).pnl

theorem SamePnl.refl (e : RiskEngine) : SamePnl e e := ⟨rfl, fun _ => rfl⟩
theorem SamePnl.trans {a b c : RiskEngine} (h1 : SamePnl a b) (h2 : SamePnl b c) : SamePnl a c :=
  ⟨h2.1.trans h1.1, fun j => (h2.2 j).trans (h1.2 j)⟩

section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem modAcc_samePnl {f : Account → Account} (hf : ∀ a, (f a).pnl = a.pnl) :
    SamePnl e (Local.modAcc e i f) := by
  refine ⟨rfl, fun j => ?_⟩
  rw [acc_modAcc]; split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf _
  · rfl

theorem set_capital_samePnl {c : Nat} : SamePnl e (Local.set_capital e i c) := by
  refine ⟨rfl, fun j => ?_⟩
  unfold Local.set_capital; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl

theorem creditInsurance_samePnl {p : Nat} : SamePnl e (Local.creditInsurance e p) :=
  ⟨rfl, fun _ => rfl⟩

/-- `colada.rs:2523`: the funding settlement of a flat account writes no PnL. -/
theorem touch_flat (hp : (Local.acc e i).position_size = 0) (h : Local.touch_account M e i = .ok e') :
    SamePnl e e' := by
  unfold Local.touch_account at h
  split at h
  · cases h
  unfold Local.settle_account_funding at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, e1, h1, rfl⟩ := h
  unfold Local.fundingPayStep at h1
  rw [if_neg (by simp [hp])] at h1
  simp only [ex_pure_ok] at h1; subst h1
  exact modAcc_samePnl (fun _ => rfl)

/-- `colada.rs:2539`: the mark settlement of a flat account writes no PnL. -/
theorem mark_flat {o : Nat} (hp : (Local.acc e i).position_size = 0)
    (h : Local.settle_mark_to_oracle M e i o = .ok e') : SamePnl e e' := by
  unfold Local.settle_mark_to_oracle at h
  split at h
  · cases h
  · simp only [hp, ite_true, Except.ok.injEq] at h; subst h
    exact modAcc_samePnl (fun _ => rfl)

theorem update_warmup_slope_samePnl (h : Local.update_warmup_slope M e i = .ok e') : SamePnl e e' := by
  unfold Local.update_warmup_slope at h
  split at h
  · cases h
  · cases h; exact modAcc_samePnl (fun _ => rfl)

theorem restartWarmupIf_samePnl {b : Bool} (h : Local.restartWarmupIf M e i b = .ok e') :
    SamePnl e e' := by
  unfold Local.restartWarmupIf at h
  split at h
  · exact update_warmup_slope_samePnl h
  · cases h; exact SamePnl.refl _

theorem maintenanceFeeCharge_samePnl {now dt : Nat} :
    SamePnl e (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge; dsimp only
  have h0 : SamePnl e (Local.modAcc e i fun a =>
      { a with last_fee_slot := now,
               fee_credits := i128_sat_sub a.fee_credits
                 (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) :=
    modAcc_samePnl (fun _ => rfl)
  split
  · dsimp only
    exact ((h0.trans set_capital_samePnl).trans creditInsurance_samePnl).trans
      (modAcc_samePnl (fun _ => rfl))
  · exact h0

/-- `colada.rs:1190`: the maintenance fee is paid from capital, never from PnL. -/
theorem settle_maintenance_fee_samePnl {now o paid : Nat}
    (h : Local.settle_maintenance_fee M e i now o = .ok (e', paid)) : SamePnl e e' := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact SamePnl.refl _
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have : e' = (Local.maintenanceFeeCharge e i now (u64_sat_sub now (Local.acc e i).last_fee_slot)).1 := by
      rw [h]
    rw [this]; exact maintenanceFeeCharge_samePnl

end

/-- **The settlement phase of a trade between flat traders writes no PnL**
    (`colada.rs:3079–3122`): funding and mark of a zero position book nothing, the warmup
    restart and the maintenance fee never touch PnL, so `pnl_pos_tot` and every account's PnL
    reach the fill unchanged. -/
theorem tradeSettle_flat {M : Nat} {e es : RiskEngine} {l u now o una lna : Nat}
    (hfu : (Local.acc e u).position_size = 0) (hfl : (Local.acc e l).position_size = 0)
    (h : tradeSettle M e l u now o = .ok (es, una, lna)) : SamePnl e es := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  have s1 := touch_account_samePos h1
  have s2 := touch_account_samePos h2
  have s3 := settle_mark_to_oracle_samePos h3
  have q1 := touch_flat hfu h1
  have q2 := touch_flat (by rw [s1.pos]; exact hfl) h2
  have q3 := mark_flat (by rw [s2.pos, s1.pos]; exact hfu) h3
  have q4 := mark_flat (by rw [s3.pos, s2.pos, s1.pos]; exact hfl) h4
  exact q1.trans <| q2.trans <| q3.trans <| q4.trans <| (restartWarmupIf_samePnl h5).trans <|
    (restartWarmupIf_samePnl h6).trans <|
    (settle_maintenance_fee_samePnl h7).trans (settle_maintenance_fee_samePnl h8)

end ColadaEngine.Percolator.FO
