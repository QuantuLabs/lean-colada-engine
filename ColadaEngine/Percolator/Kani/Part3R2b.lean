/-
  Kani harnesses 100 and 102 (no PnL teleport across LPs): a trade between a user and one LP
  leaves every other account exactly as it was, on the trading model (`Percolator/Trading.lean`).
-/
import ColadaEngine.Percolator.Kani.Part3R2

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator ColadaEngine.Percolator.Local

/-- Account `j` is identical in `e` and `e'`. -/
def Keeps (j : Nat) (e e' : RiskEngine) : Prop := acc e' j = acc e j

theorem Keeps.refl (j : Nat) (e : RiskEngine) : Keeps j e e := rfl
theorem Keeps.trans {j : Nat} {a b c : RiskEngine} (h1 : Keeps j a b) (h2 : Keeps j b c) :
    Keeps j a c := by unfold Keeps at *; rw [h2, h1]

section
variable {e : RiskEngine} {i j : Nat}

theorem modAcc_keeps {f : Account → Account} (hij : i ≠ j) : Keeps j e (modAcc e i f) := by
  unfold Keeps; rw [acc_modAcc]; split
  · rename_i h; exact absurd h.1 hij
  · rfl

theorem set_pnl_keeps {p : Int} (hij : i ≠ j) : Keeps j e (set_pnl e i p) := by
  unfold set_pnl; dsimp only
  exact modAcc_keeps (e := { e with pnl_pos_tot := _ }) hij

theorem set_capital_keeps {c : Nat} (hij : i ≠ j) : Keeps j e (set_capital e i c) := by
  unfold set_capital; dsimp only
  exact modAcc_keeps (e := { e with c_tot := _ }) hij

theorem creditInsurance_keeps {p : Nat} : Keeps j e (creditInsurance e p) := rfl

theorem pay_fee_debt_keeps (hij : i ≠ j) : Keeps j e (pay_fee_debt_from_capital e i) := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · exact ((set_capital_keeps hij).trans creditInsurance_keeps).trans (modAcc_keeps hij)
    · exact Keeps.refl _ _
  · exact Keeps.refl _ _

theorem lossPayStep_keeps (hij : i ≠ j) : Keeps j e (lossPayStep e i) := by
  unfold lossPayStep; dsimp only
  split
  · exact (set_capital_keeps hij).trans (set_pnl_keeps hij)
  · exact Keeps.refl _ _

theorem settleLossCore_keeps (hij : i ≠ j) : Keeps j e (settleLossCore e i) := by
  unfold settleLossCore; dsimp only
  split
  · split
    · exact (lossPayStep_keeps hij).trans (set_pnl_keeps hij)
    · exact lossPayStep_keeps hij
  · exact Keeps.refl _ _

theorem warmupConvertCore_keeps (hij : i ≠ j) : Keeps j e (warmupConvertCore e i) := by
  unfold warmupConvertCore; dsimp only
  split
  · refine Keeps.trans (Keeps.trans ?_ (modAcc_keeps hij)) (modAcc_keeps hij)
    split
    · exact ((set_pnl_keeps hij).trans (set_capital_keeps hij)).trans (pay_fee_debt_keeps hij)
    · exact Keeps.refl _ _
  · exact Keeps.refl _ _

end

section
variable {M : Nat} {e e' : RiskEngine} {i j : Nat}

theorem update_warmup_slope_keeps (hij : i ≠ j) (h : update_warmup_slope M e i = .ok e') :
    Keeps j e e' := by
  unfold update_warmup_slope at h
  split at h
  · cases h
  · cases h; exact modAcc_keeps hij

theorem settle_loss_only_keeps (hij : i ≠ j) (h : settle_loss_only M e i = .ok e') :
    Keeps j e e' := by
  unfold settle_loss_only at h
  split at h
  · cases h
  · cases h; exact settleLossCore_keeps hij

theorem settle_warmup_to_capital_keeps (hij : i ≠ j) (h : settle_warmup_to_capital M e i = .ok e') :
    Keeps j e e' := by
  rw [settle_warmup_to_capital_eq h]
  exact (settleLossCore_keeps hij).trans (warmupConvertCore_keeps hij)

theorem fundingPayStep_keeps {d : Int} (hij : i ≠ j) (h : fundingPayStep e i d = .ok e') :
    Keeps j e e' := by
  unfold fundingPayStep at h
  split at h
  · simp only [ex_bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at h)
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact set_pnl_keeps hij
    · obtain ⟨_, _, _, _, rfl⟩ := h; exact set_pnl_keeps hij
  · simp only [ex_pure_ok] at h; subst h; exact Keeps.refl _ _

theorem settle_account_funding_keeps (hij : i ≠ j) (h : settle_account_funding e i = .ok e') :
    Keeps j e e' := by
  unfold settle_account_funding at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, e1, h1, rfl⟩ := h
  exact (fundingPayStep_keeps hij h1).trans (modAcc_keeps hij)

theorem settle_mark_to_oracle_keeps {o : Nat} (hij : i ≠ j)
    (h : settle_mark_to_oracle M e i o = .ok e') : Keeps j e e' := by
  unfold settle_mark_to_oracle at h
  split at h
  · cases h
  split at h
  · cases h; exact modAcc_keeps hij
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact (set_pnl_keeps hij).trans (modAcc_keeps hij)

theorem touch_account_keeps (hij : i ≠ j) (h : touch_account M e i = .ok e') : Keeps j e e' := by
  unfold touch_account at h
  split at h
  · cases h
  · exact settle_account_funding_keeps hij h

theorem maintenanceFeeCharge_keeps {now dt : Nat} (hij : i ≠ j) :
    Keeps j e (maintenanceFeeCharge e i now dt).1 := by
  unfold maintenanceFeeCharge; dsimp only
  split
  · dsimp only
    exact (((modAcc_keeps hij).trans (set_capital_keeps hij)).trans creditInsurance_keeps).trans
      (modAcc_keeps hij)
  · exact modAcc_keeps hij

theorem settle_maintenance_fee_keeps {now o paid : Nat} (hij : i ≠ j)
    (h : settle_maintenance_fee M e i now o = .ok (e', paid)) : Keeps j e e' := by
  unfold settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact Keeps.refl _ _
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have : e' = (maintenanceFeeCharge e i now (u64_sat_sub now (acc e i).last_fee_slot)).1 := by
      rw [h]
    rw [this]; exact maintenanceFeeCharge_keeps hij

theorem restartWarmupIf_keeps {b : Bool} (hij : i ≠ j) (h : restartWarmupIf M e i b = .ok e') :
    Keeps j e e' := by
  unfold restartWarmupIf at h
  split at h
  · exact update_warmup_slope_keeps hij h
  · cases h; exact Keeps.refl _ _

end

section
variable {M : Nat} {e e' : RiskEngine} {j : Nat}

theorem tradeSettle_keeps {l u now o una lna : Nat} (hu : u ≠ j) (hl : l ≠ j)
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) : Keeps j e e' := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  exact (touch_account_keeps hu h1).trans <| (touch_account_keeps hl h2).trans <|
    (settle_mark_to_oracle_keeps hu h3).trans <| (settle_mark_to_oracle_keeps hl h4).trans <|
    (restartWarmupIf_keeps hu h5).trans <| (restartWarmupIf_keeps hl h6).trans <|
    (settle_maintenance_fee_keeps hu h7).trans (settle_maintenance_fee_keeps hl h8)

theorem tradeAfter_keeps {l u una lna : Nat} {g : TradeLegs} (hu : u ≠ j) (hl : l ≠ j)
    (h : tradeAfter M e l u g una lna = .ok e') : Keeps j e e' := by
  unfold tradeAfter at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  exact (restartWarmupIf_keeps hu h1).trans <| (restartWarmupIf_keeps hl h2).trans <|
    (settle_loss_only_keeps hu h3).trans <| (settle_loss_only_keeps hl h4).trans <|
    (settle_warmup_to_capital_keeps hu h5).trans <| (settle_warmup_to_capital_keeps hl h6).trans <|
    (update_warmup_slope_keeps hu h7).trans (update_warmup_slope_keeps hl h)

/-- **Harnesses 100 and 102 (no PnL teleport across LPs), for every engine and every value.**
    A successful `execute_trade` between `user` and `lp` (fill or no-fill, any matcher) leaves
    every other account — in particular any other LP, such as the LP the position was opened
    with — exactly as it was: its capital, PnL, position, entry price, reserved PnL, fee credits
    and warmup state cannot move. Closing a position against a different LP therefore cannot
    take value from, or hand value to, the LP it was opened with.
    Hypothesis `hM`: part of `RiskEngine.WF` (the slab has exactly `M` slots). -/
theorem execute_trade_keeps_others {matcher : MatchingEngine} {l u now o : Nat} {size : Int}
    (hM : e.accounts.size = M) (hu : u ≠ j) (hl : l ≠ j)
    (h : execute_trade M matcher e l u now o size = .ok e') : acc e' j = acc e j := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, _, b, _, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  obtain ⟨hlM, huM, hul, _⟩ := tradeChecks_ok hc
  cases b with
  | false => simp only [Bool.not_false, ite_true] at h; cases h; rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    unfold tradeFill at h
    simp only [ex_bind_ok] at h
    obtain ⟨⟨e2, una, lna⟩, h2, fee, _, g, hg, _, _, e3, h3, h4⟩ := h
    have s2 := tradeSettle_samePos h2
    have hu' : u < e2.accounts.size := by rw [s2.size]; exact hM ▸ huM
    have hl' : l < e2.accounts.size := by rw [s2.size]; exact hM ▸ hlM
    have k3 : Keeps j e2 e3 := (tradeCommit_pnl hul hu' hl' h3).2.2 j (Ne.symm hu) (Ne.symm hl)
    exact ((tradeSettle_keeps hu hl h2).trans k3).trans (tradeAfter_keeps hu hl h4)

end

end ColadaEngine.Percolator.Kani
