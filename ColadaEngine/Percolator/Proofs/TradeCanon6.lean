/-
  `NoSat` (`TradeInv.NoSat`) for a fill at the oracle price between two traders with no position:
  the settlement phase writes no PnL and the fill books none, so the only room needed is on the
  input's positive-PnL total.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon5
import ColadaEngine.Percolator.Kani.Part3R2

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

/-- Same positive-PnL total, same PnL in every slot. -/
structure SamePnl (e e' : RiskEngine) : Prop where
  ppt : e'.pnl_pos_tot = e.pnl_pos_tot
  pnl : ∀ j, (Local.acc e' j).pnl = (Local.acc e j).pnl

theorem SamePnl.refl (e : RiskEngine) : SamePnl e e := ⟨rfl, fun _ => rfl⟩
theorem SamePnl.trans {a b c : RiskEngine} (h1 : SamePnl a b) (h2 : SamePnl b c) : SamePnl a c :=
  ⟨h2.ppt.trans h1.ppt, fun j => (h2.pnl j).trans (h1.pnl j)⟩

section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem modAcc_samePnl {f : Account → Account} (hf : ∀ a, (f a).pnl = a.pnl) :
    SamePnl e (Local.modAcc e i f) := ⟨rfl, fun _ => Kani.pnl_modAcc hf⟩

theorem set_capital_samePnl {c : Nat} : SamePnl e (Local.set_capital e i c) :=
  ⟨set_capital_pnl_pos_tot, fun _ => set_capital_pnl⟩

theorem creditInsurance_samePnl {p : Nat} : SamePnl e (Local.creditInsurance e p) :=
  ⟨rfl, fun _ => rfl⟩

theorem maintenanceFeeCharge_samePnl {now dt : Nat} :
    SamePnl e (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge; dsimp only
  have h0 : SamePnl e (Local.modAcc e i fun a =>
      { a with last_fee_slot := now,
               fee_credits := i128_sat_sub a.fee_credits
                 (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) := by
    refine modAcc_samePnl ?_; intro _; rfl
  split
  · dsimp only
    refine ((h0.trans set_capital_samePnl).trans creditInsurance_samePnl).trans (modAcc_samePnl ?_)
    intro _; rfl
  · exact h0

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
    have : e' = (Local.maintenanceFeeCharge e i now
        (u64_sat_sub now (Local.acc e i).last_fee_slot)).1 := by rw [h]
    rw [this]; exact maintenanceFeeCharge_samePnl

theorem restartWarmupIf_samePnl {b : Bool} (h : Local.restartWarmupIf M e i b = .ok e') :
    SamePnl e e' := by
  unfold Local.restartWarmupIf at h
  split at h
  · unfold Local.update_warmup_slope at h
    split at h
    · cases h
    · cases h; refine modAcc_samePnl ?_; intro _; rfl
  · cases h; exact SamePnl.refl _

/-- Funding settlement of a flat account (`colada.rs:2486`: no payment without a position) writes
    no PnL. -/
theorem touch_account_flat (hp : (Local.acc e i).position_size = 0)
    (h : Local.touch_account M e i = .ok e') : SamePnl e e' := by
  unfold Local.touch_account at h
  split at h
  · cases h
  unfold Local.settle_account_funding at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, e1, h1, rfl⟩ := h
  unfold Local.fundingPayStep at h1
  rw [if_neg (by simp [hp])] at h1
  simp only [ex_pure_ok] at h1; subst h1
  refine modAcc_samePnl ?_; intro _; rfl

/-- The mark of a flat account (`colada.rs:2547`) only moves its entry price. -/
theorem settle_mark_flat {o : Nat} (hp : (Local.acc e i).position_size = 0)
    (h : Local.settle_mark_to_oracle M e i o = .ok e') : SamePnl e e' := by
  unfold Local.settle_mark_to_oracle at h
  split at h
  · cases h
  first
  | (cases h; refine modAcc_samePnl ?_; intro _; rfl)
  | (rw [if_pos hp] at h; cases h; refine modAcc_samePnl ?_; intro _; rfl)

end

/-- The settlement phase of a trade between two flat traders (`colada.rs:3079–3122`) writes no
    PnL: no funding, no mark, and the maintenance fee and warmup restart touch capital, fee
    credits and slopes only. -/
theorem tradeSettle_flat {M : Nat} {e es : RiskEngine} {l u now o una lna : Nat}
    (hu0 : (Local.acc e u).position_size = 0) (hl0 : (Local.acc e l).position_size = 0)
    (h : tradeSettle M e l u now o = .ok (es, una, lna)) : SamePnl e es := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  have p1 := touch_account_samePos h1
  have p2 := touch_account_samePos h2
  have p3 := settle_mark_to_oracle_samePos h3
  exact (touch_account_flat hu0 h1).trans <|
    (touch_account_flat (by rw [p1.pos]; exact hl0) h2).trans <|
    (settle_mark_flat (by rw [p2.pos, p1.pos]; exact hu0) h3).trans <|
    (settle_mark_flat (by rw [p3.pos, p2.pos, p1.pos]; exact hl0) h4).trans <|
    (restartWarmupIf_samePnl h5).trans <| (restartWarmupIf_samePnl h6).trans <|
    (settle_maintenance_fee_samePnl h7).trans (settle_maintenance_fee_samePnl h8)

/-- **`NoSat` for an opening fill at the oracle price.** When both traders are flat and the
    matcher fills at the oracle price (`NoOpMatcher`, `colada.rs:633`), no `u128` sum of the trade
    saturates as soon as the input's positive-PnL total plus the two traders' positive PnL is below
    `2^127` and the open interest has room for two maximal positions. Both bounds are on the
    input. -/
theorem noSat_flat_at_oracle {M : Nat} {e : RiskEngine} {l u now o : Nat} {x : Int}
    (hu0 : (Local.acc e u).position_size = 0) (hl0 : (Local.acc e l).position_size = 0)
    (hroom : e.pnl_pos_tot + clamp_pos_i128 (Local.acc e u).pnl +
      clamp_pos_i128 (Local.acc e l).pnl < 2 ^ 127)
    (hoi : e.total_open_interest + 2 * MAX_POSITION_ABS ≤ U128_MAX) :
    TradeInv.NoSat M e l u now o o x := by
  refine ⟨hoi, fun e1 e2 e3 h1 h2 h3 => ?_, fun es una lna fee g hs hg => ?_⟩
  · have s1 := touch_account_flat hu0 h1
    have s2 := touch_account_flat (by rw [(touch_account_samePos h1).pos]; exact hl0) h2
    have s3 := settle_mark_flat
      (by rw [(touch_account_samePos h2).pos, (touch_account_samePos h1).pos]; exact hu0) h3
    refine ⟨by omega, by rw [s1.ppt]; omega, by rw [s2.ppt, s1.ppt]; omega,
      by rw [s3.ppt, s2.ppt, s1.ppt]; omega⟩
  · have s := tradeSettle_flat hu0 hl0 hs
    obtain ⟨gu, gl, _⟩ := Kani.tradeLegs_pnl hg
    rw [Kani.trade_pnl_at_oracle] at gu gl
    rw [gu, gl, s.ppt, s.pnl u, s.pnl l]
    simp only [Int.add_zero, Int.sub_zero]
    exact hroom

end ColadaEngine.Percolator.TradeCanon
