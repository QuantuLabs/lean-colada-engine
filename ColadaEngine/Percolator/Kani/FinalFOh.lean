/-
  Harness 81 (`proof_execute_trade_margin_enforcement`, `kani.rs:4036`) end to end: after a
  `NoOpMatcher` trade between flat traders with PnL 0, each side that holds a position is above
  initial margin on the committed state (`is_above_margin_bps_mtm`, `colada.rs:2924`).
-/
import ColadaEngine.Percolator.Kani.FinalFOg
import ColadaEngine.Percolator.Kani.Part1P2
import ColadaEngine.Percolator.Kani.Part3R3b

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator

/-- The fee debt an account's equity is reduced by (`colada.rs:2892`, 3228–3250): the magnitude
    of negative fee credits. -/
def feeDebt (fc : Int) : Nat := if fc < 0 then neg_i128_to_u128 fc else 0

theorem feeDebt_anti {a b : Int} (ha : I128_MIN ≤ a) (hab : a ≤ b) : feeDebt b ≤ feeDebt a := by
  unfold feeDebt
  by_cases hb : b < 0
  · have hA : a < 0 := by omega
    rw [if_pos hb, if_pos hA]
    have h1 := Kani.Part1P2.neg_i128_to_u128_of_neg (r := b) (by unfold I128_MIN at ha; omega) hb
    have h2 := Kani.Part1P2.neg_i128_to_u128_of_neg (r := a) (by unfold I128_MIN at ha; omega) hA
    omega
  · rw [if_neg hb]; exact Nat.zero_le _

theorem mark_self (pos : Int) (o : Nat) : Local.mark_pnl_for_position pos o o = .ok 0 := by
  unfold Local.mark_pnl_for_position
  split
  · rfl
  · simp [i128_sat_sub, satI, i128_checked_mul, i128_checked_div, chkI, Local.okOr]

theorem equity_mtm_zero {e : RiskEngine} {a : Account} {o : Nat} (hp : a.pnl = 0)
    (he : a.entry_price = o) :
    account_equity_mtm_at_oracle e a o =
      u128_sat_sub (u128_sat_add (u128_sat_add a.capital 0) 0) (feeDebt a.fee_credits) := by
  unfold account_equity_mtm_at_oracle
  rw [he]; rw [show Local.mark_pnl_for_position a.position_size o o = .ok 0 from mark_self _ _]
  simp [hp, Local.effective_pos_pnl, payDebt3, clamp_pos_i128, feeDebt]

theorem u128_sat_sub_mono {a b c d : Nat} (hab : a ≤ b) (hdc : d ≤ c) :
    u128_sat_sub a c ≤ u128_sat_sub b d := by
  unfold u128_sat_sub satU
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem u128_sat_add_zero (x : Nat) : u128_sat_add x 0 = min x U128_MAX := by
  unfold u128_sat_add satU U128_MAX
  have h0 : ((x : Int) + ((0 : Nat) : Int)) = x := by omega
  rw [h0]
  split
  · omega
  · split
    · omega
    · rw [Int.toNat_natCast]; omega

theorem side_le {h : Nat × Nat} {cap : Nat} {fc fc' : Int} (hd : feeDebt fc' ≤ feeDebt fc) :
    tradeSideEquity h cap 0 fc ≤
      u128_sat_sub (u128_sat_add (u128_sat_add cap 0) 0) (feeDebt fc') := by
  unfold tradeSideEquity
  have he : effPosInline h 0 = 0 := by simp [effPosInline]
  have hc0 : u128_to_i128_clamped 0 = 0 := by simp [u128_to_i128_clamped, I128_MAX]
  have hcr : 0 ≤ u128_to_i128_clamped cap ∧ u128_to_i128_clamped cap ≤ I128_MAX ∧
      u128_to_i128_clamped cap ≤ cap := by
    unfold u128_to_i128_clamped; unfold I128_MAX; split <;> omega
  have hs : ∀ x : Int, 0 ≤ x → x ≤ I128_MAX → i128_sat_add x 0 = x := by
    intro x h1 h2; unfold i128_sat_add satI; unfold I128_MAX at h2
    simp only [Int.add_zero]; split <;> (try split) <;> omega
  have hm : min (0 : Int) 0 = 0 := by decide
  simp only [he, hc0, hm]
  rw [hs _ hcr.1 hcr.2.1, hs _ hcr.1 hcr.2.1]
  apply u128_sat_sub_mono _ hd
  rw [u128_sat_add_zero, u128_sat_add_zero]
  generalize u128_to_i128_clamped cap = c at hcr
  unfold I128_MAX at hcr
  have hx : (if c > 0 then c.toNat else 0) ≤ cap ∧ (if c > 0 then c.toNat else 0) ≤ U128_MAX := by
    unfold U128_MAX
    split
    · exact ⟨Int.toNat_le.mpr hcr.2.2, Int.toNat_le.mpr (by omega)⟩
    · omega
  omega


/-! ## Fee credits stay `i128` through the settlement phase of a trade between flat traders -/

/-- Every account's fee credits are an `i128` (the Rust field type). -/
def FcOk (e : RiskEngine) : Prop :=
  ∀ j, I128_MIN ≤ (Local.acc e j).fee_credits ∧ (Local.acc e j).fee_credits ≤ I128_MAX

section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem modAcc_fcOk {f : Account → Account} (hf : ∀ a, I128_MIN ≤ a.fee_credits →
    a.fee_credits ≤ I128_MAX → I128_MIN ≤ (f a).fee_credits ∧ (f a).fee_credits ≤ I128_MAX)
    (h : FcOk e) : FcOk (Local.modAcc e i f) := by
  intro j
  rw [acc_modAcc]; split
  · rename_i hj; obtain ⟨rfl, _⟩ := hj; exact hf _ (h i).1 (h i).2
  · exact h j

theorem fc_keep {f : Account → Account} (hf : ∀ a, (f a).fee_credits = a.fee_credits) :
    ∀ a : Account, I128_MIN ≤ a.fee_credits → a.fee_credits ≤ I128_MAX →
      I128_MIN ≤ (f a).fee_credits ∧ (f a).fee_credits ≤ I128_MAX :=
  fun a h1 h2 => by rw [hf a]; exact ⟨h1, h2⟩

theorem touch_flat_fcOk (hp : (Local.acc e i).position_size = 0)
    (h : Local.touch_account M e i = .ok e') (hf : FcOk e) : FcOk e' := by
  unfold Local.touch_account at h
  split at h
  · cases h
  unfold Local.settle_account_funding at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, e1, h1, rfl⟩ := h
  unfold Local.fundingPayStep at h1
  rw [if_neg (by simp [hp])] at h1
  simp only [ex_pure_ok] at h1; subst h1
  exact modAcc_fcOk (fc_keep (fun _ => rfl)) hf

theorem mark_flat_fcOk {o : Nat} (hp : (Local.acc e i).position_size = 0)
    (h : Local.settle_mark_to_oracle M e i o = .ok e') (hf : FcOk e) : FcOk e' := by
  unfold Local.settle_mark_to_oracle at h
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h; subst h
    exact modAcc_fcOk (fc_keep (fun _ => rfl)) hf

theorem restartWarmupIf_fcOk {b : Bool} (h : Local.restartWarmupIf M e i b = .ok e')
    (hf : FcOk e) : FcOk e' := by
  unfold Local.restartWarmupIf at h
  split at h
  · unfold Local.update_warmup_slope at h
    split at h
    · cases h
    · cases h; exact modAcc_fcOk (fc_keep (fun _ => rfl)) hf
  · cases h; exact hf

theorem set_capital_fcOk {c : Nat} (h : FcOk e) : FcOk (Local.set_capital e i c) := by
  unfold Local.set_capital; dsimp only
  exact modAcc_fcOk (fc_keep (fun _ => rfl)) (fun j => h j)

theorem creditInsurance_fcOk {p : Nat} (h : FcOk e) : FcOk (Local.creditInsurance e p) :=
  fun j => h j

theorem maintenanceFeeCharge_fcOk {now dt : Nat} (hf : FcOk e) :
    FcOk (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge; dsimp only
  have h0 := modAcc_fcOk (e := e) (i := i) (f := fun a =>
      { a with last_fee_slot := now,
               fee_credits := i128_sat_sub a.fee_credits
                 (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) })
    (fun _ _ _ => ⟨satI_ge _, satI_le _⟩) hf
  split
  · dsimp only
    exact modAcc_fcOk (fun _ _ _ => ⟨satI_ge _, satI_le _⟩)
      (creditInsurance_fcOk (set_capital_fcOk h0))
  · exact h0

theorem settle_maintenance_fee_fcOk {now o paid : Nat}
    (h : Local.settle_maintenance_fee M e i now o = .ok (e', paid)) (hf : FcOk e) : FcOk e' := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hf
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have : e' = (Local.maintenanceFeeCharge e i now
        (u64_sat_sub now (Local.acc e i).last_fee_slot)).1 := by rw [h]
    rw [this]; exact maintenanceFeeCharge_fcOk hf

end

theorem tradeSettle_flat_fcOk {M : Nat} {e es : RiskEngine} {l u now o una lna : Nat}
    (hfu : (Local.acc e u).position_size = 0) (hfl : (Local.acc e l).position_size = 0)
    (h : tradeSettle M e l u now o = .ok (es, una, lna)) (hf : FcOk e) : FcOk es := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  have s1 := touch_account_samePos h1
  have s2 := touch_account_samePos h2
  have s3 := settle_mark_to_oracle_samePos h3
  have f1 := touch_flat_fcOk hfu h1 hf
  have f2 := touch_flat_fcOk (by rw [s1.pos]; exact hfl) h2 f1
  have f3 := mark_flat_fcOk (by rw [s2.pos, s1.pos]; exact hfu) h3 f2
  have f4 := mark_flat_fcOk (by rw [s3.pos, s2.pos, s1.pos]; exact hfl) h4 f3
  exact settle_maintenance_fee_fcOk h8 <| settle_maintenance_fee_fcOk h7 <|
    restartWarmupIf_fcOk h6 <| restartWarmupIf_fcOk h5 f4

end ColadaEngine.Percolator.FO
