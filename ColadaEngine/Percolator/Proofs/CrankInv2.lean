/-
  The liquidation fee (`charge_liquidation_fee_delta`, colada.rs:2011) keeps Kani's
  `canonical_inv` (`CanonInv`) for every state: a step of `liquidate_at_oracle` (harness 86).
-/
import ColadaEngine.Percolator.Proofs.CrankInv

namespace ColadaEngine.Percolator.FM
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.FS

theorem u128_sat_add_le (a b : Nat) : u128_sat_add a b ≤ a + b := by
  unfold u128_sat_add satU
  split <;> (try split) <;> omega

/-- Moving `pay` (at most the account's capital) from a used account's capital into the
    insurance fund keeps the whole canonical invariant: `c_tot` drops by exactly `pay`, the
    insurance fund rises by at most `pay` (`saturating_add`), so `c_tot + insurance ≤ vault` still
    holds, and no aggregate, list, cursor or per-account clause moves. No saturation hypothesis:
    a saturated insurance balance only widens the gap. -/
theorem capital_to_insurance_canon {M : Nat} {e : RiskEngine} {idx pay : Nat}
    (hinv : CanonInv M e) (hu : is_used M e idx = true) (hp : pay ≤ (acct e idx).capital) :
    CanonInv M
      (let e1 := set_capital e idx (u128_sat_sub (acct e idx).capital pay)
       { e1 with insurance_fund :=
          { balance := u128_sat_add e1.insurance_fund.balance pay,
            fee_revenue := u128_sat_add e1.insurance_fund.fee_revenue pay } }) := by
  obtain ⟨⟨ha, hc, hf, hs, hus, hnf, hvm⟩, hb, hpa⟩ := hinv
  have hsz : idx < e.accounts.size := hs ▸ is_used_lt hu
  have hle : (acct e idx).capital ≤ e.c_tot := cap_le_c_tot ha hu
  have hct : e.c_tot ≤ U128_MAX := by unfold Conservation at hc; omega
  have hcap : (acct e idx).capital ≤ U128_MAX := Nat.le_trans hle hct
  have hnew : u128_sat_sub (acct e idx).capital pay = (acct e idx).capital - pay :=
    u128_sat_sub_eq hcap
  have ha1 : AggregatesExact M (set_capital e idx (u128_sat_sub (acct e idx).capital pay)) :=
    set_capital_aggregates hsz hu ha hct (fun h => by rw [hnew] at h ⊢; omega)
  have hct1 : (set_capital e idx (u128_sat_sub (acct e idx).capital pay)).c_tot = e.c_tot - pay := by
    unfold set_capital
    dsimp only
    rw [hnew]
    by_cases h0 : (acct e idx).capital - pay ≥ (acct e idx).capital
    · have hp0 : pay = 0 := by omega
      rw [ite_eq_left h0, hp0, Nat.sub_zero, Nat.sub_self, u128_sat_add_eq (by omega)]
      simp [setAcct]
    · rw [ite_eq_right h0, u128_sat_sub_eq hct]
      simp only [setAcct]
      omega
  refine ⟨⟨ha1, ?_, ?_, ?_, ?_, ?_, ?_⟩, hb, set_capital_PAI hpa⟩
  · unfold Conservation at hc ⊢
    dsimp only
    rw [hct1]
    have := u128_sat_add_le e.insurance_fund.balance pay
    have hib : (set_capital e idx (u128_sat_sub (acct e idx).capital pay)).insurance_fund.balance =
        e.insurance_fund.balance := rfl
    have hv : (set_capital e idx (u128_sat_sub (acct e idx).capital pay)).vault = e.vault := rfl
    rw [hib, hv]
    omega
  · obtain ⟨l, hl1, hl2, hl3, hl4⟩ := hf
    refine ⟨l, hl1, hl2, fun i hi => ?_, ?_⟩
    · exact hl3 i hi
    · exact hl4
  · show (set_capital e idx _).accounts.size = M
    rw [size_set_capital]; exact hs
  · exact hus
  · exact hnf
  · exact hvm

/-- The liquidation fee step of `liquidate_at_oracle` (`charge_liquidation_fee_delta`,
    colada.rs:2011) keeps the canonical invariant for every state: it only moves at most the
    account's capital into the insurance fund, so no money is created and every aggregate stays
    exact. Hypothesis: `idx` is a used slot (the caller, `liquidate_at_oracle`, returns early on an
    unused slot before any fee is charged). -/
theorem liquidation_fee_canon {M : Nat} {e e' : RiskEngine} {idx t o p r : Nat}
    (hinv : CanonInv M e) (hu : is_used M e idx = true)
    (h : (charge_liquidation_fee_delta idx t o p).exec e = (.ok r, e')) : CanonInv M e' := by
  unfold charge_liquidation_fee_delta at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  rw [exec_bind] at h
  cases hs : liquidation_fee_for_abs e t o with
  | none =>
    rw [hs] at h
    cases h
  | some f =>
    rw [hs] at h
    dsimp only [strict] at h
    rw [exec_pure] at h
    dsimp only at h
    split at h
    · rw [exec_pure] at h
      cases h; exact hinv
    · split at h
      · rw [exec_pure] at h
        cases h; exact hinv
      · rw [exec_bind, exec_set] at h
        dsimp only at h
        rw [exec_pure] at h
        cases h
        exact capital_to_insurance_canon hinv hu (Nat.min_le_right _ _)

end ColadaEngine.Percolator.FM
