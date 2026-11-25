/-
  Kani harness 127 (`proof_gap5_deposit_fee_credits_conservation`, kani.rs:6819): the exact
  vault, insurance and fee-credit deltas of `deposit_fee_credits` (`Percolator/Fees.lean`,
  `colada.rs:1426`). Conservation is `deposit_fee_credits_inv` (`Percolator/Proofs/Accounts.lean`).
  See `docs/scope/fg.md`.
-/
import ColadaEngine.Percolator.Proofs.Accounts

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator

/-- A successful `deposit_fee_credits` of `amount` moves exactly `amount` into the vault, exactly
    `amount` into the insurance balance and its fee revenue, and exactly `amount` into the
    account's fee credits; no capital moves (`c_tot` and every account's capital are unchanged)
    and no other account changes. Nothing is minted or lost: the vault grows by what insurance
    receives. Hypothesis: `SlabInv` (the engine's slab invariant; Kani builds the engine with
    `RiskEngine::new`, `add_user`, `sync_engine_aggregates`, and assumes conservation). -/
theorem deposit_fee_credits_deltas {M : Nat} {e e' : RiskEngine} {idx amount now : Nat}
    (hinv : SlabInv M e) (h : deposit_fee_credits M e idx amount now = .ok e') :
    e'.vault = e.vault + amount ∧
    e'.insurance_fund.balance = e.insurance_fund.balance + amount ∧
    e'.insurance_fund.fee_revenue = e.insurance_fund.fee_revenue + amount ∧
    (acct e' idx).fee_credits = (acct e idx).fee_credits + amount ∧
    (acct e' idx).fee_credits = i128_sat_add (acct e idx).fee_credits (u128_as_i128 amount) ∧
    (acct e' idx).capital = (acct e idx).capital ∧
    e'.c_tot = e.c_tot ∧
    (∀ j, j ≠ idx → acct e' j = acct e j) := by
  unfold deposit_fee_credits at h
  by_cases hc0 : idx ≥ M ∨ !is_used M e idx
  · rw [if_pos hc0] at h; exact absurd h (by simp)
  rw [if_neg hc0] at h
  have hu : is_used M e idx = true := by simp_all
  have hsz : idx < e.accounts.size := hinv.2.2.2.1 ▸ is_used_lt hu
  cases hopt : (i128_try_from_u128 amount).bind (i128_checked_add (acct e idx).fee_credits) with
  | none => rw [hopt] at h; exact absurd h (by simp)
  | some nc =>
    rw [hopt] at h
    have hnc : nc = (acct e idx).fee_credits + amount ∧ (amount : Int) ≤ I128_MAX ∧
        I128_MIN ≤ (acct e idx).fee_credits + amount ∧
        (acct e idx).fee_credits + amount < 2 ^ 127 := by
      unfold i128_try_from_u128 at hopt
      by_cases ha : (amount : Int) ≤ I128_MAX
      · rw [if_pos ha] at hopt
        simp only [Option.bind_some, i128_checked_add, chkI] at hopt
        split at hopt
        · rename_i hr; simp only [Option.some.injEq] at hopt
          refine ⟨hopt.symm, ha, ?_, ?_⟩
          · unfold I128_MIN; simpa using hr.1
          · simpa using hr.2
        · cases hopt
      · rw [if_neg ha] at hopt; cases hopt
    cases hci : check_inflow e amount amount 0 0 with
    | error err => rw [hci] at h; exact absurd h (by simp)
    | ok u =>
      have hc := check_inflow_ok hci
      rw [hci] at h
      cases hslot : set_current_slot_monotonic e now with
      | error err => rw [hslot] at h; exact absurd h (by simp)
      | ok e1 =>
        rw [hslot] at h
        have he1 : e1 = { e with current_slot := now } := by
          unfold set_current_slot_monotonic at hslot
          by_cases hn : now < e.current_slot
          · rw [if_pos hn] at hslot; exact absurd hslot (by simp)
          · rw [if_neg hn] at hslot; simp only [Except.ok.injEq] at hslot; exact hslot.symm
        subst he1
        simp only [Except.ok.injEq] at h; subst h
        have hsz' : idx < ({ e with
            current_slot := now
            vault := u128_sat_add e.vault amount
            insurance_fund :=
              { balance := u128_sat_add e.insurance_fund.balance amount
                fee_revenue := u128_sat_add e.insurance_fund.fee_revenue amount } } :
              RiskEngine).accounts.size := hsz
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
        · show u128_sat_add e.vault amount = _; exact u128_sat_add_eq hc.1
        · show u128_sat_add e.insurance_fund.balance amount = _; exact u128_sat_add_eq hc.2.1
        · show u128_sat_add e.insurance_fund.fee_revenue amount = _; exact u128_sat_add_eq hc.2.2.1
        · rw [acct_setAcct_self _ _ _ hsz']; exact hnc.1
        · rw [acct_setAcct_self _ _ _ hsz', hnc.1]
          have hw : u128_as_i128 amount = amount := by
            unfold u128_as_i128 wrapI wrapU
            have : amount < 2 ^ 127 := by
              have := hnc.2.1; unfold I128_MAX at this; omega
            have h1 : ((amount : Int) % ((2 ^ 128 : Nat) : Int)).toNat = amount := by
              rw [Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr (by omega))]; omega
            simp only [show 128 - 1 = 127 from rfl]
            rw [h1, if_pos this]
          rw [hw]; unfold i128_sat_add satI
          have := hnc.2.2.1; have := hnc.2.2.2; unfold I128_MIN at *
          simp only [show 128 - 1 = 127 from rfl]
          split
          · omega
          · split <;> omega
        · rw [acct_setAcct_self _ _ _ hsz']; rfl
        · intro j hj; rw [acct_setAcct _ _ _ _ hsz']; simp only [hj, ↓reduceIte]; rfl

end ColadaEngine.Percolator.Kani
