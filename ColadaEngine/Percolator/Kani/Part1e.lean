/-
  Kani harnesses 1–49 (part e): account closing and the initial engine, over the
  `Accounts`/`Fees` model.
-/
import ColadaEngine.Percolator.Kani.Part1a
import ColadaEngine.Percolator.Fees

namespace ColadaEngine.Percolator.Kani.Part1
open ColadaEngine.Percolator
set_option autoImplicit false

/-! ## Harness 46 `proof_close_account_requires_flat_and_paid` (`colada.rs:1489`) -/

theorem acct_forgive_keep {β : Type} (e : RiskEngine) (i : Nat) (c : Prop) [Decidable c]
    (g : Account → β) (hg : ∀ a : Account, g { a with fee_credits := 0 } = g a) :
    g (acct (if c then setAcct e i { acct e i with fee_credits := 0 } else e) i) = g (acct e i) := by
  split
  · by_cases hi : i < e.accounts.size
    · unfold acct setAcct
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt hi,
        Option.getD_some]
      exact hg _
    · unfold setAcct
      simp [Array.setIfInBounds, hi]
  · rfl

/-- For EVERY settlement function `touch` passed in (the model takes `touch_account_full` as a
    parameter), `close_account` pays out only an account that, after settlement, has no position
    and exactly zero PnL; the payout is its whole settled capital, it never exceeds the vault, and
    the vault drops by exactly that payout (saturating, as `u128::saturating_sub`). So no account
    can leave with an open position, an unrealised profit, or an unpaid loss. Fee debt is forgiven
    (by design, as the harness says). No hypothesis. -/
theorem close_account_requires_flat {M : Nat}
    {touch : RiskEngine → Nat → Nat → Nat → Result RiskEngine}
    {e e' : RiskEngine} {idx now p paid : Nat}
    (h : close_account M touch e idx now p = .ok (e', paid)) :
    ∃ e1, touch { e with current_slot := now } idx now p = .ok e1 ∧
      (acct e1 idx).position_size = 0 ∧ (acct e1 idx).pnl = 0 ∧
      paid = (acct e1 idx).capital ∧ paid ≤ e1.vault ∧ e'.vault = u128_sat_sub e1.vault paid := by
  unfold close_account at h
  split at h
  · cases h
  · rename_i e0 hs
    have he0 : e0 = { e with current_slot := now } := by
      unfold set_current_slot_monotonic at hs
      split at hs
      · cases hs
      · exact (Except.ok.inj hs).symm
    subst he0
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i e1 ht
        refine ⟨e1, ht, ?_⟩
        split at h
        · cases h
        · rename_i hpos
          have kp := acct_forgive_keep e1 idx ((acct e1 idx).fee_credits < 0) Account.pnl (fun _ => rfl)
          have kc := acct_forgive_keep e1 idx ((acct e1 idx).fee_credits < 0) Account.capital
            (fun _ => rfl)
          have kv : (if (acct e1 idx).fee_credits < 0 then
              setAcct e1 idx { acct e1 idx with fee_credits := 0 } else e1).vault = e1.vault := by
            split <;> rfl
          dsimp only at h
          generalize (if (acct e1 idx).fee_credits < 0 then
              setAcct e1 idx { acct e1 idx with fee_credits := 0 } else e1) = E at h kp kc kv
          split at h
          · cases h
          · split at h
            · cases h
            · rename_i hn1 hn2
              split at h
              · cases h
              · rename_i hv
                have he := Except.ok.inj h
                simp only [Prod.mk.injEq] at he
                obtain ⟨he', hpaid⟩ := he
                refine ⟨by simpa using hpos, by rw [← kp]; omega, by rw [← hpaid, kc], ?_, ?_⟩
                · rw [← hpaid, ← kv]; omega
                · rw [← he', ← hpaid, ← kv]
                  rfl

/-! ## Harness 47 `proof_total_open_interest_initial` -/

/-- A freshly created engine is empty: no open interest, no capital, no insurance, an empty vault,
    and not one slot marked used, whatever `MAX_ACCOUNTS` and parameters (Kani: `M = 4` and one
    parameter set, open interest only). Only the success of `RiskEngine.new` is assumed. -/
theorem new_engine_empty {M : Nat} {params : RiskParams} {e : RiskEngine}
    (h : RiskEngine.new M params = some e) :
    e.total_open_interest = 0 ∧ e.c_tot = 0 ∧ e.insurance_fund.balance = 0 ∧ e.vault = 0 ∧
      e.pnl_pos_tot = 0 ∧ ∀ i, is_used M e i = false := by
  unfold RiskEngine.new at h
  cases hs : sanitize_params M params with
  | none => rw [hs] at h; cases h
  | some q =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun i => ?_⟩
    cases hu : is_used M _ i
    · rfl
    · rw [is_used_iff] at hu
      obtain ⟨hi, hb⟩ := hu
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at hb
      split at hb <;> simp at hb

end ColadaEngine.Percolator.Kani.Part1
