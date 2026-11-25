/-
  Harness 126 (`proof_gap5_fee_credits_saturating_near_max`, `kani.rs:6766`) as written: the
  harness has no symbolic input, so its whole run is evaluated by Lean's kernel.
-/
import ColadaEngine.Percolator.Kani.FinalFF

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- `kani.rs:6766–6789`: vault 10^6, insurance 10 000, slots at 100, user capital 100 000, LP
    capital 500 000 (written directly, then `recompute_aggregates`), then
    `add_fee_credits(user, i128::MAX − 100)`. -/
def h126Setup : Option (Result (RiskEngine × Nat × Nat)) :=
  (kaniTwoAccounts 1000000).map fun (e, user, lp) =>
    let e := setAcct e user { acct e user with capital := 100000 }
    let e := setAcct e lp { acct e lp with capital := 500000 }
    let e := recompute_aggregates 4 e
    (add_fee_credits 4 e user (I128_MAX - 100).toNat).map fun e => (e, user, lp)

/-- The harness's assertions: `credits_before == i128::MAX − 100`; and if the trade
    (`execute_trade(&NoOpMatcher, lp, user, 100, 1_000_000, 50)`) succeeds, the credits did not
    wrap and did not decrease, and `canonical_inv` holds. -/
def h126Check : Bool :=
  match h126Setup with
  | some (.ok (e, user, lp)) =>
    decide ((acct e user).fee_credits = I128_MAX - 100) &&
    match execute_trade 4 NoOpMatcher e lp user 100 1000000 50 with
    | .ok e' => decide ((acct e' user).fee_credits ≤ I128_MAX) &&
        decide ((acct e user).fee_credits ≤ (acct e' user).fee_credits) && canonCheck 4 e'
    | .error _ => true
  | _ => false

/-- Whether the trade of harness 126 succeeds (the harness accepts both outcomes). -/
def h126TradeOk : Bool :=
  match h126Setup with
  | some (.ok (e, user, lp)) => (execute_trade 4 NoOpMatcher e lp user 100 1000000 50).toBool
  | _ => false

theorem kani126_check : h126Check = true := by decide +kernel
theorem kani126_trade_ok : h126TradeOk = true := by decide +kernel

/-- **Harness 126 as written** (`proof_gap5_fee_credits_saturating_near_max`, `kani.rs:6766`):
    on the harness's own engine, the fee credits start at `i128::MAX − 100`, the trade succeeds,
    and after it the user's fee credits are still an `i128` (the saturating add did not wrap),
    did not decrease, and `canonical_inv` holds. Kernel evaluation of the harness's single run
    (it has no symbolic input). -/
theorem kani126_harness : ∃ e user lp, h126Setup = some (.ok (e, user, lp)) ∧
    (acct e user).fee_credits = I128_MAX - 100 ∧
    ∃ e', execute_trade 4 NoOpMatcher e lp user 100 1000000 50 = .ok e' ∧
      (acct e' user).fee_credits ≤ I128_MAX ∧
      (acct e user).fee_credits ≤ (acct e' user).fee_credits ∧ CanonInv 4 e' := by
  have hc := kani126_check
  have ht := kani126_trade_ok
  unfold h126Check at hc
  unfold h126TradeOk at ht
  rcases hs : h126Setup with _ | (_ | ⟨e, user, lp⟩)
  · rw [hs] at hc; cases hc
  · rw [hs] at hc; cases hc
  · rw [hs] at hc ht
    dsimp only at hc ht
    rcases hr : execute_trade 4 NoOpMatcher e lp user 100 1000000 50 with _ | e'
    · rw [hr] at ht; cases ht
    · rw [hr] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨e, user, lp, rfl, hc.1, e', hr, hc.2.1.1, hc.2.1.2, canonCheck_sound hc.2.2⟩

end ColadaEngine.Percolator.FO
