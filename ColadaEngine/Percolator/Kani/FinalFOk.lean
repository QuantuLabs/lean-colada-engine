/-
  Harness 125 (`proof_gap5_fee_credits_trade_then_settle_bounded`, `kani.rs:6701`) as written:
  its only symbolic input is `dt ∈ [1, 500]`; every value is evaluated by Lean's kernel.
-/
import ColadaEngine.Percolator.Kani.FinalFF2

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- `kani.rs:6701–6715`: a fresh engine with `test_params_with_maintenance_fee()` (fee 1 per
    slot), vault 200 000, insurance 10 000, slots at 100, a user and an LP, deposits of 50 000 and
    100 000 at slot 100, then `execute_trade(&NoOpMatcher, lp, user, 100, 1_000_000, 100)`.
    Returns the engine before and after the trade and the user's slot. -/
def h125Trade : Option (Result (RiskEngine × RiskEngine × Nat)) := do
  let e ← RiskEngine.new 4 kaniFeeParams
  let e := { e with vault := 200000, insurance_fund := { e.insurance_fund with balance := 10000 },
                    current_slot := 100, last_crank_slot := 100,
                    last_full_sweep_start_slot := 100 }
  let (e, user) ← (add_user e 0).toOption
  let (e, lp) ← (add_lp e (Array.replicate 32 1) ZERO32 0).toOption
  pure (do
    let e ← deposit 4 e user 50000 100
    let e ← deposit 4 e lp 100000 100
    let e' ← execute_trade 4 NoOpMatcher e lp user 100 1000000 100
    pure (e, e', user))

/-- `kani.rs:6727`: the harness writes the user's `last_fee_slot` directly. -/
def h125Stamp (e : RiskEngine) (user : Nat) : RiskEngine :=
  setAcct e user { acct e user with last_fee_slot := 100 }

/-- For one `dt`: `settle_maintenance_fee(user, 100 + dt, 1_000_000)` succeeds, the credits did
    not rise, and `canonical_inv` holds after it. -/
def h125Dt (e' : RiskEngine) (user : Nat) (dt : Int) : Bool :=
  match Local.settle_maintenance_fee 4 (h125Stamp e' user) user (100 + dt.toNat) 1000000 with
  | .ok (es, _) => decide ((acct es user).fee_credits ≤ (acct e' user).fee_credits) &&
      canonCheck 4 es
  | .error _ => false

def h125Check : Bool :=
  match h125Trade with
  | some (.ok (e, e', user)) =>
    decide ((acct e user).fee_credits ≤ (acct e' user).fee_credits) && allFrom (h125Dt e' user) 1 500
  | _ => false

theorem kani125_check : h125Check = true := by decide +kernel

/-- **Harness 125 as written** (`proof_gap5_fee_credits_trade_then_settle_bounded`,
    `kani.rs:6701`), for every `dt ∈ [1, 500]` (the harness's whole range): the deposits and the
    trade succeed, the trade does not lower the user's fee credits, and the maintenance-fee
    settlement at slot `100 + dt` succeeds, does not raise the credits above their post-trade
    value, and leaves `canonical_inv`. Kernel evaluation of all 500 runs. -/
theorem kani125_harness : ∃ e e' user, h125Trade = some (.ok (e, e', user)) ∧
    (acct e user).fee_credits ≤ (acct e' user).fee_credits ∧
    ∀ dt : Nat, 1 ≤ dt → dt ≤ 500 → ∃ es paid,
      Local.settle_maintenance_fee 4 (h125Stamp e' user) user (100 + dt) 1000000 = .ok (es, paid) ∧
      (acct es user).fee_credits ≤ (acct e' user).fee_credits ∧ CanonInv 4 es := by
  have hc := kani125_check
  unfold h125Check at hc
  rcases hs : h125Trade with _ | (_ | ⟨e, e', user⟩)
  · rw [hs] at hc; cases hc
  · rw [hs] at hc; cases hc
  · rw [hs] at hc
    dsimp only at hc
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    refine ⟨e, e', user, rfl, hc.1, fun dt h1 h2 => ?_⟩
    have hd := allFrom_sound hc.2 (dt : Int) (by omega) (by omega)
    unfold h125Dt at hd
    rw [Int.toNat_natCast] at hd
    rcases hr : Local.settle_maintenance_fee 4 (h125Stamp e' user) user (100 + dt) 1000000 with
      _ | ⟨es, paid⟩
    · rw [hr] at hd; cases hd
    · rw [hr] at hd
      dsimp only at hd
      rw [Bool.and_eq_true, decide_eq_true_eq] at hd
      exact ⟨es, paid, rfl, hd.1, canonCheck_sound hd.2⟩
end ColadaEngine.Percolator.FO
