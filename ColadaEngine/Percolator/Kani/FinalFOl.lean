/-
  The concrete prefixes of harnesses 145, 146, 147 (`kani.rs:7682`, `7754`, `7813`): the deposits
  and the opening trade have no symbolic input, so `canonical_inv` after each is evaluated by
  Lean's kernel. The symbolic steps that follow are covered by `harness145_conservation`,
  `mark_loss_conserved` and `warmup_withdraw_topup_conserved` (FinalFOd/FinalFOe).
-/
import ColadaEngine.Percolator.Kani.FinalFF2

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- The lifecycle harnesses' common setup: a fresh engine with params `p`, vault 100 000,
    insurance 10 000, all three slots at 0, a user and an LP, deposits `du` and `dl` at slot 0.
    Returns the engine after the deposits and the two slots. -/
def lifeSetup (p : RiskParams) (du dl : Nat) : Option (Result (RiskEngine × Nat × Nat)) := do
  let e ← RiskEngine.new 4 p
  let e := { e with vault := 100000, insurance_fund := { e.insurance_fund with balance := 10000 },
                    current_slot := 0, last_crank_slot := 0, last_full_sweep_start_slot := 0 }
  let (e, user) ← (add_user e 0).toOption
  let (e, lp) ← (add_lp e (Array.replicate 32 1) ZERO32 0).toOption
  pure (do
    let e ← deposit 4 e user du 0
    let e ← deposit 4 e lp dl 0
    pure (e, user, lp))

/-- `true` when the deposits succeed with `canonical_inv`, and the opening trade
    `execute_trade(&NoOpMatcher, lp, user, 10, 1_000_000, 100)` succeeds with `canonical_inv`. -/
def lifeCheck (p : RiskParams) (du dl : Nat) : Bool :=
  match lifeSetup p du dl with
  | some (.ok (e, user, lp)) => canonCheck 4 e &&
      match execute_trade 4 NoOpMatcher e lp user 10 1000000 100 with
      | .ok e' => canonCheck 4 e'
      | .error _ => false
  | _ => false

theorem lifeCheck_sound {p : RiskParams} {du dl : Nat} (h : lifeCheck p du dl = true) :
    ∃ e user lp, lifeSetup p du dl = some (.ok (e, user, lp)) ∧ CanonInv 4 e ∧
      ∃ e', execute_trade 4 NoOpMatcher e lp user 10 1000000 100 = .ok e' ∧ CanonInv 4 e' := by
  unfold lifeCheck at h
  rcases hs : lifeSetup p du dl with _ | (_ | ⟨e, user, lp⟩)
  · rw [hs] at h; cases h
  · rw [hs] at h; cases h
  · rw [hs] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    rcases hr : execute_trade 4 NoOpMatcher e lp user 10 1000000 100 with _ | e'
    · rw [hr] at h; cases h.2
    · rw [hr] at h
      exact ⟨e, user, lp, rfl, canonCheck_sound h.1, e', hr, canonCheck_sound h.2⟩

/-- **Harness 145, steps "INV after deposits" and "INV after open trade"** (`kani.rs:7682`):
    `test_params_with_maintenance_fee()`, deposits 50 000 and 200 000. -/
theorem kani145_prefix : lifeCheck kaniFeeParams 50000 200000 = true := by decide +kernel

/-- **Harness 146, steps "INV after deposits" and "INV after trade"** (`kani.rs:7754`):
    `test_params()`, deposits 10 000 and 200 000. -/
theorem kani146_prefix : lifeCheck kaniTestParams 10000 200000 = true := by decide +kernel

/-- **Harness 147, the opening trade and "INV after trade"** (`kani.rs:7813`): `test_params()`,
    deposits 50 000 and 200 000. -/
theorem kani147_prefix : lifeCheck kaniTestParams 50000 200000 = true := by decide +kernel

end ColadaEngine.Percolator.FO
