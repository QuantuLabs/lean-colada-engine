/-
  `percolator/tests/kani.rs` harness 119 (`proof_gap3_multi_step_lifecycle_conservation`): its
  first two steps have no symbolic input and are evaluated by the kernel on the executable model
  at `MAX_ACCOUNTS = 4`.
-/
import ColadaEngine.Percolator.Kani.FinalFF

namespace ColadaEngine.Percolator.Kani
open ColadaEngine.Percolator

/-- `kani.rs:6354–6381`: vault 100 000, insurance 10 000, every slot at 0, a user (slot 0) and
    an LP (slot 1), then the two deposits of step 1 (user 50 000, LP 200 000 at slot 0). -/
def h119Deposits : Option (Result (RiskEngine × Nat × Nat)) := do
  let e ← RiskEngine.new 4 kaniTestParams
  let e := { e with vault := 100000, insurance_fund := { e.insurance_fund with balance := 10000 },
                    current_slot := 0, last_crank_slot := 0, last_full_sweep_start_slot := 0 }
  let (e, user) ← (add_user e 0).toOption
  let (e, lp) ← (add_lp e (Array.replicate 32 1) ZERO32 0).toOption
  pure do
    let e ← deposit 4 e user 50000 0
    let e ← deposit 4 e lp 200000 0
    pure (e, user, lp)

/-- Step 2 (`kani.rs:6385`): the user buys 100 from the LP at oracle 10^6, slot 0. -/
def h119Open : Option (Result RiskEngine) :=
  h119Deposits.map fun r => r >>= fun (e, user, lp) =>
    execute_trade 4 NoOpMatcher e lp user 0 1000000 100

def depositsCanon (r : Option (Result (RiskEngine × Nat × Nat))) : Bool :=
  match r with
  | some (.ok (e, _, _)) => canonCheck 4 e
  | _ => false

theorem depositsCanon_sound {r : Option (Result (RiskEngine × Nat × Nat))}
    (h : depositsCanon r = true) : ∃ e user lp, r = some (.ok (e, user, lp)) ∧ CanonInv 4 e := by
  unfold depositsCanon at h
  split at h
  · exact ⟨_, _, _, rfl, canonCheck_sound h⟩
  · cases h

/-! ## Harness 119, steps 1 and 2 -/

/-- **Step 1 of the lifecycle: both deposits succeed and the engine satisfies the whole
    canonical invariant** (`kani.rs:6381` "INV after deposits"): the 250 000 deposited plus the
    10 000 of insurance stay backed by the vault and the aggregates match the accounts. -/
theorem kani119_inv_after_deposits :
    ∃ e user lp, h119Deposits = some (.ok (e, user, lp)) ∧ CanonInv 4 e :=
  depositsCanon_sound (by decide +kernel)

/-- **Step 2: the opening trade of 100 at 10^6 succeeds and the canonical invariant still
    holds** (`kani.rs:6387` "INV after open trade"). -/
theorem kani119_inv_after_open : ∃ e, h119Open = some (.ok e) ∧ CanonInv 4 e :=
  okCanon_sound (by decide +kernel)

end ColadaEngine.Percolator.Kani
