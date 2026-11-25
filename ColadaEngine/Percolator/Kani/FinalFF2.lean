/-
  `percolator/tests/kani.rs` harness 111 (`keeper_crank` with maintenance fees), evaluated by the
  kernel on the executable model at `MAX_ACCOUNTS = 4` for every `fee_credits` the harness
  admits.
-/
import ColadaEngine.Percolator.Kani.FinalFF
import ColadaEngine.Percolator.Crank

namespace ColadaEngine.Percolator.Kani
open ColadaEngine.Percolator

/-- `kani.rs:78` `test_params_with_maintenance_fee`: `test_params` with a fee of 1 per slot. -/
def kaniFeeParams : RiskParams := { kaniTestParams with maintenance_fee_per_slot := 1 }

/-- `kani.rs:6019–6044`: vault 100 000, insurance 10 000, slot 100, last crank and sweep start
    at 50; user deposits 10 000, LP 50 000, the user buys 50 at 10^6; then the user's
    `fee_credits` is overwritten with `fc`. -/
def h111Pre (fc : Int) : Option (Result (RiskEngine × Nat)) := do
  let e ← RiskEngine.new 4 kaniFeeParams
  let e := { e with vault := 100000, insurance_fund := { e.insurance_fund with balance := 10000 },
                    current_slot := 100, last_crank_slot := 50,
                    last_full_sweep_start_slot := 50 }
  let (e, user) ← (add_user e 0).toOption
  let (e, lp) ← (add_lp e (Array.replicate 32 1) ZERO32 0).toOption
  pure do
    let e ← deposit 4 e user 10000 100
    let e ← deposit 4 e lp 50000 100
    let e ← execute_trade 4 NoOpMatcher e lp user 100 1000000 50
    pure (setAcct e user { acct e user with fee_credits := fc }, user)

/-- Kani's `conservation_fast_no_funding` (`kani.rs:358`): the `solvent` flag of
    `signed_residual`. -/
def conservationFast (e : RiskEngine) : Bool :=
  (signed_residual e.vault e.c_tot e.insurance_fund.balance).1

/-- `true` when the harness's pre-state satisfies the invariant, the crank at slot 150 succeeds,
    and its state satisfies the three assertions of the harness. -/
def h111Check (fc : Int) : Bool :=
  match h111Pre fc with
  | some (.ok (e, user)) =>
    canonCheck 4 e &&
    match (keeper_crank 4 user 150 1000000 0 false).exec e with
    | (.ok _, e') => canonCheck 4 e' && conservationFast e' && decide (e'.last_crank_slot > 50)
    | (.error _, _) => false
  | _ => false

/-- `f lo, f (lo+1), …, f (lo+n-1)` are all `true` (a proof device for finite enumeration). -/
def allFrom (f : Int → Bool) (lo : Int) : Nat → Bool
  | 0 => true
  | n + 1 => f lo && allFrom f (lo + 1) n

theorem allFrom_sound {f : Int → Bool} : ∀ {n : Nat} {lo : Int}, allFrom f lo n = true →
    ∀ x, lo ≤ x → x < lo + n → f x = true
  | 0, lo, _, x, h1, h2 => by omega
  | n + 1, lo, h, x, h1, h2 => by
    unfold allFrom at h
    rw [Bool.and_eq_true] at h
    by_cases hx : x = lo
    · subst hx; exact h.1
    · exact allFrom_sound h.2 x (by omega) (by omega)

theorem h111_c0 : allFrom h111Check (-499) 40 = true := by decide +kernel
theorem h111_c1 : allFrom h111Check (-459) 40 = true := by decide +kernel
theorem h111_c2 : allFrom h111Check (-419) 40 = true := by decide +kernel
theorem h111_c3 : allFrom h111Check (-379) 40 = true := by decide +kernel
theorem h111_c4 : allFrom h111Check (-339) 40 = true := by decide +kernel
theorem h111_c5 : allFrom h111Check (-299) 40 = true := by decide +kernel
theorem h111_c6 : allFrom h111Check (-259) 40 = true := by decide +kernel
theorem h111_c7 : allFrom h111Check (-219) 40 = true := by decide +kernel
theorem h111_c8 : allFrom h111Check (-179) 40 = true := by decide +kernel
theorem h111_c9 : allFrom h111Check (-139) 40 = true := by decide +kernel
theorem h111_c10 : allFrom h111Check (-99) 40 = true := by decide +kernel
theorem h111_c11 : allFrom h111Check (-59) 40 = true := by decide +kernel
theorem h111_c12 : allFrom h111Check (-19) 40 = true := by decide +kernel
theorem h111_c13 : allFrom h111Check (21) 40 = true := by decide +kernel
theorem h111_c14 : allFrom h111Check (61) 40 = true := by decide +kernel
theorem h111_c15 : allFrom h111Check (101) 40 = true := by decide +kernel
theorem h111_c16 : allFrom h111Check (141) 40 = true := by decide +kernel
theorem h111_c17 : allFrom h111Check (181) 40 = true := by decide +kernel
theorem h111_c18 : allFrom h111Check (221) 40 = true := by decide +kernel
theorem h111_c19 : allFrom h111Check (261) 40 = true := by decide +kernel
theorem h111_c20 : allFrom h111Check (301) 40 = true := by decide +kernel
theorem h111_c21 : allFrom h111Check (341) 40 = true := by decide +kernel
theorem h111_c22 : allFrom h111Check (381) 40 = true := by decide +kernel
theorem h111_c23 : allFrom h111Check (421) 40 = true := by decide +kernel
theorem h111_c24 : allFrom h111Check (461) 39 = true := by decide +kernel

/-- Every `fee_credits` value the harness admits passes `h111Check`. -/
theorem h111Check_all {fc : Int} (h1 : -500 < fc) (h2 : fc < 500) : h111Check fc = true := by
  by_cases c0 : fc < -459
  · exact allFrom_sound h111_c0 fc (by omega) (by omega)
  by_cases c1 : fc < -419
  · exact allFrom_sound h111_c1 fc (by omega) (by omega)
  by_cases c2 : fc < -379
  · exact allFrom_sound h111_c2 fc (by omega) (by omega)
  by_cases c3 : fc < -339
  · exact allFrom_sound h111_c3 fc (by omega) (by omega)
  by_cases c4 : fc < -299
  · exact allFrom_sound h111_c4 fc (by omega) (by omega)
  by_cases c5 : fc < -259
  · exact allFrom_sound h111_c5 fc (by omega) (by omega)
  by_cases c6 : fc < -219
  · exact allFrom_sound h111_c6 fc (by omega) (by omega)
  by_cases c7 : fc < -179
  · exact allFrom_sound h111_c7 fc (by omega) (by omega)
  by_cases c8 : fc < -139
  · exact allFrom_sound h111_c8 fc (by omega) (by omega)
  by_cases c9 : fc < -99
  · exact allFrom_sound h111_c9 fc (by omega) (by omega)
  by_cases c10 : fc < -59
  · exact allFrom_sound h111_c10 fc (by omega) (by omega)
  by_cases c11 : fc < -19
  · exact allFrom_sound h111_c11 fc (by omega) (by omega)
  by_cases c12 : fc < 21
  · exact allFrom_sound h111_c12 fc (by omega) (by omega)
  by_cases c13 : fc < 61
  · exact allFrom_sound h111_c13 fc (by omega) (by omega)
  by_cases c14 : fc < 101
  · exact allFrom_sound h111_c14 fc (by omega) (by omega)
  by_cases c15 : fc < 141
  · exact allFrom_sound h111_c15 fc (by omega) (by omega)
  by_cases c16 : fc < 181
  · exact allFrom_sound h111_c16 fc (by omega) (by omega)
  by_cases c17 : fc < 221
  · exact allFrom_sound h111_c17 fc (by omega) (by omega)
  by_cases c18 : fc < 261
  · exact allFrom_sound h111_c18 fc (by omega) (by omega)
  by_cases c19 : fc < 301
  · exact allFrom_sound h111_c19 fc (by omega) (by omega)
  by_cases c20 : fc < 341
  · exact allFrom_sound h111_c20 fc (by omega) (by omega)
  by_cases c21 : fc < 381
  · exact allFrom_sound h111_c21 fc (by omega) (by omega)
  by_cases c22 : fc < 421
  · exact allFrom_sound h111_c22 fc (by omega) (by omega)
  by_cases c23 : fc < 461
  · exact allFrom_sound h111_c23 fc (by omega) (by omega)
  exact allFrom_sound h111_c24 fc (by omega) (by omega)

theorem h111Check_sound {fc : Int} (h : h111Check fc = true) :
    ∃ e user, h111Pre fc = some (.ok (e, user)) ∧ CanonInv 4 e ∧
      ∃ out e', (keeper_crank 4 user 150 1000000 0 false).exec e = (.ok out, e') ∧
        CanonInv 4 e' ∧ conservationFast e' = true ∧ e'.last_crank_slot > 50 := by
  unfold h111Check at h
  split at h
  · next e user hp =>
    rw [Bool.and_eq_true] at h
    refine ⟨e, user, hp, canonCheck_sound h.1, ?_⟩
    have h2 := h.2
    split at h2
    · next out e' hx =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨out, e', hx, canonCheck_sound h2.1.1, h2.1.2, h2.2⟩
    · cases h2
  · cases h

/-! ## Harness 111: `proof_gap1_crank_with_fees_preserves_inv` (kani.rs:6019) -/

/-- **A keeper crank that charges maintenance fees (1 per slot over 50 slots) keeps every unit of
    capital and insurance backed by the vault**, for every `fee_credits` in `(−500, 500)` written
    on the user: the deposits and the opening trade succeed, the resulting state satisfies the
    whole canonical invariant (Kani's pre-state assertion), the crank at slot 150 succeeds, and
    afterwards the canonical invariant and `conservation_fast_no_funding` hold and
    `last_crank_slot` has advanced past 50. The bound on `fee_credits` is the harness's own
    `kani::assume`. -/
theorem kani111_crank_with_fees_preserves_inv {fc : Int} (h1 : -500 < fc) (h2 : fc < 500) :
    ∃ e user, h111Pre fc = some (.ok (e, user)) ∧ CanonInv 4 e ∧
      ∃ out e', (keeper_crank 4 user 150 1000000 0 false).exec e = (.ok out, e') ∧
        CanonInv 4 e' ∧ conservationFast e' = true ∧ e'.last_crank_slot > 50 :=
  h111Check_sound (h111Check_all h1 h2)

end ColadaEngine.Percolator.Kani
