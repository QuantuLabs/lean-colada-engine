/-
  Kani harness 86 (`proof_liquidate_preserves_inv`, kani.rs:4282), whose state is concrete: the
  harness's fixture is rebuilt step by step on the executable model at `MAX_ACCOUNTS = 4`
  (`kani.rs:43`) and the kernel evaluates `liquidate_at_oracle` on it, with the canonical
  invariant checked before and after by `canonCheck` (`FinalFF.lean`).
-/
import ColadaEngine.Percolator.Kani.FinalFL

namespace ColadaEngine.Percolator.KaniFM
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani ColadaEngine.Percolator.KaniFL

/-- `kani.rs:4283–4307`: slots at 100; a user (slot 0) with capital 500 written directly, long
    5·10^6 at entry = oracle 10^6; an LP (slot 1, matcher `[1; 32]`) with capital 50 000, short
    5·10^6 at 10^6; vault 60 500, insurance 10 000; `sync_engine_aggregates`. -/
def h86Setup : Option (RiskEngine × Nat) := do
  let e ← RiskEngine.new 4 kaniTestParams
  let e := { e with current_slot := 100, last_crank_slot := 100, last_full_sweep_start_slot := 100 }
  let (e, user) ← (add_user e 0).toOption
  let e := setCap e user 500
  let e := setPos e user 5000000 1000000 (acct e user).pnl
  let (e, lp) ← (add_lp e (Array.replicate 32 1) ZERO32 0).toOption
  let e := setCap e lp 50000
  let e := setPos e lp (-5000000) 1000000 (acct e lp).pnl
  let e := { e with vault := 500 + 50000 + 10000,
                    insurance_fund := { e.insurance_fund with balance := 10000 } }
  pure (syncAggregates e, user)

/-- The LP aggregates (`net_lp_pos`, `lp_sum_abs`, `lp_max_abs`) set to their sums over the used
    slots. Kani's `canonical_inv` (kani.rs:441) does not check these three fields
    (`inv_aggregates`, kani.rs:420, checks `c_tot`, `pnl_pos_tot` and open interest only), and no
    other conjunct of `CanonInv` reads them, so `CanonInv M (lpSync M e)` is exactly Kani's
    `canonical_inv` on `e`. -/
def lpSync (M : Nat) (e : RiskEngine) : RiskEngine :=
  { e with net_lp_pos := sum_lp_pos M e, lp_sum_abs := sum_lp_abs M e,
           lp_max_abs := sum_lp_abs M e }

/-- The harness run: Kani's invariant holds before (so `kani::assume` is not vacuous), the call
    returns `Ok(true)` (a liquidation happens), and Kani's invariant holds after. -/
def h86Check : Bool :=
  match h86Setup with
  | some (e, u) =>
    canonCheck 4 (lpSync 4 e) && (match (liquidate_at_oracle 4 u 100 1000000).exec e with
      | (.ok true, e') => canonCheck 4 (lpSync 4 e')
      | _ => false)
  | none => false

/-- **Harness 86 holds as stated** (`proof_liquidate_preserves_inv`, kani.rs:4282, a concrete
    state: no symbolic input): on the harness's two-account engine at `MAX_ACCOUNTS = 4`, the
    canonical invariant holds before, `liquidate_at_oracle(user, 100, 10^6)` returns `Ok(true)`,
    and the canonical invariant still holds after — `c_tot + insurance ≤ vault`, the exact
    `c_tot`/`pnl_pos_tot`/open-interest sums, the free list, the cursors and every account's
    PA1/PA2/PA4. The LP aggregates are compared after `lpSync` because the harness leaves them
    unsynced and Kani does not check them. -/
theorem kani86_harness :
    ∃ e u e', h86Setup = some (e, u) ∧ CanonInv 4 (lpSync 4 e) ∧
      (liquidate_at_oracle 4 u 100 1000000).exec e = (.ok true, e') ∧
      CanonInv 4 (lpSync 4 e') := by
  have h : h86Check = true := by decide +kernel
  unfold h86Check at h
  split at h
  · rename_i e u hs
    simp only [Bool.and_eq_true] at h
    obtain ⟨hpre, h⟩ := h
    split at h
    · rename_i e' heq
      exact ⟨e, u, e', hs, canonCheck_sound hpre, heq, canonCheck_sound h⟩
    · cases h
  · cases h

end ColadaEngine.Percolator.KaniFM
