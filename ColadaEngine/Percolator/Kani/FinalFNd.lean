/-
  `percolator/tests/kani.rs` harness 94 (`proof_sequence_deposit_trade_liquidate`): the harness has
  no symbolic input; its whole sequence is evaluated by the kernel on the executable model at
  `MAX_ACCOUNTS = 4`.
-/
import ColadaEngine.Percolator.Kani.FinalFN
import ColadaEngine.Percolator.Liquidation

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- `kani.rs:4615–4643` as a check: vault 100 000, insurance 10 000, slots at 100, a user and an
    LP; deposits of 5 000 and 50 000 at slot 100 succeed and leave `canonical_inv`; the trade of
    25 at 10^6 through `NoOpMatcher` succeeds and leaves `canonical_inv`; `liquidate_at_oracle`
    on the user at 10^6 returns `Ok` and leaves `canonical_inv`. -/
def h94Check : Bool :=
  match kaniTwoAccounts 100000 with
  | some (e, user, lp) =>
    match deposit 4 e user 5000 100 with
    | .ok e1 => match deposit 4 e1 lp 50000 100 with
      | .ok e2 => canonCheck 4 e2 &&
        (match execute_trade 4 NoOpMatcher e2 lp user 100 1000000 25 with
          | .ok e3 => canonCheck 4 e3 &&
            (match (liquidate_at_oracle 4 user 100 1000000).exec e3 with
              | (.ok _, e4) => canonCheck 4 e4
              | (.error _, _) => false)
          | .error _ => false)
      | .error _ => false
    | .error _ => false
  | none => false

theorem h94_check : h94Check = true := by decide +kernel

/-- **Harness 94, whole statement** (no symbolic input): both deposits succeed and leave
    `canonical_inv`, the trade succeeds and leaves `canonical_inv`, and the liquidation attempt
    returns `Ok` (here: nothing to liquidate) and leaves `canonical_inv`. -/
theorem kani94 :
    ∃ (e : RiskEngine) (user lp : Nat) (e1 e2 e3 e4 : RiskEngine) (b : Bool),
      kaniTwoAccounts 100000 = some (e, user, lp) ∧
      deposit 4 e user 5000 100 = .ok e1 ∧ deposit 4 e1 lp 50000 100 = .ok e2 ∧ CanonInv 4 e2 ∧
      execute_trade 4 NoOpMatcher e2 lp user 100 1000000 25 = .ok e3 ∧ CanonInv 4 e3 ∧
      (liquidate_at_oracle 4 user 100 1000000).exec e3 = (.ok b, e4) ∧ CanonInv 4 e4 := by
  have h := h94_check
  unfold h94Check at h
  split at h
  · rename_i e user lp hs
    split at h
    · rename_i e1 hd1
      split at h
      · rename_i e2 hd2
        simp only [Bool.and_eq_true] at h
        obtain ⟨hc2, h⟩ := h
        split at h
        · rename_i e3 ht
          simp only [Bool.and_eq_true] at h
          obtain ⟨hc3, h⟩ := h
          split at h
          · rename_i b e4 hl
            exact ⟨e, user, lp, e1, e2, e3, e4, b, hs, hd1, hd2, canonCheck_sound hc2, ht,
              canonCheck_sound hc3, hl, canonCheck_sound h⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

end ColadaEngine.Percolator.Kani.FN
