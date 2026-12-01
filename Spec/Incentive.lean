/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the forced-close and terminal incentives of `accounting/liquidation.rs`

Hand specification of the forced-close and terminal incentives of `accounting/liquidation.rs`
(programs/engine at the program candidate d8a4d29f): `apply_forced_close_incentive_vnext`
(liquidation.rs:321), `apply_terminal_liquidation_incentive_vnext` (:370) and
`apply_terminal_settlement_incentive_vnext` (:399), and the surplus route of a terminal finalize,
`route_closed_terminal_surplus_vnext` (terminal.rs:558), on integers below 2^64; nothing here is
extracted.

A hand-written model: `Interface.Incentive` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.Incentive

/-- The two errors these functions raise: `Overflow` (12) and `Underflow` (13). -/
inductive IncErr
  | overflow
  | underflow
  deriving DecidableEq, Repr

/-- The largest `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- The liquidation reward on `released` atoms: 5 % rounded down, at most `cap`. -/
def liqReward (released cap : Nat) : Nat := min (released * 500 / 10000) cap

/-- The protective settlement reward on `fee` atoms: 10 % rounded down. -/
def protReward (fee : Nat) : Nat := fee * 1000 / 10000

/-- The liquidation incentive on the bucket's free atoms `free` and the margin's payable claims
    `claims`: the reward leaves the free atoms (`Underflow` if they are fewer) and joins the claims
    (`Overflow` above `2^64 − 1`). The answer is the new free atoms, the new claims and the
    reward. -/
def liquidate (released cap free claims : Nat) : Except IncErr (Nat × Nat × Nat) :=
  if free < liqReward released cap then .error .underflow
  else if U64_MAX < claims + liqReward released cap then .error .overflow
  else .ok (free - liqReward released cap, claims + liqReward released cap, liqReward released cap)

/-- The protective settlement incentive on the fee claim `fee` and the fee ring's next issued
    cell `cell`: the reward leaves both (`Underflow` if the cell is smaller; the fee claim is never
    smaller). The answer is the new fee claim, the new cell and the reward. -/
def protect (fee cell : Nat) : Except IncErr (Nat × Nat × Nat) :=
  if cell < protReward fee then .error .underflow
  else .ok (fee - protReward fee, cell - protReward fee, protReward fee)

/-- The terminal liquidation incentive: the liquidation incentive, then the forced-close reward
    revision `rev` one higher (`Overflow` at `2^64 − 1`). The answer is the new free atoms, the
    new claims, the new revision and the reward. -/
def terminalLiquidate (released cap free claims rev : Nat) :
    Except IncErr (Nat × Nat × Nat × Nat) :=
  match liquidate released cap free claims with
  | .error e => .error e
  | .ok (f, c, r) => if U64_MAX < rev + 1 then .error .overflow else .ok (f, c, rev + 1, r)

/-- The liquidation reward is at most the cap and at most 5 % of the released atoms; when the
    cap does not bind it is 5 % rounded down, less than one atom below the exact amount. -/
theorem liqReward_bounds (released cap : Nat) :
    liqReward released cap ≤ cap ∧ liqReward released cap * 10000 ≤ released * 500 ∧
      (released * 500 / 10000 ≤ cap → released * 500 < (liqReward released cap + 1) * 10000) := by
  unfold liqReward
  omega

/-- The protective settlement reward is 10 % of the fee claim rounded down, and never more than
    the fee claim. -/
theorem protReward_bounds (fee : Nat) :
    protReward fee * 10000 ≤ fee * 1000 ∧ fee * 1000 < (protReward fee + 1) * 10000 ∧
      protReward fee ≤ fee := by
  unfold protReward
  omega

set_option linter.deprecated false in
/-- A successful liquidation incentive moves the reward from the free atoms to the claims: their
    sum is unchanged, and the reward is the liquidation reward. -/
theorem liquidate_ok {released cap free claims f c r : Nat}
    (h : liquidate released cap free claims = .ok (f, c, r)) :
    r = liqReward released cap ∧ f + r = free ∧ c = claims + r ∧ f + c = free + claims ∧
      c ≤ U64_MAX := by
  unfold liquidate at h
  by_cases h1 : free < liqReward released cap
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    by_cases h2 : U64_MAX < claims + liqReward released cap
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h
      have he := (Prod.mk.inj (Except.ok.inj h))
      obtain ⟨hf, he2⟩ := he
      obtain ⟨hc, hr⟩ := Prod.mk.inj he2
      subst hf hc hr
      omega

set_option linter.deprecated false in
/-- The liquidation incentive answers exactly when the free atoms cover the reward and the claims
    plus the reward fit in 64 bits; otherwise `Underflow` when the free atoms are short, else
    `Overflow`. -/
theorem liquidate_cases (released cap free claims : Nat) :
    (free < liqReward released cap ∧ liquidate released cap free claims = .error .underflow) ∨
    (liqReward released cap ≤ free ∧ U64_MAX < claims + liqReward released cap ∧
      liquidate released cap free claims = .error .overflow) ∨
    (liqReward released cap ≤ free ∧ claims + liqReward released cap ≤ U64_MAX ∧
      liquidate released cap free claims =
        .ok (free - liqReward released cap, claims + liqReward released cap,
          liqReward released cap)) := by
  unfold liquidate
  by_cases h1 : free < liqReward released cap
  · exact Or.inl ⟨h1, if_pos h1⟩
  · rw [if_neg h1]
    by_cases h2 : U64_MAX < claims + liqReward released cap
    · exact Or.inr (Or.inl ⟨by omega, h2, if_pos h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, if_neg h2⟩)

set_option linter.deprecated false in
/-- A successful protective settlement takes the same reward, 10 % of the fee claim rounded down,
    from the fee claim and from the fee ring's next issued cell. -/
theorem protect_ok {fee cell f c r : Nat} (h : protect fee cell = .ok (f, c, r)) :
    r = protReward fee ∧ f + r = fee ∧ c + r = cell := by
  unfold protect at h
  by_cases h1 : cell < protReward fee
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    obtain ⟨hf, he2⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hc, hr⟩ := Prod.mk.inj he2
    have hle := (protReward_bounds fee).2.2
    subst hf hc hr
    omega

set_option linter.deprecated false in
/-- The protective settlement answers exactly when the fee ring's next issued cell covers the
    reward; otherwise `Underflow`. -/
theorem protect_cases (fee cell : Nat) :
    (cell < protReward fee ∧ protect fee cell = .error .underflow) ∨
    (protReward fee ≤ cell ∧
      protect fee cell = .ok (fee - protReward fee, cell - protReward fee, protReward fee)) := by
  unfold protect
  by_cases h1 : cell < protReward fee
  · exact Or.inl ⟨h1, if_pos h1⟩
  · exact Or.inr ⟨by omega, if_neg h1⟩

set_option linter.deprecated false in
/-- A successful terminal liquidation incentive moves the reward as the liquidation incentive
    does and raises the reward revision by one. -/
theorem terminalLiquidate_ok {released cap free claims rev f c v r : Nat}
    (h : terminalLiquidate released cap free claims rev = .ok (f, c, v, r)) :
    liquidate released cap free claims = .ok (f, c, r) ∧ v = rev + 1 ∧ v ≤ U64_MAX := by
  unfold terminalLiquidate at h
  cases hl : liquidate released cap free claims with
  | error e => rw [hl] at h; simp at h
  | ok t =>
    obtain ⟨f', c', r'⟩ := t
    rw [hl] at h
    simp only at h
    by_cases h1 : U64_MAX < rev + 1
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      obtain ⟨hf, h2⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨hc, h3⟩ := Prod.mk.inj h2
      obtain ⟨hv, hr⟩ := Prod.mk.inj h3
      subst hf hc hv hr
      exact ⟨rfl, rfl, by omega⟩

/-- `route_closed_terminal_surplus_vnext` on the finalize plan's next terminal total `total`, next
    backing `backing` and next payable claims `claims`: when the total is not 0 or the backing is
    0 nothing moves (surplus 0); otherwise the whole backing moves to the claims (`Overflow` above
    `2^64 − 1`). The answer is the new backing, the new claims and the surplus. -/
def routeSurplus (total backing claims : Nat) : Except IncErr (Nat × Nat × Nat) :=
  if total ≠ 0 ∨ backing = 0 then .ok (backing, claims, 0)
  else if U64_MAX < claims + backing then .error .overflow
  else .ok (0, claims + backing, backing)

set_option linter.deprecated false in
/-- The surplus route keeps backing plus claims; the surplus is what leaves the backing; with no
    terminal total left, no backing is left. -/
theorem routeSurplus_ok {total backing claims b c s : Nat}
    (h : routeSurplus total backing claims = .ok (b, c, s)) :
    b + c = backing + claims ∧ s + b = backing ∧ (total = 0 → b = 0) := by
  unfold routeSurplus at h
  by_cases h1 : total ≠ 0 ∨ backing = 0
  · rw [if_pos h1] at h
    obtain ⟨hb, h2⟩ := Prod.mk.inj (Except.ok.inj h)
    obtain ⟨hc, hs⟩ := Prod.mk.inj h2
    subst hb hc hs
    refine ⟨rfl, Nat.zero_add _, fun ht => ?_⟩
    rcases h1 with h1 | h1
    · exact absurd ht h1
    · exact h1
  · rw [if_neg h1] at h
    by_cases h2 : U64_MAX < claims + backing
    · rw [if_pos h2] at h; cases h
    · rw [if_neg h2] at h
      obtain ⟨hb, h3⟩ := Prod.mk.inj (Except.ok.inj h)
      obtain ⟨hc, hs⟩ := Prod.mk.inj h3
      subst hb hc hs
      exact ⟨by omega, by omega, fun _ => rfl⟩

set_option linter.deprecated false in
/-- A refused surplus route moves the backing, and the claims plus the backing pass `2^64 − 1`
    (`Overflow`). -/
theorem routeSurplus_error {total backing claims : Nat} {e : IncErr}
    (h : routeSurplus total backing claims = .error e) :
    total = 0 ∧ backing ≠ 0 ∧ U64_MAX < claims + backing ∧ e = .overflow := by
  unfold routeSurplus at h
  by_cases h1 : total ≠ 0 ∨ backing = 0
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    by_cases h2 : U64_MAX < claims + backing
    · rw [if_pos h2] at h
      exact ⟨by omega, by omega, h2, (Except.error.inj h).symm⟩
    · rw [if_neg h2] at h; cases h

end RealSpec.Incentive
