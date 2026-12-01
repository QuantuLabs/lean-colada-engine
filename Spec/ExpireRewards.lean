/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `candidate_expire_settler_rewards`

Hand specification of `candidate_expire_settler_rewards` (accounting/liquidation.rs:444,
programs/engine at the program candidate d8a4d29f), on integers; nothing here is extracted. A
market margin account holds the settler rewards still pending; once the market is settled and
the solvency account terminal, still collecting, with its funding not frozen, the pending
rewards expire: a part goes back to the backing atoms (the backing delta, taken from the payable
claim atoms), the rest goes to the market creator as surplus. With a closed pool the backing
delta is at most the atoms `atoms_debit_ceil_wide` requires for the terminal positive quote at
the collateral's low price; its answer is a parameter (`debit`: the value, or the code of its
error). The answers of the encoder of the margin account are parameters: `none` when it
encodes, `some c` when it refuses with the error code `c`; on the margin after the expiry, as a
function of the backing delta.

A hand-written model: `Interface.ExpireRewards` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.ExpireRewards

/-- The largest `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- The largest `u32`. -/
def U32_MAX : Nat := 2 ^ 32 - 1

/-- `Overflow`. -/
def OVERFLOW : Nat := 12
/-- `CollateralProfileMismatch`. -/
def PROFILE : Nat := 73
/-- `OperationSequenceMismatch`. -/
def SEQUENCE : Nat := 75
/-- `CollateralConservationViolation`. -/
def CONSERVATION : Nat := 77
/-- `InvalidAccountData`. -/
def INVALID_DATA : Nat := 2 ^ 32 + 2
/-- `ArithmeticOverflow`. -/
def ARITH : Nat := 2 ^ 32 + 3

/-- The fields of a market margin account the expiry reads or writes: the pending settler reward
    atoms, the settlement reward epoch, the market revision, the payable claim atoms, the backing
    atoms, the seed atoms, the allocated user atoms and the recognized raw atoms. -/
structure Margin where
  pending : Nat
  epoch : Nat
  rev : Nat
  claims : Nat
  backing : Nat
  seed : Nat
  alloc : Nat
  recognized : Nat
  deriving DecidableEq, Repr

/-- The atoms of the market that are not free: seed, allocated user, backing and payable claim
    atoms. -/
def nonfree (g : Margin) : Nat := g.seed + g.alloc + g.backing + g.claims

/-- `free_user_atoms_total` at the margin's own recognized raw atoms: `ArithmeticOverflow` when
    the atoms that are not free do not sum below `2^64`; `InvalidAccountData` when they are more
    than the recognized raw atoms; otherwise the recognized raw atoms minus their sum. -/
def free (g : Margin) : Except Nat Nat :=
  if U64_MAX < nonfree g then .error ARITH
  else if g.recognized < nonfree g then .error INVALID_DATA
  else .ok (g.recognized - nonfree g)

/-- The backing delta of the pending rewards `p`: with a closed pool, the refusal of the debit,
    else `p` or, when smaller, the atoms it requires (`u64::MAX` when they do not fit `u64`); with
    an open pool, `p`. -/
def backingDelta (p : Nat) (closed : Bool) (debit : Except Nat Nat) : Except Nat Nat :=
  if closed then
    match debit with
    | .error c => .error c
    | .ok v => .ok (min p (min v U64_MAX))
  else .ok p

/-- The margin after the expiry with the backing delta `d`: no pending settler reward atoms, the
    next epoch, `d` fewer payable claim atoms, `d` more backing atoms and the next revision. -/
def after (g : Margin) (d : Nat) : Margin :=
  { g with
    pending := 0
    epoch := g.epoch + 1
    claims := g.claims - d
    backing := g.backing + d
    rev := g.rev + 1 }

/-- The expiry with the backing delta `d`: `Overflow` when the next epoch is above `2^32 − 1`;
    `CollateralConservationViolation` when `d` is above the payable claim atoms; `Overflow` when
    the backing atoms plus `d` or the next revision is above `2^64 − 1`; then the margin after is
    encoded (`encNew d`), and refused with `CollateralConservationViolation` unless its free atoms
    are those of the margin; otherwise the margin after and the creator surplus, the pending
    rewards minus `d`. -/
def expireWith (g : Margin) (d : Nat) (encNew : Nat → Option Nat) : Except Nat (Margin × Nat) :=
  if U32_MAX < g.epoch + 1 then .error OVERFLOW
  else if g.claims < d then .error CONSERVATION
  else if U64_MAX < g.backing + d then .error OVERFLOW
  else if U64_MAX < g.rev + 1 then .error OVERFLOW
  else match encNew d with
    | some c => .error c
    | none =>
      match free (after g d) with
      | .error c => .error c
      | .ok x =>
        match free g with
        | .error c => .error c
        | .ok y => if x = y then .ok (after g d, g.pending - d) else .error CONSERVATION

/-- `candidate_expire_settler_rewards`. Refused with `CollateralProfileMismatch` unless the margin
    and the solvency account name the same market, incarnation, collateral descriptor and
    descriptor hash (`same`); with `OperationSequenceMismatch` unless the market is settled and
    the solvency account terminal, in its collecting phase, with its funding not frozen
    (`ready`). Then the margin is encoded (`encOld`). Without pending settler reward atoms, the
    refusal of `free_user_atoms_total`, else the margin unchanged and no surplus; with some, the
    refusal of the backing delta, else `expireWith` that delta. -/
def expire (g : Margin) (same ready closed : Bool) (debit : Except Nat Nat) (encOld : Option Nat)
    (encNew : Nat → Option Nat) : Except Nat (Margin × Nat) :=
  if same = false then .error PROFILE
  else if ready = false then .error SEQUENCE
  else match encOld with
    | some c => .error c
    | none =>
      if g.pending = 0 then
        match free g with
        | .error c => .error c
        | .ok _ => .ok (g, 0)
      else
        match backingDelta g.pending closed debit with
        | .error c => .error c
        | .ok d => expireWith g d encNew

/-! ## Properties -/

/-- A backing delta is at most the pending rewards. -/
theorem backingDelta_le {p : Nat} {closed : Bool} {debit : Except Nat Nat} {d : Nat}
    (h : backingDelta p closed debit = .ok d) : d ≤ p := by
  unfold backingDelta at h
  cases closed with
  | false => cases h; exact Nat.le_refl _
  | true =>
    cases debit with
    | error c => cases h
    | ok v => cases h; exact Nat.min_le_left _ _

/-- The free atoms of the margin after the expiry with a backing delta of at most the payable
    claim atoms are those of the margin. -/
theorem free_after {g : Margin} {d : Nat} (hd : d ≤ g.claims) : free (after g d) = free g := by
  have hn : nonfree (after g d) = nonfree g := by
    unfold nonfree after; dsimp only; omega
  unfold free
  rw [hn]
  rfl

set_option linter.deprecated false in
/-- An expiry never pays more than the pending rewards: a successful expiry was made on the
    margin's own market, once ready, on a margin the encoder accepts; the creator surplus is at
    most the pending settler reward atoms, and the rest of them (the backing delta) moves from the
    payable claim atoms to the backing atoms; no settler reward atoms stay pending, and the free
    atoms of the market do not change. Without pending rewards, the margin is unchanged. -/
theorem expire_ok {g n : Margin} {same ready closed : Bool} {debit : Except Nat Nat}
    {encOld : Option Nat} {encNew : Nat → Option Nat} {s : Nat}
    (h : expire g same ready closed debit encOld encNew = .ok (n, s)) :
    same = true ∧ ready = true ∧ encOld = none ∧ s ≤ g.pending ∧
      n.backing = g.backing + (g.pending - s) ∧ n.claims + (g.pending - s) = g.claims ∧
      n.pending = 0 ∧ free n = free g ∧ (g.pending = 0 → n = g ∧ s = 0) := by
  unfold expire at h
  by_cases h1 : same = false
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : ready = false
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  have h1' : same = true := by cases same <;> simp_all
  have h2' : ready = true := by cases ready <;> simp_all
  cases ho : encOld with
  | some c => rw [ho] at h; cases h
  | none =>
    rw [ho] at h
    dsimp only at h
    by_cases h3 : g.pending = 0
    · rw [if_pos h3] at h
      cases hf : free g with
      | error c => rw [hf] at h; cases h
      | ok x =>
        rw [hf] at h
        cases h
        exact ⟨h1', h2', rfl, by omega, by omega, by omega, h3, hf, fun _ => ⟨rfl, rfl⟩⟩
    rw [if_neg h3] at h
    cases hb : backingDelta g.pending closed debit with
    | error c => rw [hb] at h; cases h
    | ok d =>
      rw [hb] at h
      dsimp only at h
      have hdp := backingDelta_le hb
      unfold expireWith at h
      by_cases h4 : U32_MAX < g.epoch + 1
      · rw [if_pos h4] at h; cases h
      rw [if_neg h4] at h
      by_cases h5 : g.claims < d
      · rw [if_pos h5] at h; cases h
      rw [if_neg h5] at h
      by_cases h6 : U64_MAX < g.backing + d
      · rw [if_pos h6] at h; cases h
      rw [if_neg h6] at h
      by_cases h7 : U64_MAX < g.rev + 1
      · rw [if_pos h7] at h; cases h
      rw [if_neg h7] at h
      cases he : encNew d with
      | some c => rw [he] at h; cases h
      | none =>
        rw [he] at h
        dsimp only at h
        cases hx : free (after g d) with
        | error c => rw [hx] at h; cases h
        | ok x =>
          rw [hx] at h
          dsimp only at h
          cases hy : free g with
          | error c => rw [hy] at h; cases h
          | ok y =>
            rw [hy] at h
            dsimp only at h
            by_cases h8 : x = y
            · rw [if_pos h8] at h
              cases h
              refine ⟨h1', h2', rfl, by omega, ?_, ?_, rfl, ?_, fun h9 => absurd h9 h3⟩
              · show g.backing + d = g.backing + (g.pending - (g.pending - d)); omega
              · show g.claims - d + (g.pending - (g.pending - d)) = g.claims; omega
              · rw [hx, h8]
            · rw [if_neg h8] at h; cases h

end RealSpec.ExpireRewards
