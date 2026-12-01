/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of the LP pool accounting (module copy)

Module copy of the hand specification `Spec/Pool.lean`
(the LP pool accounting, `accounting/pool.rs`, and `free_user_atoms_total`),
for the Lean `module` proofs: the same declarations word for word, in the namespace
`RealSpec.PoolM`.

A hand-written model: `Interface.Pool` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.PoolM

/-- Errors of the pool functions. -/
inductive PoolError where
  | invalidArgument
  | invalidAccountData
  | arithmeticOverflow
  | overflow
  | underflow
  | minimumOutNotMet

/-- The pool fields of a margin account. -/
structure Margin where
  active : Bool
  seed : Nat
  backing : Nat
  claims : Nat
  recognized : Nat
  revision : Nat
  allocated : Nat

/-- Atoms of the margin account that are not free: seed, allocations, backing, payable claims. -/
def nonFree (m : Margin) : Nat := m.seed + m.allocated + m.backing + m.claims

/-- `free_user_atoms_total` (state/accounts.rs:391): the recognized atoms that are not seed,
    allocations, backing or payable claims; refused when the vault holds fewer atoms than the
    recognized ones, when the non-free sum leaves `u64`, or when it exceeds the recognized atoms. -/
def freeUserAtoms (m : Margin) (vault : Nat) : Except PoolError Nat :=
  if vault < m.recognized then .error .invalidAccountData
  else if 2 ^ 64 ≤ nonFree m then .error .arithmeticOverflow
  else if m.recognized < nonFree m then .error .invalidAccountData
  else .ok (m.recognized - nonFree m)

/-- `pool_lp_fee_claim_delta` (accounting/pool.rs:83): `⌊shares · delta / 2^64⌋`, refused when the
    product leaves `u128`. -/
def feeClaimDelta (shares delta : Nat) : Except PoolError Nat :=
  if 2 ^ 128 ≤ shares * delta then .error .overflow else .ok (shares * delta / 2 ^ 64)

/-- Shares minted for a capital contribution: `⌊capital · supply / denominator⌋`. -/
def minted (capital supply denominator : Nat) : Nat := capital * supply / denominator

/-- The account after a capital contribution: backing and recognized atoms up by `capital`, revision
    up by one. -/
def addCapital (m : Margin) (capital : Nat) : Margin :=
  ⟨m.active, m.seed, m.backing + capital, m.claims, m.recognized + capital,
      m.revision + 1, m.allocated⟩

/-- `vnext_pool_add` (accounting/pool.rs:14): for an active market and non-zero capital, supply and
    denominator, mints `minted` shares (refused below `minOut` or at zero), adds the capital to the
    backing and recognized atoms, bumps the revision, then requires the free-atoms reading to
    answer on the new account. -/
def poolAdd (m : Margin) (capital supply minOut denominator : Nat) : Except PoolError
    (Margin × Nat) :=
  if m.active = false ∨ capital = 0 ∨ denominator = 0 ∨ supply = 0 then .error .invalidArgument
  else if 2 ^ 64 ≤ minted capital supply denominator then .error .overflow
  else if minted capital supply denominator = 0 ∨ minted capital supply denominator < minOut then
    .error .minimumOutNotMet
  else if 2 ^ 64 ≤ m.backing + capital ∨ 2 ^ 64 ≤ m.recognized + capital ∨ 2 ^ 64 ≤ m.revision + 1
  then .error .overflow
  else
    match freeUserAtoms (addCapital m capital) (m.recognized + capital) with
    | .error e => .error e
    | .ok _ => .ok (addCapital m capital, minted capital supply denominator)

set_option linter.deprecated false in
/-- A successful add never issues more shares than the contribution's exact proportion, misses it
    by less than one share, mints at least `max 1 minOut`, moves exactly `capital` into backing and
    recognized atoms, and leaves the free user atoms of the account unchanged. -/
theorem poolAdd_ok {m m' : Margin} {capital supply minOut denominator k : Nat}
    (h : poolAdd m capital supply minOut denominator = .ok (m', k)) :
    k * denominator ≤ capital * supply ∧ capital * supply < (k + 1) * denominator ∧
    1 ≤ k ∧ minOut ≤ k ∧
    m'.backing = m.backing + capital ∧ m'.recognized = m.recognized + capital ∧
    m'.revision = m.revision + 1 ∧ m'.seed = m.seed ∧ m'.claims = m.claims ∧
    m'.allocated = m.allocated ∧ m'.active = m.active ∧
    freeUserAtoms m m.recognized = .ok (m.recognized - nonFree m) ∧
    freeUserAtoms m' m'.recognized = .ok (m.recognized - nonFree m) := by
  unfold poolAdd at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  split at h
  · cases h
  rename_i h3
  split at h
  · cases h
  rename_i h4
  have hd : 0 < denominator := by omega
  generalize hf : freeUserAtoms _ _ = f at h
  cases f with
  | error e => cases h
  | ok v =>
    cases h
    unfold freeUserAtoms nonFree addCapital at hf ⊢
    simp only at hf ⊢
    have hnf : ¬ (m.recognized + capital < m.recognized + capital) := Nat.lt_irrefl _
    rw [if_neg hnf] at hf
    by_cases ho : 2 ^ 64 ≤ m.seed + m.allocated + (m.backing + capital) + m.claims
    · rw [if_pos ho] at hf; cases hf
    rw [if_neg ho] at hf
    by_cases hr : m.recognized + capital < m.seed + m.allocated + (m.backing + capital) + m.claims
    · rw [if_pos hr] at hf; cases hf
    rw [if_neg hr] at hf
    have e1 := Nat.div_mul_le_self (capital * supply) denominator
    have e2 := Nat.lt_div_mul_add (a := capital * supply) hd
    refine ⟨e1, ?_, by unfold minted at h3 ⊢; omega,
        by unfold minted at h3 ⊢; omega, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_, ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]; exact e2
    · rw [if_neg (Nat.lt_irrefl _), if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (Nat.lt_irrefl _), if_neg ho, if_neg hr]
      congr 1; omega

/-- `vnext_pool_close` (accounting/pool.rs:59); `closable`: the account is active or settled. -/
def poolClose (m : Margin) (closable : Bool) (pending : Nat) : Except PoolError Margin :=
  if closable = false ∨ m.seed ≠ 0 ∨ m.allocated ≠ 0 ∨ m.claims ≠ pending
      then .error .invalidAccountData
  else
    match freeUserAtoms m m.recognized with
    | .error e => .error e
    | .ok f =>
      if f ≠ 0 then .error .invalidAccountData
      else if 2 ^ 64 ≤ m.backing + pending then .error .overflow
      else if m.recognized < m.backing + pending then .error .underflow
      else if 2 ^ 64 ≤ m.revision + 1 then .error .overflow
      else .ok ⟨m.active, m.seed, 0, 0, m.recognized - (m.backing + pending),
          m.revision + 1, m.allocated⟩

theorem freeUserAtoms_ok {m : Margin} {v x : Nat} (h : freeUserAtoms m v = .ok x) :
    m.recognized ≤ v ∧ nonFree m < 2 ^ 64 ∧ nonFree m ≤ m.recognized ∧
        x = m.recognized - nonFree m := by
  unfold freeUserAtoms at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  refine ⟨by omega, by omega, by omega, rfl⟩

/-- A successful close is on a closable account whose recognized atoms are exactly backing plus
    pending fees; it zeroes backing, claims and recognized atoms and bumps the revision (so its
    overflow and underflow refusals on `backing + pending` never fire). -/
theorem poolClose_ok {m m' : Margin} {cl : Bool} {pending : Nat}
    (h : poolClose m cl pending = .ok m') :
    cl = true ∧ m.recognized = m.backing + pending ∧ m'.recognized = 0 ∧ m'.backing = 0 ∧
    m'.claims = 0 ∧ m'.revision = m.revision + 1 := by
  unfold poolClose at h
  split at h
  · cases h
  rename_i h0
  simp only [not_or, ne_eq, Decidable.not_not] at h0
  obtain ⟨hcl, hs, ha, hc⟩ := h0
  generalize hf : freeUserAtoms m m.recognized = f at h
  cases f with
  | error e => cases h
  | ok x =>
    obtain ⟨_, hnf, hle, hx⟩ := freeUserAtoms_ok hf
    unfold nonFree at hnf hle hx
    dsimp only at h
    split at h
    · cases h
    rename_i hx0
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    refine ⟨by simpa using hcl, by omega, ?_, rfl, rfl, rfl⟩
    show m.recognized - (m.backing + pending) = 0
    omega

end RealSpec.PoolM
