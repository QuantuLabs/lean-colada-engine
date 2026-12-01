/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `candidate_open_allocation`

Hand specification of `candidate_open_allocation` (accounting/position.rs:129, programs/engine at
the program candidate d8a4d29f) and of the vault ledger check it makes, `validate_vault_ledger`
(accounting/mod.rs:352), on integers; nothing here is extracted. An Open moves atoms of a trader
bucket from its free atoms to its allocation, and adds them to the market's allocated user atoms.
A refusal is the code of its error.

A hand-written model: `Interface.OpenAllocation` and `Interface.RingClaim` state the equality of the
extracted functions with it.
-/

@[expose] public section

namespace RealSpec.OpenAllocation

/-- The largest `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- `Overflow`. -/
def OVERFLOW : Nat := 12
/-- `InsufficientBalance`. -/
def BALANCE : Nat := 22
/-- `CollateralProfileMismatch`. -/
def PROFILE : Nat := 73
/-- `CollateralLedgerMismatch`. -/
def LEDGER : Nat := 74
/-- `OperationSequenceMismatch`. -/
def SEQUENCE : Nat := 75
/-- `CollateralAllocationMismatch`. -/
def ALLOCATION : Nat := 76
/-- `MarketBadDebt`. -/
def BAD_DEBT : Nat := 118

/-- The fields of a market margin account the allocation reads or writes: whether its lifecycle
    is `Active`, its bad debt, its recognized raw atoms, its seed, allocated user, backing and
    payable claim atoms, and its revision. -/
structure Margin where
  active : Bool
  badDebt : Nat
  recognized : Nat
  seed : Nat
  alloc : Nat
  backing : Nat
  claims : Nat
  rev : Nat
  deriving DecidableEq, Repr

/-- The fields of a trader bucket the allocation reads or writes: its free atoms, its allocated
    atoms, its count of open unsettled positions and its revision. -/
structure Bucket where
  free : Nat
  allocated : Nat
  count : Nat
  rev : Nat
  deriving DecidableEq, Repr

/-- The atoms of the market that are not free: seed, allocated user, backing and payable claim
    atoms. -/
def nonfree (g : Margin) : Nat := g.seed + g.alloc + g.backing + g.claims

/-- `validate_vault_ledger`: `CollateralLedgerMismatch` when the vault holds fewer raw atoms than
    the market recognizes; `Overflow` when the atoms that are not free do not sum below `2^64`;
    `CollateralLedgerMismatch` when they are more than the recognized raw atoms; otherwise the free
    atoms of the market, the recognized raw atoms minus those that are not free. -/
def marketFree (g : Margin) (vault : Nat) : Except Nat Nat :=
  if vault < g.recognized then .error LEDGER
  else if U64_MAX < nonfree g then .error OVERFLOW
  else if g.recognized < nonfree g then .error LEDGER
  else .ok (g.recognized - nonfree g)

/-- `candidate_open_allocation` of `a` atoms. Refused with `CollateralProfileMismatch` unless the
    margin and the bucket name the same market, incarnation, collateral descriptor and descriptor
    hash (`same`); with `OperationSequenceMismatch` unless the market is `Active`; with
    `MarketBadDebt` when it has bad debt; with the refusal of `validate_vault_ledger`; with
    `CollateralAllocationMismatch` when the bucket already has allocated atoms or an open unsettled
    position; with `InsufficientBalance` when `a` is 0 or above the bucket's free atoms or the
    market's free atoms; with `Overflow` when the market's allocated user atoms plus `a`, its
    revision plus one, or the bucket's revision plus one is above `2^64 − 1`. Otherwise the
    margin with `a` more allocated user atoms and the next revision, the bucket with `a` fewer free
    atoms, `a` allocated atoms, one open unsettled position and the next revision, and `a`. -/
def openAllocation (g : Margin) (t : Bucket) (same : Bool) (vault a : Nat) :
    Except Nat (Margin × Bucket × Nat) :=
  if same = false then .error PROFILE
  else if g.active = false then .error SEQUENCE
  else if g.badDebt ≠ 0 then .error BAD_DEBT
  else match marketFree g vault with
    | .error c => .error c
    | .ok f =>
      if t.allocated ≠ 0 ∨ t.count ≠ 0 then .error ALLOCATION
      else if a = 0 ∨ t.free < a ∨ f < a then .error BALANCE
      else if U64_MAX < g.alloc + a then .error OVERFLOW
      else if U64_MAX < g.rev + 1 then .error OVERFLOW
      else if U64_MAX < t.rev + 1 then .error OVERFLOW
      else .ok ({ g with alloc := g.alloc + a, rev := g.rev + 1 },
        { t with free := t.free - a, allocated := a, count := 1, rev := t.rev + 1 }, a)

/-! ## Properties -/

set_option linter.deprecated false in
/-- A successful allocation of `a` atoms: the margin and the bucket name the same market, which is
    `Active` without bad debt; the bucket had no allocated atoms and no open unsettled position;
    `a` is at least 1 and at most the bucket's free atoms and the market's free atoms; the bucket
    keeps the rest of its free atoms and allocates `a`; the market's allocated user atoms grow by
    `a`. -/
theorem openAllocation_ok {g : Margin} {t : Bucket} {same : Bool} {vault a : Nat}
    {g' : Margin} {t' : Bucket} {k : Nat}
    (h : openAllocation g t same vault a = .ok (g', t', k)) :
    ∃ f, marketFree g vault = .ok f ∧ same = true ∧ g.active = true ∧ g.badDebt = 0 ∧
      t.allocated = 0 ∧ t.count = 0 ∧ 0 < a ∧ a ≤ t.free ∧ a ≤ f ∧ k = a ∧
      t'.free = t.free - a ∧ t'.allocated = a ∧ t'.count = 1 ∧ t'.rev = t.rev + 1 ∧
      g' = { g with alloc := g.alloc + a, rev := g.rev + 1 } := by
  unfold openAllocation at h
  by_cases h1 : same = false
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : g.active = false
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  by_cases h3 : g.badDebt ≠ 0
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h
  cases hf : marketFree g vault with
  | error c => rw [hf] at h; cases h
  | ok f =>
    rw [hf] at h
    dsimp only at h
    by_cases h4 : t.allocated ≠ 0 ∨ t.count ≠ 0
    · rw [if_pos h4] at h; cases h
    rw [if_neg h4] at h
    by_cases h5 : a = 0 ∨ t.free < a ∨ f < a
    · rw [if_pos h5] at h; cases h
    rw [if_neg h5] at h
    by_cases h6 : U64_MAX < g.alloc + a
    · rw [if_pos h6] at h; cases h
    rw [if_neg h6] at h
    by_cases h7 : U64_MAX < g.rev + 1
    · rw [if_pos h7] at h; cases h
    rw [if_neg h7] at h
    by_cases h8 : U64_MAX < t.rev + 1
    · rw [if_pos h8] at h; cases h
    rw [if_neg h8] at h
    cases h
    refine ⟨f, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · cases same <;> simp_all
    · cases hg : g.active <;> simp_all
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

set_option linter.deprecated false in
/-- The free atoms of the market after a successful allocation of `a` atoms, at the same vault
    balance below `2^64`, are its free atoms before, minus `a`. -/
theorem marketFree_after {g : Margin} {t : Bucket} {same : Bool} {vault a : Nat}
    {g' : Margin} {t' : Bucket} {k : Nat} (hv : vault ≤ U64_MAX)
    (h : openAllocation g t same vault a = .ok (g', t', k)) :
    ∃ f, marketFree g vault = .ok f ∧ marketFree g' vault = .ok (f - a) := by
  obtain ⟨f, hf, -, -, -, -, -, -, -, haf, -, -, -, -, -, hg⟩ := openAllocation_ok h
  refine ⟨f, hf, ?_⟩
  subst hg
  unfold marketFree at hf ⊢
  unfold nonfree at hf ⊢
  dsimp only
  by_cases h1 : vault < g.recognized
  · rw [if_pos h1] at hf; cases hf
  rw [if_neg h1] at hf
  by_cases h2 : U64_MAX < g.seed + g.alloc + g.backing + g.claims
  · rw [if_pos h2] at hf; cases hf
  rw [if_neg h2] at hf
  by_cases h3 : g.recognized < g.seed + g.alloc + g.backing + g.claims
  · rw [if_pos h3] at hf; cases hf
  rw [if_neg h3] at hf
  cases hf
  rw [if_neg h1, if_neg (by omega), if_neg (by omega)]
  congr 1
  omega

end RealSpec.OpenAllocation
