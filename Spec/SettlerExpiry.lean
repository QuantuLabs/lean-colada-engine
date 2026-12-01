/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the settler reward exits of `accounting/liquidation.rs`

Hand specification of the settler reward exits of `accounting/liquidation.rs` (programs/engine at
the program candidate d8a4d29f): `candidate_reclassify_frozen_settler_rewards`
(liquidation.rs:423), on integers; nothing here is extracted. A market margin account holds the
settler rewards still pending; once the market is settled and its terminal claims are ready, the
pending rewards go to the market creator as surplus. The answers of the encoder of the margin
account, on the margin and on the candidate, are parameters: `none` when it encodes, `some c`
when it refuses with the error code `c`.

A hand-written model: `Interface.SettlerExpiry` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.SettlerExpiry

/-- The largest `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- The largest `u32`. -/
def U32_MAX : Nat := 2 ^ 32 - 1

/-- The code of `ColadaError::CollateralProfileMismatch` (73). -/
def PROFILE : Nat := 73
/-- The code of `ColadaError::OperationSequenceMismatch` (75). -/
def SEQUENCE : Nat := 75
/-- The code of `ColadaError::Overflow` (12). -/
def OVERFLOW : Nat := 12

/-- The fields of a market margin account these functions read or write: the pending settler
    reward atoms, the settlement reward epoch and the market revision. -/
structure Margin where
  pending : Nat
  epoch : Nat
  rev : Nat
  deriving DecidableEq, Repr

/-- `candidate_reclassify_frozen_settler_rewards`. Refused with `CollateralProfileMismatch` unless
    the margin and the solvency account name the same market, incarnation, collateral descriptor
    and descriptor hash (`same`); with `OperationSequenceMismatch` unless the market is settled, the
    solvency account terminal, in its claims-ready phase, with its funding frozen (`ready`), and
    some settler reward atoms are pending. Then the margin is encoded (`encOld`); the candidate has
    no pending settler reward atoms, the next settlement reward epoch (`Overflow` above `2^32 − 1`)
    and the next market revision (`Overflow` above `2^64 − 1`), and is encoded (`encNew`). The
    creator surplus is the pending settler reward atoms. -/
def reclassify (m : Margin) (same ready : Bool) (encOld encNew : Option Nat) :
    Except Nat (Margin × Nat) :=
  if same = false then .error PROFILE
  else if ready = false ∨ m.pending = 0 then .error SEQUENCE
  else match encOld with
    | some c => .error c
    | none =>
      if U32_MAX < m.epoch + 1 then .error OVERFLOW
      else if U64_MAX < m.rev + 1 then .error OVERFLOW
      else match encNew with
        | some c => .error c
        | none => .ok ({ pending := 0, epoch := m.epoch + 1, rev := m.rev + 1 }, m.pending)

/-! ## Properties -/

set_option linter.deprecated false in
/-- A successful reclassification was made on the margin's own market, once it was ready, with
    some pending settler reward atoms; the creator surplus is exactly those atoms, the candidate
    has none pending, and its epoch and revision grow by one. -/
theorem reclassify_ok {m n : Margin} {same ready : Bool} {encOld encNew : Option Nat}
    {surplus : Nat} (h : reclassify m same ready encOld encNew = .ok (n, surplus)) :
    same = true ∧ ready = true ∧ 0 < m.pending ∧ encOld = none ∧ encNew = none ∧
    surplus = m.pending ∧ n.pending = 0 ∧ n.epoch = m.epoch + 1 ∧ n.rev = m.rev + 1 := by
  unfold reclassify at h
  by_cases h1 : same = false
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : ready = false ∨ m.pending = 0
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  cases ho : encOld with
  | some c => rw [ho] at h; cases h
  | none =>
    rw [ho] at h
    dsimp only at h
    by_cases h3 : U32_MAX < m.epoch + 1
    · rw [if_pos h3] at h; cases h
    rw [if_neg h3] at h
    by_cases h4 : U64_MAX < m.rev + 1
    · rw [if_pos h4] at h; cases h
    rw [if_neg h4] at h
    cases hn : encNew with
    | some c => rw [hn] at h; cases h
    | none =>
      rw [hn] at h
      cases h
      have hs : same = true := by cases same <;> simp_all
      have hr : ready = true := by cases ready <;> simp_all
      exact ⟨hs, hr, by omega, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A reclassification never hands out more than the pending settler reward atoms, and refuses
    when none are pending. -/
theorem reclassify_surplus_le {m n : Margin} {same ready : Bool} {encOld encNew : Option Nat}
    {surplus : Nat} (h : reclassify m same ready encOld encNew = .ok (n, surplus)) :
    surplus ≤ m.pending := by
  obtain ⟨-, -, -, -, -, hs, -⟩ := reclassify_ok h
  omega

end RealSpec.SettlerExpiry
