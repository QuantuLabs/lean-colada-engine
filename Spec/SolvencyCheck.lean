/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of the checks of `accounting/solvency.rs` on a full close

Specification of checks of `accounting/solvency.rs` at commit d8a4d29f that a full close makes
on the solvency account and its plan: `observation_is_identity_shape` (solvency.rs:4),
`validate_live_liability_candidate` (:41), `u192_lt` (:343), `validate_aggregate_shape` (:388),
and `validate_close_full_solvency_plan_at` (:221) with its live caller
`validate_live_close_full_solvency_plan` (:192). Amounts are integers; a refusal is the code of
its error.

A hand-written model: `Interface.SolvencyCheck` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.SolvencyCheck

/-- `InvalidAccountData`. -/
def INVALID_DATA : Nat := 2 ^ 32 + 2
/-- `MAX_GROSS_ENTRY_NOTIONAL` (accounting/mod.rs:36). -/
def MAX_ENTRY : Nat := 2 ^ 44

/-- A 192-bit number from its three 64-bit limbs, least significant first. -/
def u192 (l0 l1 l2 : Nat) : Nat := l0 + l1 * 2 ^ 64 + l2 * 2 ^ 128

/-- The fields of a joint observation that `observation_is_identity_shape` reads: the two
    collateral input snapshot revisions, the two collateral observation slots, the
    materialization slot, whether the ordered input hash is 32 zero bytes, the collateral and the
    ordinary snapshot revisions, the collateral and the ordinary valid-until slots, and the two
    bounds of the collateral price. -/
structure Obs where
  input0 : Nat
  input1 : Nat
  slot0 : Nat
  slot1 : Nat
  materialization : Nat
  viaZero : Bool
  collateralRevision : Nat
  ordinaryRevision : Nat
  collateralValidUntil : Nat
  ordinaryValidUntil : Nat
  pLo : Nat
  pHi : Nat

/-- The identity shape: no collateral input, observation or materialization slot, a zero ordered
    input hash, the collateral revision and valid-until slot equal to the ordinary snapshot's, and
    a collateral price that is one point, not 0. -/
def Obs.identity (o : Obs) : Prop :=
  o.input0 = 0 ∧ o.input1 = 0 ∧ o.slot0 = 0 ∧ o.slot1 = 0 ∧ o.materialization = 0 ∧
    o.viaZero = true ∧ o.collateralRevision = o.ordinaryRevision ∧
    o.collateralValidUntil = o.ordinaryValidUntil ∧ o.pLo ≠ 0 ∧ o.pLo = o.pHi

instance (o : Obs) : Decidable o.identity := by unfold Obs.identity; infer_instance

/-- `observation_is_identity_shape`: `InvalidAccountData` unless the observation has the identity
    shape. -/
def identityShape (o : Obs) : Except Nat Unit :=
  if o.identity then .ok () else .error INVALID_DATA

/-- `validate_aggregate_shape` on the floor base, the entry notional, the funding product (a
    192-bit value) and the obligation count: `InvalidAccountData` when the entry notional is above
    `2^44`, when exactly one of the count and the notional is 0, when the count is above the
    notional, when the base is above the notional times `2^64`, or when the funding product is not
    0 and not below the notional times `2^127`. -/
def aggregateShape (base entry funding count : Nat) : Except Nat Unit :=
  if MAX_ENTRY < entry ∨ (count = 0 ∧ entry ≠ 0) ∨ (count ≠ 0 ∧ entry = 0) ∨ entry < count ∨
      entry * 2 ^ 64 < base then .error INVALID_DATA
  else if entry * 2 ^ 127 ≤ funding ∧ funding ≠ 0 then .error INVALID_DATA
  else .ok ()

/-- `validate_live_liability_candidate`: the refusal of `validate_aggregate_shape` on the
    candidate's aggregates, else `InvalidAccountData` when exactly one of the obligation count and
    the open positive liability upper bound is 0. -/
def liabilityShape (base entry funding count upper : Nat) : Except Nat Unit :=
  match aggregateShape base entry funding count with
  | .error c => .error c
  | .ok () =>
    if (count = 0 ∧ upper ≠ 0) ∨ (count ≠ 0 ∧ upper = 0) then .error INVALID_DATA else .ok ()

/-- An accepted aggregate: the entry notional at most `2^44`, the count 0 exactly when the
    notional is, the count at most the notional, the base at most the notional times `2^64`, and
    the funding product 0 or below the notional times `2^127`. -/
theorem aggregateShape_ok {base entry funding count : Nat}
    (h : aggregateShape base entry funding count = .ok ()) :
    entry ≤ MAX_ENTRY ∧ (count = 0 ↔ entry = 0) ∧ count ≤ entry ∧ base ≤ entry * 2 ^ 64 ∧
      (funding = 0 ∨ funding < entry * 2 ^ 127) := by
  unfold aggregateShape at h
  split at h
  · cases h
  next h0 =>
  split at h
  · cases h
  next h1 =>
  simp only [MAX_ENTRY] at h0 ⊢
  refine ⟨by omega, ⟨fun _ => by omega, fun _ => by omega⟩, by omega, by omega, by omega⟩

/-- `ColadaError::StateVersionMismatch`. -/
def STATE_VERSION : Nat := 35
/-- `ColadaError::Overflow`. -/
def OVERFLOW : Nat := 12
/-- The largest `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- The fields of the solvency account that `validate_close_full_solvency_plan_at` reads besides
    its last joint observation: whether it is `Live`, whether its terminal phase is `Inactive`, the
    slot its terminal funding was frozen at, whether its market, collateral descriptor, descriptor
    hash and market margin are all non-zero, its funding state revision, last funding accrual
    slot, cumulative funding index and pre-division remainder, and its solvency revision. -/
structure Solv where
  live : Bool
  inactive : Bool
  frozenAt : Nat
  keysSet : Bool
  fundingRevision : Nat
  accrualSlot : Nat
  index : Int
  remainder : Int
  revision : Nat

/-- The fields of a funding accrual candidate: its funding state revision, cumulative funding
    index, last funding accrual slot, pre-division remainder, and whether it changed. -/
structure Fund where
  revision : Nat
  index : Int
  accrualSlot : Nat
  remainder : Int
  changed : Bool

/-- The funding state revision a candidate must carry: the account's plus one when the funding
    changed, the account's otherwise. -/
def fundingTarget (s : Solv) (f : Fund) : Nat :=
  if f.changed = true then s.fundingRevision + 1 else s.fundingRevision

/-- `validate_close_full_solvency_plan_at` on a solvency account `s` with its last joint
    observation `last`, the observation `o` whose represented funding revision is `represented`,
    the funding candidate `f`, the answer `liab` of `validate_live_liability_candidate` on the
    plan's live liability, the plan's next solvency revision and the accrual slot, with the tests
    of the Rust in their order: `InvalidAccountData` unless the account is `Live`, `Inactive`, not
    frozen and with its four keys set; then the refusal of the first shape check that refuses
    (the last joint observation, the live liability, the observation); `Overflow` when the
    funding changed and the account's funding revision is `u64::MAX`; `StateVersionMismatch` when
    a funding or accrual test fails; `Overflow` when the solvency revision is `u64::MAX`; and
    `StateVersionMismatch` when the plan's next solvency revision is not the account's plus
    one. -/
def closeAt (s : Solv) (last o : Obs) (represented : Nat) (f : Fund) (liab : Except Nat Unit)
    (planRevision accrualSlot : Nat) : Except Nat Unit :=
  if s.live = false ∨ s.inactive = false ∨ s.frozenAt ≠ 0 ∨ s.keysSet = false then
    .error INVALID_DATA
  else match identityShape last, liab, identityShape o with
  | .error c, _, _ => .error c
  | .ok (), .error c, _ => .error c
  | .ok (), .ok (), .error c => .error c
  | .ok (), .ok (), .ok () =>
    if f.changed = true ∧ U64_MAX < s.fundingRevision + 1 then .error OVERFLOW
    else if f.revision ≠ fundingTarget s f then .error STATE_VERSION
    else if f.accrualSlot < s.accrualSlot then .error STATE_VERSION
    else if f.changed = false ∧ f.index ≠ s.index then .error STATE_VERSION
    else if f.changed = false ∧ f.accrualSlot ≠ s.accrualSlot then .error STATE_VERSION
    else if f.changed = false ∧ f.remainder ≠ s.remainder then .error STATE_VERSION
    else if f.changed = true ∧ f.accrualSlot = s.accrualSlot then .error STATE_VERSION
    else if ¬ (-8999 ≤ f.remainder ∧ f.remainder ≤ 8999) then .error STATE_VERSION
    else if represented ≠ f.revision then .error STATE_VERSION
    else if accrualSlot ≠ f.accrualSlot then .error STATE_VERSION
    else if U64_MAX < s.revision + 1 then .error OVERFLOW
    else if planRevision ≠ s.revision + 1 then .error STATE_VERSION
    else .ok ()

/-- A test that refuses: an `if` that returns an error when its condition holds returns `.ok ()`
    only if its condition fails and its `else` branch returns `.ok ()`. -/
theorem ite_error_ok {p : Prop} [Decidable p] {x : Nat} {b : Except Nat Unit}
    (h : (if p then .error x else b) = .ok ()) : ¬ p ∧ b = .ok () := by
  by_cases hp : p
  · rw [if_pos hp] at h; cases h
  · rw [if_neg hp] at h; exact ⟨hp, h⟩

/-- An accepted close check: every test of `closeAt` passes. -/
theorem closeAt_ok {s : Solv} {last o : Obs} {represented : Nat} {f : Fund}
    {liab : Except Nat Unit} {planRevision accrualSlot : Nat}
    (h : closeAt s last o represented f liab planRevision accrualSlot = .ok ()) :
    s.live = true ∧ s.inactive = true ∧ s.frozenAt = 0 ∧ s.keysSet = true ∧ last.identity ∧
      liab = .ok () ∧ o.identity ∧ f.revision = fundingTarget s f ∧
      s.accrualSlot ≤ f.accrualSlot ∧
      (f.changed = false → f.index = s.index ∧ f.accrualSlot = s.accrualSlot ∧
        f.remainder = s.remainder) ∧
      (f.changed = true → f.accrualSlot ≠ s.accrualSlot) ∧
      -8999 ≤ f.remainder ∧ f.remainder ≤ 8999 ∧ represented = f.revision ∧
      accrualSlot = f.accrualSlot ∧ planRevision = s.revision + 1 := by
  unfold closeAt at h
  by_cases h0 : s.live = false ∨ s.inactive = false ∨ s.frozenAt ≠ 0 ∨ s.keysSet = false
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  have hl : last.identity := Decidable.byContradiction fun hn => by
    simp [identityShape, hn] at h
  have hb : liab = .ok () := by
    cases liab with
    | error c => simp [identityShape, hl] at h
    | ok u => rfl
  have ho : o.identity := Decidable.byContradiction fun hn => by
    simp [identityShape, hl, hb, hn] at h
  have e1 : identityShape last = .ok () := if_pos hl
  have e2 : identityShape o = .ok () := if_pos ho
  rw [e1, e2, hb] at h
  dsimp only at h
  obtain ⟨c1, h⟩ := ite_error_ok h
  obtain ⟨c2, h⟩ := ite_error_ok h
  obtain ⟨c3, h⟩ := ite_error_ok h
  obtain ⟨c4, h⟩ := ite_error_ok h
  obtain ⟨c5, h⟩ := ite_error_ok h
  obtain ⟨c6, h⟩ := ite_error_ok h
  obtain ⟨c7, h⟩ := ite_error_ok h
  obtain ⟨c8, h⟩ := ite_error_ok h
  obtain ⟨c9, h⟩ := ite_error_ok h
  obtain ⟨c10, h⟩ := ite_error_ok h
  obtain ⟨c11, h⟩ := ite_error_ok h
  obtain ⟨c12, h⟩ := ite_error_ok h
  have hlive : s.live = true := by
    cases e : s.live
    · exact absurd (Or.inl e) h0
    · rfl
  have hin : s.inactive = true := by
    cases e : s.inactive
    · exact absurd (Or.inr (Or.inl e)) h0
    · rfl
  have hk : s.keysSet = true := by
    cases e : s.keysSet
    · exact absurd (Or.inr (Or.inr (Or.inr e))) h0
    · rfl
  have hz : s.frozenAt = 0 := Decidable.byContradiction fun hn => h0 (Or.inr (Or.inr (Or.inl hn)))
  refine ⟨hlive, hin, hz, hk, hl, hb, ho, Decidable.byContradiction c2, Nat.not_lt.mp c3,
    fun hc => ⟨?_, ?_, ?_⟩, fun hc he => c7 ⟨hc, he⟩, ?_, ?_,
    Decidable.byContradiction c9, Decidable.byContradiction c10, Decidable.byContradiction c12⟩
  · exact Decidable.byContradiction fun hn => c4 ⟨hc, hn⟩
  · exact Decidable.byContradiction fun hn => c5 ⟨hc, hn⟩
  · exact Decidable.byContradiction fun hn => c6 ⟨hc, hn⟩
  · exact (Decidable.byContradiction fun hn => c8 fun hr => hn hr.1)
  · exact (Decidable.byContradiction fun hn => c8 fun hr => hn hr.2)

/-- A plan whose next solvency revision is not the account's plus one is refused. -/
theorem closeAt_revision {s : Solv} {last o : Obs} {represented : Nat} {f : Fund}
    {liab : Except Nat Unit} {planRevision accrualSlot : Nat}
    (hr : planRevision ≠ s.revision + 1) :
    closeAt s last o represented f liab planRevision accrualSlot ≠ .ok () :=
  fun h => hr (closeAt_ok h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end RealSpec.SolvencyCheck
