/-
  Specification of checks of `accounting/solvency.rs` at commit d8a4d29f that a full close makes
  on the solvency account and its plan: `observation_is_identity_shape` (solvency.rs:4),
  `validate_live_liability_candidate` (:41), `u192_lt` (:343) and `validate_aggregate_shape`
  (:388). Amounts are integers; a refusal is the code of its error.
-/
module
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

end RealSpec.SolvencyCheck
