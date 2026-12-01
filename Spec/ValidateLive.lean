/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.SolvencyCheck

/-!
# Hand specification of `validate_live_inactive_unlatched_solvency`

Hand specification of `validate_live_inactive_unlatched_solvency` (accounting/solvency.rs:23,
programs/engine at the program candidate d8a4d29f); nothing here is extracted. The function
encodes the solvency account, checks that it is live, inactive, not frozen, with its four keys
not zero, then checks the shape of its last joint observation (`identityShape`), and returns the
bytes. The answer of the encoder is a parameter: the bytes it writes, or the code of its error.

A hand-written model: `Interface.ValidateLive` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.ValidateLive
open RealSpec.SolvencyCheck

/-- The fields of a solvency account that the check reads, its observation apart: whether its
    status is `Live`, whether its terminal phase is `Inactive`, the slot at which its terminal
    funding was frozen, and whether each of its market, collateral descriptor, descriptor hash and
    market margin keys is 32 zero bytes. -/
structure Live where
  live : Bool
  inactive : Bool
  frozen : Nat
  marketZero : Bool
  descriptorZero : Bool
  hashZero : Bool
  marginZero : Bool

/-- The account is live and inactive, its funding is not frozen, and none of its four keys is
    zero. -/
def Live.ready (s : Live) : Prop :=
  s.live = true ∧ s.inactive = true ∧ s.frozen = 0 ∧ s.marketZero = false ∧
    s.descriptorZero = false ∧ s.hashZero = false ∧ s.marginZero = false

instance (s : Live) : Decidable s.ready := by unfold Live.ready; infer_instance

/-- `validate_live_inactive_unlatched_solvency`: the refusal of the encoder (`enc`); else
    `InvalidAccountData` unless the account is ready; else the refusal of `identityShape` of its
    last joint observation; else the bytes. -/
def validateLive {B : Type} (enc : Except Nat B) (s : Live) (o : Obs) : Except Nat B :=
  match enc with
  | .error c => .error c
  | .ok v =>
    if s.ready then
      match identityShape o with
      | .error c => .error c
      | .ok _ => .ok v
    else .error INVALID_DATA

set_option linter.deprecated false in
/-- An account that passes was encoded to the bytes returned, is ready, and its observation has
    the identity shape. -/
theorem validateLive_ok {B : Type} {enc : Except Nat B} {s : Live} {o : Obs} {v : B}
    (h : validateLive enc s o = .ok v) : enc = .ok v ∧ s.ready ∧ o.identity := by
  unfold validateLive at h
  cases enc with
  | error c => cases h
  | ok w =>
    dsimp only at h
    by_cases hr : s.ready
    · rw [if_pos hr] at h
      unfold identityShape at h
      by_cases hi : o.identity
      · rw [if_pos hi] at h
        dsimp only at h
        cases h
        exact ⟨rfl, hr, hi⟩
      · rw [if_neg hi] at h; cases h
    · rw [if_neg hr] at h; cases h

end RealSpec.ValidateLive
