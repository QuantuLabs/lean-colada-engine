/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.SolvencyHelpers

/-!
# Interface of the seven checks of `MarketSolvencyVNext::validate_intrinsic`

The extracted helpers `solvency_scalars_ok`, `solvency_uninitialized_ok`, `solvency_funded_ok`,
`solvency_side_ok`, `solvency_secure_ok`, `solvency_capacity_ok` and `solvency_phase_ok`
(`programs/engine/src/state/accounts.rs:762-883`, program commit 5b65de6c, engine tree 35112c97)
with their signatures as Aeneas gives them, and the statement each one answers on every account:
its specification of `Spec.SolvencyHelpers` on the account's fields.

The account type is abstract, read through `fields` as `Interface.SolvencyCodec.Fields`. This
file states; the proofs on the extraction are elsewhere. It says nothing of the callers of the
helpers beyond `Spec.SolvencyHelpers.solvencyOk_eq_helpers`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SolvencyHelpers
open Spec.SolvencyHelpers

/-- The account type `S` of the extraction (`MarketSolvencyVNext`), its reading `fields`, and
    the seven extracted helpers, each taking the account and answering a boolean. -/
structure Model where
  S : Type
  fields : S → SolvencyCodec.Fields
  solvency_scalars_ok : S → Result Bool
  solvency_uninitialized_ok : S → Result Bool
  solvency_funded_ok : S → Result Bool
  solvency_side_ok : S → Result Bool
  solvency_secure_ok : S → Result Bool
  solvency_capacity_ok : S → Result Bool
  solvency_phase_ok : S → Result Bool

/-- On every account, each helper returns (it does not panic) its specification on the
    account's fields. -/
structure Refines (m : Model) : Prop where
  solvency_scalars_ok : ∀ s, m.solvency_scalars_ok s = ok (scalarsOk (m.fields s))
  solvency_uninitialized_ok : ∀ s,
    m.solvency_uninitialized_ok s = ok (uninitializedOk (m.fields s))
  solvency_funded_ok : ∀ s, m.solvency_funded_ok s = ok (fundedOk (m.fields s))
  solvency_side_ok : ∀ s, m.solvency_side_ok s = ok (sideOk (m.fields s))
  solvency_secure_ok : ∀ s, m.solvency_secure_ok s = ok (secureOk (m.fields s))
  solvency_capacity_ok : ∀ s, m.solvency_capacity_ok s = ok (capacityOk (m.fields s))
  solvency_phase_ok : ∀ s, m.solvency_phase_ok s = ok (phaseOk (m.fields s))

end Interface.SolvencyHelpers
