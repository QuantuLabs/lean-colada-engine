/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.OrderHelpers
public import Interface.Basic

/-!
# Interface of the three late checks of `OrderIntentVNext::encode`

The extracted helpers `OrderIntentVNext::nonce_domain_invalid`,
`OrderIntentVNext::limit_reservation_invalid` and `OrderIntentVNext::close_trigger_invalid`
(`programs/engine/src/state/orders.rs:359-382`, program commit 5b65de6c, engine tree 35112c97)
with their signatures as Aeneas gives them, and the statement each one answers on every record and
both values of `limit`: its specification in `Spec.OrderHelpers` on the record read.

The record type is abstract, read through `view` as `Spec.OrderIntentCodec.Record`. This file
states; the proofs on the extraction are elsewhere.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OrderHelpers
open Spec.OrderHelpers

/-- The record type `R` of the extraction (`OrderIntentVNext`), its reading `view`, and the three
    extracted helpers, each taking the record and `limit` and answering a boolean. -/
structure Model where
  R : Type
  view : R → Spec.OrderIntentCodec.Record
  nonce_domain_invalid : R → Bool → Result Bool
  limit_reservation_invalid : R → Bool → Result Bool
  close_trigger_invalid : R → Bool → Result Bool

/-- On every record and both values of `limit`, each helper returns (it does not panic) its
    specification on the record read. -/
structure Refines (m : Model) : Prop where
  nonce_domain_invalid : ∀ x limit,
    m.nonce_domain_invalid x limit = ok (nonceDomainInvalid (m.view x) limit)
  limit_reservation_invalid : ∀ x limit,
    m.limit_reservation_invalid x limit = ok (limitReservationInvalid (m.view x) limit)
  close_trigger_invalid : ∀ x limit,
    m.close_trigger_invalid x limit = ok (closeTriggerInvalid (m.view x) limit)

end Interface.OrderHelpers
