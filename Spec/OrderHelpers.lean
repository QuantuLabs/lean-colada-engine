/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.OrderIntentCodec

/-!
# The three late checks of `OrderIntentVNext::encode`

Hand specification of the helpers `OrderIntentVNext::nonce_domain_invalid` (:359),
`OrderIntentVNext::limit_reservation_invalid` (:365) and `OrderIntentVNext::close_trigger_invalid`
(:375) of `programs/engine/src/state/orders.rs` (program commit 5b65de6c, engine tree 35112c97).
Each takes the record and a boolean `limit` and answers a boolean; here each is given for both
values of `limit`. `encode` (orders.rs:209) calls them with `limit` equal to "the kind is
`ORDER_KIND_LIMIT_OPEN` (1)"; at that argument they are the checks `nonceRefused`,
`reservationRefused` and `triggerRefused` of `Spec.OrderIntentCodec` (`nonceRefused_eq_helper`,
`reservationRefused_eq_helper`, `triggerRefused_eq_helper`).

The record is `Spec.OrderIntentCodec.Record`: each unsigned integer as its value, each `i64` as
its signed value. `ORDER_CLOSE_NONCE_DOMAIN` is `1 << 63`, so for a `u64` nonce the bit test
`nonce & ORDER_CLOSE_NONCE_DOMAIN != 0` holds exactly when the nonce is at least `2^63`;
`ORDER_STATUS_LIMIT_RESERVED` and `ORDER_TRIGGER_ORACLE_MARK` are 1.

Plain Lean; nothing here is extracted. This file does not establish that the extracted helpers
answer these values: that is the statement of `Interface.OrderHelpers`.
-/

@[expose] public section

namespace Spec.OrderHelpers
open Spec.OrderIntentCodec (Record nonceRefused reservationRefused triggerRefused)

/-- `nonce_domain_invalid` (orders.rs:359): with `limit`, a nonce with the bit `2^63` set; without
    it, a nonce without that bit. -/
def nonceDomainInvalid (r : Record) (limit : Bool) : Bool :=
  (limit && decide (2 ^ 63 ≤ r.nonce)) || (!limit && decide (r.nonce < 2 ^ 63))

/-- `limit_reservation_invalid` (orders.rs:365): with `limit`, "the status is
    `ORDER_STATUS_LIMIT_RESERVED` (1)" differs from "the reserved atoms, the limit price and the
    signed size are not 0 and the signed size is not `i64::MIN`"; without `limit`, `false`. -/
def limitReservationInvalid (r : Record) (limit : Bool) : Bool :=
  limit && ((r.status == 1) != (r.reserved_atoms != 0 && r.limit_price != 0 &&
    r.signed_size_quote_e6 != 0 && r.signed_size_quote_e6 != -2 ^ 63))

/-- `close_trigger_invalid` (orders.rs:375): without `limit`, a trigger basis other than
    `ORDER_TRIGGER_ORACLE_MARK` (1), a zero trigger price, a zero maximum close size, a zero
    minimum execution price, or a maximum execution price below the minimum; with `limit`,
    `false`. -/
def closeTriggerInvalid (r : Record) (limit : Bool) : Bool :=
  !limit && (r.trigger_basis != 1 || r.trigger_price == 0 || r.max_close_size_quote_e6 == 0 ||
    r.min_execution_price == 0 || decide (r.max_execution_price < r.min_execution_price))

/-- At the argument `encode` passes, `nonce_domain_invalid` is the nonce check of `encode`. -/
theorem nonceRefused_eq_helper (r : Record) :
    nonceRefused r = nonceDomainInvalid r (r.kind == 1) := rfl

/-- At the argument `encode` passes, `limit_reservation_invalid` is the reservation check of
    `encode`. -/
theorem reservationRefused_eq_helper (r : Record) :
    reservationRefused r = limitReservationInvalid r (r.kind == 1) := rfl

/-- At the argument `encode` passes, `close_trigger_invalid` is the trigger check of `encode`. -/
theorem triggerRefused_eq_helper (r : Record) :
    triggerRefused r = closeTriggerInvalid r (r.kind == 1) := rfl

end Spec.OrderHelpers
