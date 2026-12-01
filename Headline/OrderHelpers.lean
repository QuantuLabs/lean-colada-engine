/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.OrderHelpers

/-!
# Headline theorems on the three late checks of `OrderIntentVNext::encode`

From `Interface.OrderHelpers`: `nonce_domain_invalid`, `limit_reservation_invalid` and
`close_trigger_invalid` (`programs/engine/src/state/orders.rs:359-382`, program commit 5b65de6c)
return on every record and both values of `limit`, and at the argument `encode` passes ("the
kind is 1") they answer the nonce, reservation and trigger checks of `encode`
(`Spec.OrderIntentCodec.nonceRefused`, `reservationRefused`, `triggerRefused`). Concrete records
show each specification passing and refusing.

The statements hold of any model that satisfies `Interface.OrderHelpers.Refines`; this file does
not establish that the extraction does.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OrderHelpers
open Interface.OrderHelpers Spec.OrderHelpers
open Spec.OrderIntentCodec (Record nonceRefused reservationRefused triggerRefused)

variable {m : Model}

/-- None of the three helpers panics: each returns a boolean on every record and both values of
    `limit`. -/
theorem helpers_return (h : Refines m) (x : m.R) (limit : Bool) :
    (∃ b, m.nonce_domain_invalid x limit = ok b) ∧
      (∃ b, m.limit_reservation_invalid x limit = ok b) ∧
      (∃ b, m.close_trigger_invalid x limit = ok b) :=
  ⟨⟨_, h.nonce_domain_invalid x limit⟩, ⟨_, h.limit_reservation_invalid x limit⟩,
    ⟨_, h.close_trigger_invalid x limit⟩⟩

/-- With `limit` equal to "the kind is 1", the argument `encode` passes, the three helpers answer
    the nonce, reservation and trigger checks of `encode` on the record read. -/
theorem helpers_at_kind (h : Refines m) (x : m.R) :
    m.nonce_domain_invalid x ((m.view x).kind == 1) = ok (nonceRefused (m.view x)) ∧
      m.limit_reservation_invalid x ((m.view x).kind == 1) =
        ok (reservationRefused (m.view x)) ∧
      m.close_trigger_invalid x ((m.view x).kind == 1) = ok (triggerRefused (m.view x)) :=
  ⟨h.nonce_domain_invalid x _, h.limit_reservation_invalid x _, h.close_trigger_invalid x _⟩

/-! ## Concrete records: each specification passing and refusing -/

/-- A limit open order (kind 1) in the reserved status (1) with nonce 1, one reserved atom, limit
    price 1 and signed size 1; every other field zero or empty. -/
def limitOrder : Record where
  bump := 0
  kind := 1
  side := 1
  status := 1
  trigger_basis := 0
  flags := 0
  market := []
  market_incarnation := 0
  trader_root := []
  position := []
  index := []
  frontier := []
  trading_session := []
  authorization_lane := []
  extension := []
  prev := []
  next := []
  sibling := []
  descriptor_hash := []
  nonce := 1
  parent_nonce := 0
  oco_group_id := 0
  authority_epoch := 0
  position_epoch := 0
  lane_sequence := 0
  expiry_slot := 0
  expiry_unix_ts := 0
  reserved_atoms := 1
  limit_price := 1
  trigger_price := 0
  min_execution_price := 0
  max_execution_price := 0
  signed_size_quote_e6 := 1
  max_close_size_quote_e6 := 0
  initial_margin_bps := 0
  lane_id := 0
  max_slippage_bps := 0
  revision := 0
  created_slot := 0
  created_unix_ts := 0
  conversion_feed_id := []
  max_live_risk_quote_e6 := 0
  max_pool_fee_quote_e6 := 0

/-- A close order (kind 2) with the nonce `2^63`, the oracle mark trigger basis (1), trigger price
    1, maximum close size 1 and execution prices from 1 to 2. -/
def closeOrder : Record :=
  { limitOrder with
    kind := 2, status := 4, nonce := 2 ^ 63, trigger_basis := 1, trigger_price := 1,
    max_close_size_quote_e6 := 1, min_execution_price := 1, max_execution_price := 2 }

/-- The limit order passes the three checks with `limit`, the close order without it. -/
theorem orders_pass :
    nonceDomainInvalid limitOrder true = false ∧ limitReservationInvalid limitOrder true = false ∧
      closeTriggerInvalid limitOrder true = false ∧ nonceDomainInvalid closeOrder false = false ∧
      limitReservationInvalid closeOrder false = false ∧
      closeTriggerInvalid closeOrder false = false := by
  decide

/-- `nonceDomainInvalid` refuses the nonce `2^63` with `limit`, and the nonce 1 without it. -/
theorem nonceDomainInvalid_flags :
    nonceDomainInvalid { limitOrder with nonce := 2 ^ 63 } true = true ∧
      nonceDomainInvalid limitOrder false = true := by
  decide

/-- `limitReservationInvalid` refuses the reserved status with no reserved atom, and with the
    signed size `i64::MIN`. -/
theorem limitReservationInvalid_flags :
    limitReservationInvalid { limitOrder with reserved_atoms := 0 } true = true ∧
      limitReservationInvalid { limitOrder with signed_size_quote_e6 := -2 ^ 63 } true = true := by
  decide

/-- `closeTriggerInvalid` refuses a zero trigger price, and a maximum execution price below the
    minimum. -/
theorem closeTriggerInvalid_flags :
    closeTriggerInvalid { closeOrder with trigger_price := 0 } false = true ∧
      closeTriggerInvalid { closeOrder with max_execution_price := 0 } false = true := by
  decide

end Headline.OrderHelpers
