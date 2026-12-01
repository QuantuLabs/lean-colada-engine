/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.CodecBytes

/-!
# The three field decoders of `MarketSolvencyVNext::decode`

Hand specification of `decode_secure_reference` (`programs/engine/src/state/accounts.rs:692`),
`decode_closeout_capacity` (:707) and `decode_loss_or_side` (:730), program commit 5b65de6c,
engine tree 35112c97, on every input: the input is a list of byte values (`Spec.CodecBytes`), of
any length. Each decoder answers a decoded part, `None`, or `InvalidAccountData` (`2^32 + 2`),
the only error it raises: every read past the end of the input and every failed check raises it.
A decoded part is given by its fields as numbers (`SecureRef`, `Capacity`, `FundedLoss`,
`SideAggregates`), a signed field by its 64 bits read as an unsigned number.

Plain Lean; nothing here is extracted. This file does not establish that the extracted decoders
answer these values: that is the statement of `Interface.SolvencyDecoders`. It says nothing of
`MarketSolvencyVNext::decode` beyond these three calls.
-/

@[expose] public section

namespace Spec.SolvencyDecoders
open Spec.CodecBytes

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- `SECURE_REF_MARKER_LIFTED`, `b"D2SRL003"`. -/
def LIFTED_MARKER : List Nat := [68, 50, 83, 82, 76, 48, 48, 51]
/-- `SECURE_REF_MARKER_INTERIM`, `b"D2SRI003"`. -/
def INTERIM_MARKER : List Nat := [68, 50, 83, 82, 73, 48, 48, 51]
/-- `CLOSEOUT_CAPACITY_MARKER`, `b"CLSCAPV1"`. -/
def CAPACITY_MARKER : List Nat := [67, 76, 83, 67, 65, 80, 86, 49]
/-- `SIDE_AGGREGATES_MARKER`, `b"D2Q6S001"`. -/
def SIDE_MARKER : List Nat := [68, 50, 81, 54, 83, 48, 48, 49]
/-- `FUNDED_SOLVENCY_MARKER`, `b"D2Q6B001"`. -/
def FUNDED_MARKER : List Nat := [68, 50, 81, 54, 66, 48, 48, 49]

/-- The `n` bytes of `b` from offset `off` are zero. -/
def zeroSeg (b : List Nat) (off n : Nat) : Bool := (seg b off n).all (· == 0)

/-- A `SecureReferenceVNext`: `lifted`, `ref_q32`, `slot`, and the 64 bits of `unix`. -/
structure SecureRef where
  lifted : Bool
  ref_q32 : Nat
  slot : Nat
  unix : Nat
deriving DecidableEq

/-- A `CloseoutCapacityVNext`, `observation_hash` as its 32 byte values. -/
structure Capacity where
  ready : Bool
  max_absorbable_quote_e6 : Nat
  source_margin_revision : Nat
  source_solvency_revision : Nat
  observation_hash : List Nat
  acceptance_slot : Nat
deriving DecidableEq

/-- A `FundedLossVNext`. -/
structure FundedLoss where
  remaining_quote_e6 : Nat
  spent_quote_e6 : Nat
deriving DecidableEq

/-- A `SideAggregatesVNext`. -/
structure SideAggregates where
  long_floor_normalized_base_q64 : Nat
  short_abs_entry_quote_notional : Nat
  long_entry_max : Nat
deriving DecidableEq

/-- `decode_secure_reference` (accounts.rs:692): on fewer than 672 bytes, `InvalidAccountData`.
    Otherwise, when the 8 bytes at 632 are the lifted or the interim marker, a reference, lifted
    exactly with the lifted marker, `ref_q32` the 16 bytes at 640, `slot` the 8 bytes at 656 and
    `unix` the 8 bytes at 664; when they are neither, `None` if the 40 bytes at 632 are zero and
    `InvalidAccountData` if not. -/
def secureReference (b : List Nat) : Except Nat (Option SecureRef) :=
  if b.length < 672 then .error INVALID_ACCOUNT_DATA
  else if seg b 632 8 = LIFTED_MARKER ∨ seg b 632 8 = INTERIM_MARKER then
    .ok (some ⟨decide (seg b 632 8 = LIFTED_MARKER), leValue (seg b 640 16),
      leValue (seg b 656 8), leValue (seg b 664 8)⟩)
  else if zeroSeg b 632 40 then .ok none
  else .error INVALID_ACCOUNT_DATA

/-- `decode_closeout_capacity` (accounts.rs:707): on fewer than 768 bytes, `InvalidAccountData`.
    Otherwise, when the 8 bytes at 672 are the capacity marker: a capacity when the 7 bytes at
    681 and the 8 bytes at 760 are zero and the byte at 680 is 0 or 1 (`ready` exactly when it is
    1), with `max_absorbable_quote_e6`, `source_margin_revision`, `source_solvency_revision` the 8
    bytes at 688, 696, 704, `observation_hash` the 32 bytes at 712 and `acceptance_slot` the 8
    bytes at 744; `InvalidAccountData` if not. When they are not the marker: `None` when the 80
    bytes at 672 and the 8 bytes at 760 are zero, `InvalidAccountData` if not. -/
def closeoutCapacity (b : List Nat) : Except Nat (Option Capacity) :=
  if b.length < 768 then .error INVALID_ACCOUNT_DATA
  else if seg b 672 8 = CAPACITY_MARKER then
    if zeroSeg b 681 7 && zeroSeg b 760 8 && decide (b.getD 680 0 ≤ 1) then
      .ok (some ⟨b.getD 680 0 == 1, leValue (seg b 688 8), leValue (seg b 696 8),
        leValue (seg b 704 8), seg b 712 32, leValue (seg b 744 8)⟩)
    else .error INVALID_ACCOUNT_DATA
  else if zeroSeg b 672 80 && zeroSeg b 760 8 then .ok none
  else .error INVALID_ACCOUNT_DATA

/-- `decode_loss_or_side` (accounts.rs:730), with the `long_entry_max` the caller read at 752: on
    fewer than 632 bytes, `InvalidAccountData`. Otherwise, when the 8 bytes at 600 are the side
    marker, side aggregates of the 16 bytes at 608, the 8 bytes at 624 and `long_entry_max`, and
    no funded loss part. When they are not: `InvalidAccountData` if `long_entry_max` is not zero;
    with the funded marker, a funded loss part of the 8 bytes at 608 and the 16 bytes at 616; with
    neither marker, nothing when the 32 bytes at 600 are zero and `InvalidAccountData` if not. -/
def lossOrSide (b : List Nat) (longEntryMax : Nat) :
    Except Nat (Option FundedLoss × Option SideAggregates) :=
  if b.length < 632 then .error INVALID_ACCOUNT_DATA
  else if seg b 600 8 = SIDE_MARKER then
    .ok (none, some ⟨leValue (seg b 608 16), leValue (seg b 624 8), longEntryMax⟩)
  else if longEntryMax ≠ 0 then .error INVALID_ACCOUNT_DATA
  else if seg b 600 8 = FUNDED_MARKER then
    .ok (some ⟨leValue (seg b 608 8), leValue (seg b 616 16)⟩, none)
  else if zeroSeg b 600 32 then .ok (none, none)
  else .error INVALID_ACCOUNT_DATA

end Spec.SolvencyDecoders
