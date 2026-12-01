/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.Basic
public import Spec.SolvencyDecoders
public import Aeneas.Std.Slice

/-!
# Interface of the three field decoders of `MarketSolvencyVNext::decode`

The extracted `decode_secure_reference`, `decode_closeout_capacity` and `decode_loss_or_side`
(`programs/engine/src/state/accounts.rs:692-759`, program commit 5b65de6c, engine tree 35112c97)
with their signatures as Aeneas gives them, and the statement each one answers on every input:
the answer of its specification in `Spec.SolvencyDecoders` on the byte values of the input, the
decoded parts read through injective readings, the error through its code.

The four part types and the error type are abstract. This file states; the proofs on the
extraction are elsewhere.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SolvencyDecoders
open Spec.SolvencyDecoders

/-- The extracted decoders, the error type and its reading as a code, and the four part types
    (`SecureReferenceVNext`, `CloseoutCapacityVNext`, `FundedLossVNext`, `SideAggregatesVNext`)
    with their readings. -/
structure Model where
  E : Type
  code : E → Nat
  SR : Type
  secure : SR → SecureRef
  CC : Type
  capacity : CC → Capacity
  FL : Type
  funded : FL → FundedLoss
  SA : Type
  side : SA → SideAggregates
  decode_secure_reference : Slice Std.U8 → Result (core.result.Result (Option SR) E)
  decode_closeout_capacity : Slice Std.U8 → Result (core.result.Result (Option CC) E)
  decode_loss_or_side : Slice Std.U8 → Std.U64 →
    Result (core.result.Result (Option FL × Option SA) E)

/-- On every input each decoder returns (it never panics) the answer of its specification on the
    byte values of the input (`decode_loss_or_side` with the value of its `long_entry_max`), and
    two parts read the same are the same part. -/
structure Refines (m : Model) : Prop where
  decode_secure_reference : ∀ b, Interface.Refines m.code (m.decode_secure_reference b)
    (Option.map m.secure) (secureReference (b.val.map (·.val)))
  decode_closeout_capacity : ∀ b, Interface.Refines m.code (m.decode_closeout_capacity b)
    (Option.map m.capacity) (closeoutCapacity (b.val.map (·.val)))
  decode_loss_or_side : ∀ b l, Interface.Refines m.code (m.decode_loss_or_side b l)
    (fun p => (p.1.map m.funded, p.2.map m.side)) (lossOrSide (b.val.map (·.val)) l.val)
  secure_inj : ∀ x y, m.secure x = m.secure y → x = y
  capacity_inj : ∀ x y, m.capacity x = m.capacity y → x = y
  funded_inj : ∀ x y, m.funded x = m.funded y → x = y
  side_inj : ∀ x y, m.side x = m.side y → x = y

end Interface.SolvencyDecoders
