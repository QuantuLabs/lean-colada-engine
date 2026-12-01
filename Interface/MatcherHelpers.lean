/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.Basic
public import Spec.MatcherHelpers
public import Aeneas.Std.Slice

/-!
# Interface of the lifecycle helpers of `PositionAuthorizationLocatorVNext::decode`

The extracted helpers `closed_without_pending`, `pending_invalid`, `status2_invalid`,
`status3_invalid`, `status45_invalid`, `open_closed_invalid`, `ts_without_slot` and
`slot_without_terminal` (`programs/engine/src/state/matcher.rs:581-624`, program commit
5b65de6c, engine tree 35112c97) with their signatures as Aeneas gives them, and the statement each
one answers on every input: its specification in `Spec.MatcherHelpers` on the values of the
arguments, the `i64` closed time read as its 64 bits.

The error type of `pending_invalid` is abstract, read through its code. This file states; the
proofs on the extraction are elsewhere.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.MatcherHelpers
open Spec.MatcherHelpers

/-- The error type `E` (`EngineError`) and its reading as a code, and the eight extracted
    helpers. -/
structure Model where
  E : Type
  code : E → Nat
  closed_without_pending : Std.U8 → Std.U64 → Std.I64 → Result Bool
  pending_invalid : Slice Std.U8 → Std.U8 → Std.U8 → Std.U64 → Std.I64 → Std.U64 → Std.U64 →
    Result (core.result.Result Bool E)
  status2_invalid : Std.U8 → Std.U64 → Std.U64 → Result Bool
  status3_invalid : Std.U8 → Std.U64 → Std.U64 → Std.U64 → Result Bool
  status45_invalid : Std.U8 → Std.U64 → Std.U64 → Std.U64 → Result Bool
  open_closed_invalid : Std.U8 → Std.U64 → Std.I64 → Result Bool
  ts_without_slot : Std.U64 → Std.I64 → Result Bool
  slot_without_terminal : Std.U64 → Std.U64 → Result Bool

/-- On every input each helper returns (it never panics) its specification on the values of the
    arguments; `pending_invalid` returns a Rust `Result` that reads as its specification. -/
structure Refines (m : Model) : Prop where
  closed_without_pending : ∀ p cs ct,
    m.closed_without_pending p cs ct = ok (closedWithoutPending p.val cs.val ct.bv.toNat)
  pending_invalid : ∀ d p st cs ct tn fn,
    Interface.Refines m.code (m.pending_invalid d p st cs ct tn fn) id
      (pendingInvalid (d.val.map (·.val)) p.val st.val cs.val ct.bv.toNat tn.val fn.val)
  status2_invalid : ∀ st tn fn,
    m.status2_invalid st tn fn = ok (status2Invalid st.val tn.val fn.val)
  status3_invalid : ∀ st cs tn fn,
    m.status3_invalid st cs tn fn = ok (status3Invalid st.val cs.val tn.val fn.val)
  status45_invalid : ∀ st cs tn fn,
    m.status45_invalid st cs tn fn = ok (status45Invalid st.val cs.val tn.val fn.val)
  open_closed_invalid : ∀ st cs ct,
    m.open_closed_invalid st cs ct = ok (openClosedInvalid st.val cs.val ct.bv.toNat)
  ts_without_slot : ∀ cs ct, m.ts_without_slot cs ct = ok (tsWithoutSlot cs.val ct.bv.toNat)
  slot_without_terminal : ∀ cs tn,
    m.slot_without_terminal cs tn = ok (slotWithoutTerminal cs.val tn.val)

end Interface.MatcherHelpers
