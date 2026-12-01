/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.MatcherPositionCodec

/-!
# Interface of the two position readers of `state/matcher.rs`

Interface of the two position readers of `state/matcher.rs` (programs/engine at the program
candidate d8a4d29f): `PositionAuthorizationLocatorVNext::decode(data, status)` (matcher.rs:547)
and `PositionVNext::decode(data)` (matcher.rs:588). The locator type and the position type are
abstract and read through `viewL` and `view` as `Spec.MatcherPositionCodec.Locator` and
`Spec.MatcherPositionCodec.Position`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.MatcherPositionCodec

/-- The functions, with the error type and its reading as a code; `L` is the locator type and
    `viewL` its reading, `P` the position type and `view` its reading. -/
structure Model where
  E : Type
  code : E → Nat
  L : Type
  viewL : L → Spec.MatcherPositionCodec.Locator
  P : Type
  view : P → Spec.MatcherPositionCodec.Position
  locatorDecode : Slice Std.U8 → Std.U8 → Result (core.result.Result L E)
  decode : Slice Std.U8 → Result (core.result.Result P E)

/-- The statements. `locatorDecode` returns (never panics) the answer of
    `Spec.MatcherPositionCodec.locatorDecode` on the byte values of its input and the value of the
    status; `decode` returns (never panics) the answer of `Spec.MatcherPositionCodec.decode` on the byte
    values of its input. Two locators read the same are the same locator, and two positions read
    the same are the same position. -/
structure Refines (m : Model) : Prop where
  locatorDecode : ∀ b s, Interface.Refines m.code (m.locatorDecode b s) m.viewL
    (Spec.MatcherPositionCodec.locatorDecode (b.val.map (·.val)) s.val)
  decode : ∀ b, Interface.Refines m.code (m.decode b) m.view
    (Spec.MatcherPositionCodec.decode (b.val.map (·.val)))
  viewL_inj : ∀ x y, m.viewL x = m.viewL y → x = y
  view_inj : ∀ x y, m.view x = m.view y → x = y

end Interface.MatcherPositionCodec
