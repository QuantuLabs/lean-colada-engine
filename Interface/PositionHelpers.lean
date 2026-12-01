/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.PositionHelpers

/-!
# Interface of the four checks of `PositionVNext::validate_intrinsic`

The extracted helpers `position_episode_flag_ok`, `position_episode_ok`, `position_forced_ok`
and `position_open_ok` (`programs/engine/src/state/accounts.rs:1007-1075`, program commit
5b65de6c, engine tree 35112c97) with their signatures as Aeneas gives them, and the statement
each one answers on every position: its specification of `Spec.PositionHelpers` on the position's
fields.

The position type is abstract, read through `fields` as `Interface.PositionCodec.Fields`. This
file states; the proofs on the extraction are elsewhere. It says nothing of the callers of the
helpers beyond `Spec.PositionHelpers.positionOk_eq_helpers`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.PositionHelpers
open Spec.PositionHelpers

/-- The position type `S` of the extraction (`PositionVNext`), its reading `fields`, and the four
    extracted helpers, each taking the position and answering a boolean. -/
structure Model where
  S : Type
  fields : S → PositionCodec.Fields
  position_episode_flag_ok : S → Result Bool
  position_episode_ok : S → Result Bool
  position_forced_ok : S → Result Bool
  position_open_ok : S → Result Bool

/-- On every position, each helper returns (it does not panic) its specification on the
    position's fields. -/
structure Refines (m : Model) : Prop where
  position_episode_flag_ok : ∀ s,
    m.position_episode_flag_ok s = ok (episodeFlagOk (m.fields s))
  position_episode_ok : ∀ s, m.position_episode_ok s = ok (episodeOk (m.fields s))
  position_forced_ok : ∀ s, m.position_forced_ok s = ok (forcedOk (m.fields s))
  position_open_ok : ∀ s, m.position_open_ok s = ok (openOk (m.fields s))

end Interface.PositionHelpers
