/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Net
public import Spec.NetFloorM

/-!
# Interface of `accounting::solvency::net_exposure_above_floor_allowed`

`accounting::solvency::net_exposure_above_floor_allowed` (solvency.rs:839 at the program
candidate d8a4d29f of the Colada program repository), its helper `point_value_cmp` (:822) and the
constants `NET_FLOOR_DEFAULT_BPS`, `NET_CAP_BPS` and `NET_SIDE_GAIN_BPS` (:769-773): their
signatures as Aeneas gives them, and what they return, stated against `Spec/NetFloorM.lean`, on
top of `Interface.Net`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.NetFloor
open RealSpec.NetFloorM (pointValueCmp allowed floorDefault cap gain)

/-- The model of `Interface.Net` with the new items: the side aggregates type `S`, read through
    its long base `sideLong` and its short entry notional `sideShortEntry`; the two functions; the
    three constants. -/
structure Model extends Interface.Net.Model where
  S : Type
  sideLong : S → Std.U128
  sideShortEntry : S → Std.U64
  point_value_cmp : Std.U128 → Std.U64 → Std.U64 → Std.U64 → Result Ordering
  net_exposure_above_floor_allowed :
    C → Std.U128 → Std.U64 → Option S → Bool → Std.U64 → Std.U64 → Result Bool
  net_floor_default_bps : Std.U16
  net_cap_bps : Std.U16
  net_side_gain_bps : Std.U16

/-- On every input, `point_value_cmp` returns (no panic, no failed arithmetic check) and answers
    the exact comparison `compare (base · point · 10000) (quote · bps · 2^64)`;
    `net_exposure_above_floor_allowed` returns and answers `allowed`, on the candidate's
    aggregates and, before the trade, the gross base `g0`, the gross entry notional `n0` and the
    side aggregates `s0`; the three constants are 500, 3,000 and 300. -/
structure Refines (m : Model) : Prop extends Interface.Net.Refines m.toModel where
  point_value_cmp : ∀ (base : Std.U128) (point quote bps : Std.U64),
    m.point_value_cmp base point quote bps =
      ok (pointValueCmp base.val point.val quote.val bps.val)
  net_exposure_above_floor_allowed : ∀ (c : m.C) (g0 : Std.U128) (n0 : Std.U64)
    (s0 : Option m.S) (buy : Bool) (point backing : Std.U64),
    m.net_exposure_above_floor_allowed c g0 n0 s0 buy point backing =
      ok (allowed ((m.long c).map (·.val)) (m.gross c).val g0.val n0.val
        (s0.map fun s => ((m.sideLong s).val, (m.sideShortEntry s).val)) buy point.val
        backing.val)
  net_floor_default_bps : m.net_floor_default_bps.val = floorDefault
  net_cap_bps : m.net_cap_bps.val = cap
  net_side_gain_bps : m.net_side_gain_bps.val = gain

end Interface.NetFloor
