/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.RouteM

/-!
# Interface of five extracted functions of `oracle/route.rs`

Interface of five extracted functions of `oracle/route.rs`, programs/engine at commit 8f7606dd:
`normalize_price` (route.rs:124), `cap_from_floor` (:162), `requested_collateral_scalar` (:174),
`observation_span_within_limit` (:216) and `route_cap_clamp` (:254), stated against
`Spec/RouteM.lean`; `EngineError` is read as a code (`Custom(n)` as `n`, the other variants as
`2^32 + k`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Route
open RealSpec.RouteM (RouteError capFromFloor requestedCollateralScalar observationSpanWithinLimit
  routeCapClamp normalizePrice)

/-- The `EngineError` code of a route error: `InvalidAccountData` (`2^32 + 2`) and
    `ArithmeticOverflow` (`2^32 + 3`). -/
def routeCode : RouteError → Nat
  | .invalid => 2 ^ 32 + 2
  | .overflow => 2 ^ 32 + 3

/-- The extracted functions, with the error type of the extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  normalize_price : Std.U128 → Std.I32 → Result (core.result.Result Std.U64 E)
  cap_from_floor : Std.U128 → Std.U16 → Std.U16 → Result (core.result.Result Std.U128 E)
  requested_collateral_scalar : Std.U64 → Option Std.U64 → Result Std.U64
  observation_span_within_limit : Std.U64 → Std.U64 → Result Bool
  route_cap_clamp : Std.U16 → Bool → Result Bool

/-- On every input, each function returns (no panic, no failed arithmetic check) and its result
    reads as the specification of the same name. -/
structure Refines (m : Model) : Prop where
  normalize_price : ∀ (p : Std.U128) (x : Std.I32),
    Interface.Refines m.code (m.normalize_price p x) (·.val)
      ((normalizePrice p.val x.val).mapError routeCode)
  cap_from_floor : ∀ (f : Std.U128) (d s : Std.U16),
    Interface.Refines m.code (m.cap_from_floor f d s) (·.val)
      ((capFromFloor f.val d.val s.val).mapError routeCode)
  requested_collateral_scalar : ∀ (a : Std.U64) (b : Option Std.U64),
    ∃ x, m.requested_collateral_scalar a b = ok x ∧
      x.val = requestedCollateralScalar a.val (b.map (·.val))
  observation_span_within_limit : ∀ (a b : Std.U64),
    m.observation_span_within_limit a b = ok (observationSpanWithinLimit a.val b.val)
  route_cap_clamp : ∀ (f : Std.U16) (c : Bool), m.route_cap_clamp f c = ok (routeCapClamp f.val c)

end Interface.Route
