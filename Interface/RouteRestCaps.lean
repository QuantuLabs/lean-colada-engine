/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.RouteRest
public import Spec.RouteRestCapsM

/-!
# Interface of the `oracle::route` extraction with its two `caps` callees

The extraction of `oracle::route` of `Interface/RouteRest.lean` with its two `caps` callees,
`caps::sampled_floor_usdc` (caps.rs:55) and `caps::overlap` (caps.rs:89), no longer taken as any
function: `Refines` asks the statements of `Interface/RouteRest.lean`, and that the two callees
return on every input (never panicking, never failing an arithmetic check) their specification
in `Spec/RouteRestCapsM.lean`, `InvalidAccountData` where it answers `none`; `overlap` on the
pair of legs the route passes it (route.rs:266, :296).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RouteRestCaps
open Spec.RouteRestCapsM

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- A leg support of the extraction read with numbers. -/
def supp (a : Option (Std.U32 × Std.U32)) : Support := a.map (fun p => (p.1.val, p.2.val))

/-- A priced leg `(support, sampled)` of the extraction read with numbers. -/
def leg (l : Option (Std.U32 × Std.U32) × Bool) : Support × Bool := (supp l.1, l.2)

/-- An answer of a specification that refuses with `InvalidAccountData`, read as `Except`. -/
def orBad {V : Type} : Option V → Except Nat V
  | some v => .ok v
  | none => .error INVALID_ACCOUNT_DATA

/-- The statements of `Interface/RouteRest.lean`, and the two `caps` functions of the model
    returning their specification on every input: `floorUsdc` the conversion `sampledFloorUsdc` of
    its three numbers, `overlap` the common support `overlap` of its two legs read with numbers. -/
structure Refines (m : Interface.RouteRest.Model) : Prop where
  rest : Interface.RouteRest.Refines m
  floorUsdc : ∀ (floor lower : Std.U128) (d : Std.U8),
    Interface.Refines m.code (m.floorUsdc floor lower d) (·.val)
      (orBad (sampledFloorUsdc floor.val lower.val d.val))
  overlap : ∀ a b : Option (Std.U32 × Std.U32) × Bool,
    Interface.Refines m.code (m.overlap a b) supp (orBad (overlap [leg a, leg b]))

/-- The two legs `finish_sampled_collateral` passes to `overlap`: the ordinary sample's support
    with `ordinary_sampled`, and the collateral leg. -/
def ordLegs (m : Interface.RouteRest.Model) (o raw : m.S) (conv : Option m.S)
    (cs : Option (Std.U32 × Std.U32) × Bool) : List (Support × Bool) :=
  [leg (m.sampleSupport o, m.ordSampled raw conv), leg cs]

end Interface.RouteRestCaps
