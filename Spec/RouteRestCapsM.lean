/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the two `oracle::caps` functions of the sampled collateral path

Hand specification of the two `oracle::caps` functions that the sampled collateral path of
`oracle::route` calls (programs/engine, engine tree d8a4d29f): `sampled_floor_usdc` (caps.rs:55),
the conversion of a sampled floor to USDC, and `overlap` (caps.rs:89), the common support of the
priced legs. The definitions are those of `Spec/OracleCaps.lean`, word for word, in the
namespace `Spec.RouteRestCapsM`. A refusal of these functions is always
`InvalidAccountData`: the specifications answer `none` for it. `routeFloor` is the sampled floor
of `oracle::route::sampled_floor_usdc` (route.rs:274) with them. Integers, options and lists
only, nothing extracted.

A hand-written model: `Interface.RouteRestCaps` states the equality of the extracted functions with
it.
-/

@[expose] public section
namespace Spec.RouteRestCapsM

/-- A leg support: `none` (unsupported), or the interval `(start, end)` of its two clocks. -/
abbrev Support := Option (Nat × Nat)

/-- `POINT` (caps.rs:78): `Some((u32::MAX, u32::MAX))`, the tag of a current-point leg. -/
def point : Support := some (2 ^ 32 - 1, 2 ^ 32 - 1)

/-- `meet` (caps.rs:84): two intervals meet in `(max of the starts, min of the ends)`; `None`
    leaves the other support as it is. -/
def meet : Support → Support → Support
  | some (s0, e0), some (s1, e1) => some (max s0 s1, min e0 e1)
  | a, none => a
  | none, b => b

/-- The legs whose support is not `POINT` (the closure `real` of `overlap`, caps.rs:90). -/
def real (legs : List (Support × Bool)) : List (Support × Bool) :=
  legs.filter (fun l => decide (l.1 ≠ point))

/-- A sampled leg set: more than one real leg or a `POINT` leg, and a sampled real leg. -/
def sampledSet (legs : List (Support × Bool)) : Bool :=
  decide (1 < (real legs).length ∨ (real legs).length < legs.length) && (real legs).any (·.2)

/-- The `meet` of the real supports from `None` (the fold of `overlap`). -/
def common (legs : List (Support × Bool)) : Support :=
  (real legs).foldl (fun acc l => meet acc l.1) none

/-- A common support that is missing, inverted (`end < start`) or shorter than 120 s. -/
def short : Support → Bool
  | none => true
  | some (s, e) => decide (e < s ∨ e - s < 120)

/-- `overlap` (caps.rs:89): the common support of the priced legs `(support, sampled)`.
    With legs and none of them real, `POINT`. A real leg without support gives `none`
    (`InvalidAccountData`) on a sampled leg set and `None` otherwise. Else the common support;
    `none` when the leg set is sampled and the common support is `short`. -/
def overlap (legs : List (Support × Bool)) : Option Support :=
  if real legs = [] ∧ legs ≠ [] then some point
  else if (real legs).any (fun l => l.1.isNone) then (if sampledSet legs then none else some none)
  else if sampledSet legs && short (common legs) then none else some (common legs)

/-- `sampled_floor_usdc` (caps.rs:55): `⌊F · L · 10^6 / (10^d · 2^64)⌋` for a floor `F`, a lower
    price `L` in Q64 and `d` quote decimals; `none` (`InvalidAccountData`) when `d > 18`, `L = 0`,
    `F · L · 10^6 ≥ 2^256`, or `⌊F · L · 10^6 / 10^d⌋ ≥ 2^192`. -/
def sampledFloorUsdc (floor lower d : Nat) : Option Nat :=
  if 18 < d ∨ lower = 0 then none
  else if 2 ^ 256 ≤ floor * lower * 1000000 then none
  else if 2 ^ 192 ≤ floor * lower * 1000000 / 10 ^ d then none
  else some (floor * lower * 1000000 / 10 ^ d / 2 ^ 64)

/-- The sampled floor of `oracle::route::sampled_floor_usdc` (route.rs:274) for a sample's floor
    and a converter's low price: no floor for a sample without one, the floor itself without a
    converter, and otherwise the floor converted at the low price with 9 decimals (`none`,
    `InvalidAccountData`, when the conversion refuses). -/
def routeFloor : Option Nat → Option Nat → Option (Option Nat)
  | none, _ => some none
  | some f, none => some (some f)
  | some f, some l => (sampledFloorUsdc f l 9).map some

end Spec.RouteRestCapsM
