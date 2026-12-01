/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic

/-!
# Interface of `accounting::solvency::step_side`

`accounting::solvency::step_side` (solvency.rs:437) at the program candidate 006d4f53
(`006d4f53` of the Colada program repository): what one position does to the side aggregates of
a market. Its signature as Aeneas gives it, and what it returns, read through the three fields of
`SideAggregatesVNext` (`long_floor_normalized_base_q64`, `short_abs_entry_quote_notional`,
`long_entry_max`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SolvStep

/-- The three fields of `SideAggregatesVNext`: the long floor-normalized base (`u128`), the short
    entry notional (`u64`) and the upper bound of the long entry prices (`u64`, 0 when unknown). -/
structure Side where
  longBase : Nat
  shortNotional : Nat
  longEntryMax : Nat

/-- `step_side` on present aggregates, for a position of signed size `size` and entry price
    `price`: a long adds or removes `base`, a short adds or removes `entry`. The new aggregates, or
    the error code: 12 (`Overflow`) when adding, 13 (`Underflow`) when removing. -/
def step (s : Side) (size : Int) (price base entry : Nat) (add : Bool) : Except Nat Side :=
  if 0 < size then
    if add then
      if s.longBase + base < 2 ^ 128 then
        .ok { s with longBase := s.longBase + base,
                     longEntryMax := if s.longBase + base = 0 then 0
                       else if s.longBase = 0 ∨ s.longEntryMax ≠ 0 then max s.longEntryMax price
                       else s.longEntryMax }
      else .error 12
    else
      if base ≤ s.longBase then
        .ok { s with longBase := s.longBase - base,
                     longEntryMax := if s.longBase - base = 0 then 0 else s.longEntryMax }
      else .error 13
  else
    if add then
      if s.shortNotional + entry < 2 ^ 64 then
        .ok { s with shortNotional := s.shortNotional + entry }
      else .error 12
    else
      if entry ≤ s.shortNotional then .ok { s with shortNotional := s.shortNotional - entry }
      else .error 13

/-- The extracted function, the aggregate and position types, and the fields read from them. -/
structure Model where
  S : Type
  P : Type
  E : Type
  code : E → Nat
  side : S → Side
  size : P → Int
  price : P → Nat
  step_side : Option S → P → Std.U128 → Std.U64 → Bool →
    Result (core.result.Result Unit E × Option S)

/-- Without aggregates, `step_side` returns `Ok` and changes nothing. With aggregates, it returns
    (no panic, no failed arithmetic check) a Rust result that reads as `step` of their fields, `Ok`
    read as the new aggregates; on an error the aggregates are unchanged. -/
structure Refines (m : Model) : Prop where
  step_none : ∀ p base entry add, m.step_side none p base entry add = ok (.Ok (), none)
  step_some : ∀ s p base entry add, ∃ r t,
    m.step_side (some s) p base entry add = ok (r, some t) ∧
    readR m.code (fun _ => m.side t) r =
      step (m.side s) (m.size p) (m.price p) base.val entry.val add ∧
    (∀ e, r = .Err e → t = s)

end Interface.SolvStep
