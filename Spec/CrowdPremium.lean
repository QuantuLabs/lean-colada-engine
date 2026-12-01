/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the crowd premium

The crowd premium of `accounting/solvency.rs` at the program source 5b65de6c (engine tree
35112c97): the limb arithmetic (`wide_product` :857, `div_wide_digit` :869, `div_wide` :907,
`q64_ratio_floor` :917, `square_over` :923, `point_value` :930, `backing_share` :939), the
comparison its gain key reads (`point_value_cmp` :807, stated here as a model of a callee), and the
premium (`crowd_premium_quote_e6_at` :1002, `crowd_premium_quote_e6` :953), from the Rust text.
Plain Lean, no extracted code.

A hand-written model: `Interface.CrowdPremium` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace Spec.CrowdPremium

/-! ## Limb arithmetic -/

/-- `wide_product(a, b)`: `a × b` as (high limb, low limb), each of 64 bits. -/
def wideProduct (a b : Nat) : Nat × Nat := (a * b / 2 ^ 64, a * b % 2 ^ 64)

/-- `div_wide_digit(high, low, d)` and `div_wide(high, low, d)`: the quotient of the Euclidean
    division of `high × 2^64 + low` by `d` (the remainder is `(high × 2^64 + low) % d`), for
    `d ≠ 0`. At `d = 0` this definition gives `0` (Lean's division) where the Rust divides by
    zero: `Interface.CrowdPremium.Refines` states `div_wide` for `d ≠ 0`, its stop at `d = 0`
    (`div_wide_zero`) and `div_wide_digit` for `high < d`. -/
def divWide (high low d : Nat) : Nat := (high * 2 ^ 64 + low) / d

/-- `q64_ratio_floor(n, d)`: `floor(n × 2^64 / d)`, none for `d = 0`. -/
def q64RatioFloor (n d : Nat) : Option Nat := if d = 0 then none else some (n * 2 ^ 64 / d)

/-- `square_over(z, w)`: `floor(z² / w)` of the low 64 bits of `z` (the function reads `z as u64`);
    `floor(z² / w)` for `z < 2^64`, for `w ≠ 0`. At `w = 0` this definition gives `0` where the
    Rust divides by zero (`Interface.CrowdPremium.Refines.square_over_zero`). -/
def squareOver (z w : Nat) : Nat := (z % 2 ^ 64) * (z % 2 ^ 64) / w

/-- `point_value(x, p)`: `floor(x × p / 2^64)`. -/
def pointValue (x p : Nat) : Nat := x * p / 2 ^ 64

/-- `backing_share(b, bps)`: `floor(b × bps / 10,000)`. -/
def backingShare (b bps : Nat) : Nat := b * bps / 10000

/-- `backing_share(b, bps)` on every input (`b` below 2^64, `bps` below 2^16), as the function
    computes it: with `q = floor(b / 10,000)` and `r = b mod 10,000`, the sum of
    `q × bps mod 2^64` (its `wrapping_mul`) and `floor(r × bps / 10,000)`; none (an overflow panic)
    at 2^64 or more. It is `backingShare b bps` whenever that is below 2^64, so for every
    `bps ≤ 10,000`. -/
def backingShareAny (b bps : Nat) : Option Nat :=
  if b / 10000 * bps % 2 ^ 64 + b % 10000 * bps / 10000 < 2 ^ 64 then
    some (b / 10000 * bps % 2 ^ 64 + b % 10000 * bps / 10000)
  else none

/-- `point_value_cmp(base, point, quote, bps)`: `base × point × 10,000` against
    `quote × bps × 2^64`. -/
def pointValueCmp (base point quote bps : Nat) : Ordering :=
  compare (base * point * 10000) (quote * bps * 2 ^ 64)

/-! ## Constants of `accounting/solvency.rs` -/

/-- `NET_FLOOR_DEFAULT_BPS`: the floor a field of 0 reads as. -/
def netFloorDefaultBps : Nat := 500
/-- `NET_CAP_BPS`: the free lead of a side not in profit, when the floor is below it. -/
def netCapBps : Nat := 3000
/-- `NET_SIDE_GAIN_BPS`: the profit beyond which a side is in profit (`hot`). -/
def netSideGainBps : Nat := 300
/-- `NET_HOT_OPPOSING_CREDIT_SHIFT`, as shipped: the other side counts in full. -/
def shippedShift : Nat := 0
/-- `NET_PREMIUM_WIDTH_DIVISOR`, as shipped. -/
def shippedDivisor : Nat := 2
/-- `ColadaError::ExecutionBoundsExceeded`. -/
def executionBoundsExceeded : Nat := 36

/-! ## The premium, `crowd_premium_quote_e6_at` -/

/-- The fields of `SideAggregatesVNext` the premium reads. -/
structure Side where
  /-- `long_floor_normalized_base_q64`. -/
  long : Nat
  /-- `short_abs_entry_quote_notional`. -/
  shortEntry : Nat

/-- The arguments of `crowd_premium_quote_e6_at` other than the closure, as numbers. -/
structure AtIn where
  side : Side
  grossBase : Nat
  grossEntry : Nat
  buy : Bool
  notional : Nat
  point : Nat
  backing : Nat
  fieldBps : Nat
  certified : Bool
  shift : Nat
  divisor : Nat

namespace AtIn
variable (i : AtIn)

/-- The floor field: 0 reads as `NET_FLOOR_DEFAULT_BPS`. -/
def field : Nat := if i.fieldBps = 0 then netFloorDefaultBps else i.fieldBps
/-- The short base: gross base minus long base, 0 below. -/
def short : Nat := i.grossBase - i.side.long
/-- The trade's own side's base: longs for a buy, shorts for a sell. -/
def own : Nat := if i.buy then i.side.long else i.short
/-- The other side's base. -/
def other : Nat := if i.buy then i.short else i.side.long
/-- `F = floor(B × field / 10,000)`. -/
def floor : Nat := backingShare i.backing i.field
/-- The own side's entry notional: longs gross entry minus short entry (0 below), shorts the
    short entry. -/
def ownEntry : Nat := if i.buy then i.grossEntry - i.side.shortEntry else i.side.shortEntry
/-- The gain key: the own side's base before the trade, valued at `point`, against its entry
    notional moved by `NET_SIDE_GAIN_BPS` (longs above `entry × 10,300`, shorts below
    `entry × 9,700`, in units of `2^64 / 10,000`); no entries: not in profit. -/
def hot : Bool :=
  if i.buy then
    i.ownEntry != 0 && decide (i.ownEntry * (10000 + netSideGainBps) * 2 ^ 64 <
        i.own * i.point * 10000)
  else
    i.ownEntry != 0 && decide (i.own * i.point * 10000 <
        i.ownEntry * (10000 - netSideGainBps) * 2 ^ 64)
/-- What the other side counts against the lead: shifted right by `shift` when in profit. -/
def credit : Nat := if i.hot then i.other / 2 ^ i.shift else i.other
/-- `A0`: the lead before the trade, 0 below. -/
def leadBefore : Nat := i.own - i.credit
/-- `H`: the free lead, `F` when in profit, else `floor(B × max(field, NET_CAP_BPS) / 10,000)`. -/
def free : Nat := if i.hot then i.floor else backingShare i.backing (max i.field netCapBps)
/-- `V0`: the lead before, valued at `point`, rounded down. -/
def valueBefore : Nat := pointValue i.leadBefore i.point
/-- `D = divisor × max(F, 1)`. -/
def width : Nat := i.divisor * max i.floor 1

/-- The answers given without calling `own_after`, in this order: a field of 10,000 or more; the
    zero certificate (`certified`, the notional below `F`, the own lead net of the other side
    shifted right by `shift` worth less than `F - notional`); the second certificate (`certified`,
    `V0 + notional < H`). Each answers `(0, 0)`. -/
def early : Option (Nat × Nat) :=
  if 10000 ≤ i.fieldBps then some (0, 0)
  else if i.certified && decide (i.notional < i.floor) &&
      decide (pointValue (i.own - i.other / 2 ^ i.shift) i.point < i.floor - i.notional) then
    some (0, 0)
  else if i.certified && decide (i.valueBefore + i.notional < i.free) then some (0, 0)
  else none

/-- `A1`: the lead after, from `own_after`'s answer `oa` (the own side's base as the trade books
    it), 0 below. -/
def leadAfter (oa : Nat) : Nat := oa - i.credit
/-- `z0 = max(0, V0 - H)`. -/
def excessBefore : Nat := i.valueBefore - i.free
/-- `z1 = max(0, V1 - H)`, `V1` the lead after valued at `point`, rounded down. -/
def excessAfter (oa : Nat) : Nat := pointValue (i.leadAfter oa) i.point - i.free
/-- `floor(z1² / D) - floor(z0² / D)`. -/
def cost (oa : Nat) : Nat :=
  i.excessAfter oa * i.excessAfter oa / i.width - i.excessBefore * i.excessBefore / i.width

/-- After `own_after` answered `oa`: `(0, oa)` when the lead does not grow or its excess does not
    grow; refused (36) at an excess of `2^55` or more or a premium of `2^64` or more; else the
    premium and `oa`. -/
def after (oa : Nat) : Except Nat (Nat × Nat) :=
  if i.leadAfter oa ≤ i.leadBefore then .ok (0, oa)
  else if i.excessAfter oa ≤ i.excessBefore then .ok (0, oa)
  else if 2 ^ 55 ≤ i.excessAfter oa then .error executionBoundsExceeded
  else if 2 ^ 64 ≤ i.cost oa then .error executionBoundsExceeded
  else .ok (i.cost oa, oa)

end AtIn

/-- `crowd_premium_quote_e6_at`, its closure `own_after` answering `ownAfter` on the own side's base
    (an error code or the base after): the premium and the base after (0 when not needed). -/
def premiumAt (i : AtIn) (ownAfter : Nat → Except Nat Nat) : Except Nat (Nat × Nat) :=
  match i.early with
  | some r => .ok r
  | none =>
    match ownAfter i.own with
    | .error e => .error e
    | .ok oa => i.after oa

/-! ## `crowd_premium_quote_e6` -/

/-- The fields of `MarketSolvencyVNext` the premium reads: whether it has a secure reference, its
    side block, whether it is an empty Live book (`empty_live_book`: no funded loss, no position,
    status Live), its gross base and gross entry notional. -/
structure Solv where
  secure : Bool
  side : Option Side
  emptyLive : Bool
  grossBase : Nat
  grossEntry : Nat

/-- `crowd_premium_quote_e6`: no premium at a field of 10,000 or more, on a market with a secure
    reference, or without a side block unless an empty Live book (whose block reads as zero); else
    `crowd_premium_quote_e6_at` with the shipped shift 0 and divisor 2. -/
def premium (s : Solv) (buy : Bool) (notional point backing fieldBps : Nat) (certified : Bool)
    (ownAfter : Nat → Except Nat Nat) : Except Nat (Nat × Nat) :=
  if 10000 ≤ fieldBps then .ok (0, 0)
  else if s.secure then .ok (0, 0)
  else
    match s.side with
    | some side => premiumAt ⟨side, s.grossBase, s.grossEntry, buy, notional, point, backing,
        fieldBps, certified, shippedShift, shippedDivisor⟩ ownAfter
    | none =>
      if s.emptyLive then premiumAt ⟨⟨0, 0⟩, s.grossBase, s.grossEntry, buy, notional, point,
        backing, fieldBps, certified, shippedShift, shippedDivisor⟩ ownAfter
      else .ok (0, 0)

end Spec.CrowdPremium
