/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of Colada's PropAMM pricing at the program candidate 006d4f53

Hand-written specification of Colada's PropAMM pricing at the program candidate 006d4f53
(`programs/engine/src/quote/spread.rs`, `premium.rs`, `execution.rs`), as a Lean `module`, in
plain integer arithmetic: `Nat` for the Rust unsigned values, `Int` for the signed ones. Nothing
here is extracted. Spreads are in bps × 2^32. Errors are the `u32` codes the Rust returns:
`EngineError::Custom(code)` for the `EngineError` functions, the `MatcherError` discriminant for
`max_abs_execution_closeout_price_parent_v1`. `q32FromSignedBps`, `smoothedPremium`,
`oracleDeviationOk`, `nextVolEma`, `defaultMaxTotalSpread`, `execRefused` and `execAbove` are
the definitions of `Spec/Quote.lean` (8f7606dd) word for word.

A hand-written model: `Interface.Quote` and `Interface.QuoteExecution` state the equality of the
extracted functions with it.
-/

@[expose] public section
namespace RealSpec.QuoteM

/-- `MatcherError::Overflow`. -/
def OVERFLOW : Nat := 2
/-- `MatcherError::InvalidOraclePrice`. -/
def INVALID_ORACLE_PRICE : Nat := 8
/-- `MatcherError::InvalidState`. -/
def INVALID_STATE : Nat := 11
/-- `MatcherError::VNextArithmetic`. -/
def VNEXT_ARITHMETIC : Nat := 58
/-- `MatcherError::VNextInvariant`. -/
def VNEXT_INVARIANT : Nat := 60
/-- `u64::MAX`, the largest value of a Rust `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- Ceiling division on naturals (`0` for a zero divisor). -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- `inventory_widening_q32_bps` (spread.rs:73): the inventory widening in bps × 2^32,
    `⌈|skew| · 10⁴ · cap · 2³² / (depth · max(power, 1))⌉`, capped at `cap · 2³²`; refused when
    `depth = 0`. -/
def wideningQ32 (skew : Int) (power depth cap : Nat) : Except Nat Nat :=
  if depth = 0 then .error INVALID_STATE
  else .ok (min (ceilDiv (skew.natAbs * 10000 * cap * 2 ^ 32) (depth * max power 1)) (cap * 2 ^ 32))

/-- `effective_total_spread_q32_bps` (spread.rs:42), in bps × 2^32: the base spread, plus the
    inventory widening (with the cap `maxTotal - base`), plus the volatility term
    `volEma · volMult`, the two added terms sharing the headroom `(max(base, maxTotal) - base) ·
    2³²`, the total capped at `max(base, maxTotal) · 2³²`. -/
def totalSpreadQ32 (base maxTotal power depth volMult volEma : Nat) (skew : Int) :
    Except Nat Nat :=
  match wideningQ32 skew power depth (maxTotal - base) with
  | .error e => .error e
  | .ok w =>
    let vol := min (volEma * volMult) ((max base maxTotal - base) * 2 ^ 32 - w)
    .ok (min (base * 2 ^ 32 + w + vol) (max base maxTotal * 2 ^ 32))

/-- `default_max_total_spread_bps` (spread.rs:36). -/
def defaultMaxTotalSpread (base : Nat) : Nat := min (min (2 * base) (2 ^ 16 - 1)) 5000

/-- The spread amount of `apply_spread`: `⌈price · spread / (2³² · 10⁴)⌉` for a spread in
    bps × 2^32, `u64::MAX` when it does not fit `u64`. -/
def spreadAmountQ32 (price spread : Nat) : Nat :=
  min (ceilDiv (price * spread) (2 ^ 32 * 10000)) U64_MAX

/-- `apply_spread` (spread.rs:7): a buyer (`size > 0`) pays `price + amount`, anyone else
    `max(price - amount, 1)`; saturating mode caps a buy at `u64::MAX` and floors a sell at 1,
    checked mode refuses a buy above `u64::MAX` and a sell whose amount exceeds the price. -/
def applySpreadQ32 (price spread : Nat) (size : Int) (saturate : Bool) : Except Nat Nat :=
  let s := spreadAmountQ32 price spread
  if saturate then
    if 0 < size then .ok (min (price + s) U64_MAX) else .ok (max (price - s) 1)
  else if 0 < size then
    if price + s ≤ U64_MAX then .ok (price + s) else .error OVERFLOW
  else if s ≤ price then .ok (max (price - s) 1) else .error OVERFLOW

/-- `q32_from_signed_bps` (premium.rs:59): `bps · 2³² / 10⁴` rounded toward zero, refused when it
    does not fit `i64`. -/
def q32FromSignedBps (bps : Int) : Except Nat Int :=
  let q := (bps * 2 ^ 32).tdiv 10000
  if -2 ^ 63 ≤ q ∧ q < 2 ^ 63 then .ok q else .error OVERFLOW

/-- `derive_inventory_premium_q32` (premium.rs:31): the widening of the skew with the cap
    `maxTotal`, in bps × 2^32, divided by 10⁴ (so in Q32), signed like the skew. -/
def derivePremiumQ32 (skew : Int) (power depth maxTotal : Nat) : Except Nat Int :=
  match wideningQ32 skew power depth maxTotal with
  | .error e => .error e
  | .ok w => .ok (if skew < 0 then -((w / 10000 : Nat) : Int) else ((w / 10000 : Nat) : Int))

/-- `smoothed_oracle_premium_q32` (premium.rs:47): one quarter of the way from `prev` toward
    `target`, the step rounded toward zero. -/
def smoothedPremium (prev target : Int) : Except Nat Int :=
  .ok (prev + (target - prev).tdiv 4)

/-- `apply_signed_q32_premium` (premium.rs:69): `price + price · premium / 2³²`, the division
    rounded up for a buy (`size > 0`) and down otherwise; saturating mode clamps to
    `[1, u64::MAX]`, checked mode refuses a result above `u64::MAX` and raises a result below 1
    to 1. -/
def applyPremiumQ32 (price : Nat) (prem size : Int) (saturate : Bool) : Except Nat Nat :=
  let p : Int := price * prem
  let r : Int := price + (if 0 < size then -((-p) / 2 ^ 32) else p / 2 ^ 32)
  if saturate then .ok (max 1 (min r U64_MAX)).toNat
  else if (U64_MAX : Int) < r then .error OVERFLOW else .ok (max r 1).toNat

/-- `oracle_deviation_ok` (execution.rs:12). -/
def oracleDeviationOk (prev next maxDev : Nat) : Except Nat Bool :=
  if prev = 0 ∨ next = 0 then .error INVALID_ORACLE_PRICE
  else .ok (decide ((((prev : Int) - next).natAbs * 10000) / prev ≤ maxDev))

/-- `next_vol_ema_q32` (premium.rs:7): the relative move `|next - prev| / prev` in Q32 (capped at
    `u64::MAX`), smoothed with weight 1/8 once a previous value exists. -/
def nextVolEma (prev prevPrice nextPrice : Nat) : Except Nat Nat :=
  if prevPrice = 0 then .ok prev
  else
    let sample := min (((prevPrice : Int) - nextPrice).natAbs * 2 ^ 32 / prevPrice) U64_MAX
    if prev = 0 then .ok sample else .ok (min ((prev * 7 + sample) / 8) U64_MAX)

/-- The four market pricing parameters (`ParentMarketPricingV1`). -/
structure Market where
  spread : Nat
  maxTotal : Nat
  power : Nat
  volMult : Nat

/-- The runtime pricing state (`ParentRuntimePricingV1`). -/
structure Runtime where
  point : Nat
  depth : Nat
  skew : Int
  prem : Int
  volEma : Nat

/-- `ParentExecutionQuoteV1`. -/
structure Quote where
  totalSpread : Nat
  execPrice : Nat
  nextSkew : Int
  nextPrem : Int

/-- `inventory_transition_parent_v1` (execution.rs:180): the new skew (refused when it leaves
    `i64`), the premium stepped a quarter of the way from the previous one toward the target of the
    new skew, and the premium stored for the next execution: restarted from 0 (one step from 0
    toward the target) when the previous premium is not 0 and its sign disagrees with the new
    skew's; after a trade that brings the skew nearer 0 on the same side, the target or the previous
    premium, whichever is nearer 0; otherwise the stepped premium. All three are 0 at zero skew. -/
def transitionQ32 (m : Market) (b : Runtime) (delta : Int) : Except Nat (Int × Int × Int) :=
  let ns := b.skew + delta
  if ¬(-2 ^ 63 ≤ ns ∧ ns < 2 ^ 63) then .error OVERFLOW
  else if ns = 0 then .ok (0, 0, 0)
  else
    match derivePremiumQ32 ns m.power b.depth m.maxTotal with
    | .error e => .error e
    | .ok target =>
      match smoothedPremium b.prem target with
      | .error e => .error e
      | .ok stepped =>
        if b.prem ≠ 0 ∧ decide (b.prem < 0) ≠ decide (ns < 0) then
          match smoothedPremium 0 target with
          | .error e => .error e
          | .ok s0 => .ok (ns, stepped, s0)
        else if decide (ns < 0) = decide (b.skew < 0) ∧ ns.natAbs < b.skew.natAbs then
          .ok (ns, stepped, if target.natAbs < b.prem.natAbs then target else b.prem)
        else .ok (ns, stepped, stepped)

/-- `quote_execution_parent_v1` (execution.rs:87): the mark is the point moved by the premium (the
    stepped premium in saturating mode, the stored one in checked mode), rounded against the
    trader; the total spread is the one of the new skew; the execution price is the mark with the
    spread applied on the trade's side. The quote reports the total spread in bps, rounded up, and
    the stored premium. -/
def quoteExecutionQ32 (m : Market) (b : Runtime) (delta : Int) (saturate : Bool) :
    Except Nat Quote :=
  match transitionQ32 m b delta with
  | .error e => .error e
  | .ok (ns, stepped, stored) =>
    match applyPremiumQ32 b.point (if saturate then stepped else stored) delta saturate with
    | .error e => .error e
    | .ok mark =>
      match totalSpreadQ32 m.spread m.maxTotal m.power b.depth m.volMult b.volEma ns with
      | .error e => .error e
      | .ok total =>
        match applySpreadQ32 mark total delta saturate with
        | .error e => .error e
        | .ok exec => .ok ⟨ceilDiv total (2 ^ 32), exec, ns, stored⟩

/-- The execution a caller hands to the bound check is refused: spread above the cap or a zero
    price. -/
def execRefused (maxTotal : Nat) : Option (Nat × Nat) → Bool
  | some (s, p) => decide (maxTotal < s ∨ p = 0)
  | none => false

/-- The execution price is above the bound. -/
def execAbove (bound : Nat) : Option (Nat × Nat) → Bool
  | some (_, p) => decide (bound < p)
  | none => false

/-- `max_abs_execution_closeout_price_parent_v1` (execution.rs:142): the largest buy price the
    candidate state allows (the point moved up by the full premium cap, rounded as for a buy, then
    the full spread cap `maxTotal · 2³²` applied as for a buy), and the refusals: an inconsistent
    market or state is `VNextInvariant`, an arithmetic refusal of the two steps is
    `VNextArithmetic`. -/
def maxAbsBoundQ32 (m : Market) (c : Runtime) (execution : Option (Nat × Nat)) (saturate : Bool) :
    Except Nat Nat :=
  if m.maxTotal < m.spread ∨ 5000 < m.maxTotal ∨ c.point = 0 then .error VNEXT_INVARIANT
  else
    match q32FromSignedBps m.maxTotal with
    | .error _ => .error VNEXT_ARITHMETIC
    | .ok cap =>
      if cap.natAbs < c.prem.natAbs then .error VNEXT_INVARIANT
      else if execRefused m.maxTotal execution then .error VNEXT_INVARIANT
      else
        match applyPremiumQ32 c.point cap 1 saturate with
        | .error _ => .error VNEXT_ARITHMETIC
        | .ok markHi =>
          match applySpreadQ32 markHi (m.maxTotal * 2 ^ 32) 1 saturate with
          | .error _ => .error VNEXT_ARITHMETIC
          | .ok bound =>
            if bound = 0 ∨ execAbove bound execution = true then .error VNEXT_INVARIANT
            else .ok bound

/-- `degraded_quote` (execution.rs:374): the parent quote at the carried price, saturating, any
    refusal reported as `VNextArithmetic` (58); then the closeout bound at the carried price with
    the quote's next inventory skew and stored premium, and the quote's spread and execution
    price, its refusal code kept. -/
def degradedQuoteQ32 (m : Market) (carried depth : Nat) (skew prem : Int) (vol : Nat)
    (delta : Int) : Except Nat (Quote × Nat) :=
  match quoteExecutionQ32 m ⟨carried, depth, skew, prem, vol⟩ delta true with
  | .error _ => .error VNEXT_ARITHMETIC
  | .ok q =>
    match maxAbsBoundQ32 m ⟨carried, depth, q.nextSkew, q.nextPrem, vol⟩
        (some (q.totalSpread, q.execPrice)) true with
    | .error e => .error e
    | .ok b => .ok (q, b)

end RealSpec.QuoteM
