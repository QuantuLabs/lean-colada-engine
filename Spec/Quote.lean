/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

/-!
# Specification of the PropAMM pricing of `quote/`

Hand-written specification of Colada's PropAMM pricing, `programs/engine/src/quote/`
(`spread.rs`, `premium.rs`, `execution.rs`, commit 8f7606dd), in plain integer arithmetic:
`Nat` for the Rust unsigned values, `Int` for the signed ones. Nothing here is extracted.
Errors are the `u32` codes the Rust returns: `EngineError::Custom(code)` for the `EngineError`
functions, the `MatcherError` discriminant for `max_abs_execution_closeout_price_parent_v1`.
-/

namespace RealSpec.Quote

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

/-- `inventory_widening_bps` (spread.rs:64): the inventory widening in bps,
    `⌊|skew| · cap · 10⁴ / (depth · max(power, 1))⌋`, capped at `cap`; refused when `depth = 0`. -/
def inventoryWidening (skew : Int) (power depth cap : Nat) : Except Nat Nat :=
  if depth = 0 then .error INVALID_STATE
  else if cap = 0 then .ok 0
  else .ok (min (skew.natAbs * cap * 10000 / (depth * max power 1)) cap)

/-- `effective_total_spread_bps` (spread.rs:36): base spread, plus the inventory widening, plus the
    volatility term `⌊volEma · volMult / 2³²⌋`, the two added terms sharing the headroom
    `max(base, maxTotal) - base`, the total capped at `max(base, maxTotal)`. -/
def effectiveTotalSpread (base maxTotal power depth volMult volEma : Nat) (skew : Int) :
    Except Nat Nat :=
  match inventoryWidening skew power depth (max base maxTotal - base) with
  | .error e => .error e
  | .ok w =>
    let vol := min (volEma * volMult / 2 ^ 32) (max base maxTotal - base - w)
    .ok (min (base + w + vol) (max base maxTotal))

/-- `default_max_total_spread_bps` (spread.rs:31). -/
def defaultMaxTotalSpread (base : Nat) : Nat := min (min (2 * base) (2 ^ 16 - 1)) 5000

/-- The spread amount of `apply_spread`: `⌊price · bps / 10⁴⌋`, kept to its low 64 bits
    (`as u64`). Below `bps ≤ 10⁴` nothing is cut (`spreadAmount_exact`). -/
def spreadAmount (price bps : Nat) : Nat := (price * bps / 10000) % 2 ^ 64

/-- `apply_spread` (spread.rs:6): a buyer (`size > 0`) pays `price + amount`, anyone else
    `price - amount`; saturating mode clamps to `[.., u64::MAX]` for a buyer and `[1, ..]` for a
    seller, checked mode refuses an out-of-range result. -/
def applySpread (price bps : Nat) (size : Int) (saturate : Bool) : Except Nat Nat :=
  let s := spreadAmount price bps
  if saturate then
    if 0 < size then .ok (min (price + s) U64_MAX) else .ok (max (price - s) 1)
  else if 0 < size then
    if price + s ≤ U64_MAX then .ok (price + s) else .error OVERFLOW
  else if s ≤ price then .ok (price - s) else .error OVERFLOW

/-- `q32_from_signed_bps` (premium.rs:64): `bps · 2³² / 10⁴` rounded toward zero, refused when it
    does not fit `i64`. -/
def q32FromSignedBps (bps : Int) : Except Nat Int :=
  let q := (bps * 2 ^ 32).tdiv 10000
  if -2 ^ 63 ≤ q ∧ q < 2 ^ 63 then .ok q else .error OVERFLOW

/-- `derive_inventory_premium_q32` (premium.rs:31): the widening of the skew, signed like the
    skew, in Q32. -/
def deriveInventoryPremium (skew : Int) (power depth maxTotal : Nat) : Except Nat Int :=
  match inventoryWidening skew power depth maxTotal with
  | .error e => .error e
  | .ok w => q32FromSignedBps (if skew < 0 then -(w : Int) else w)

/-- `smoothed_oracle_premium_q32` (premium.rs:52): one quarter of the way from `prev` toward
    `target`, the step rounded toward zero. -/
def smoothedPremium (prev target : Int) : Except Nat Int :=
  .ok (prev + (target - prev).tdiv 4)

/-- `apply_signed_q32_premium` (premium.rs:73): `price + ⌊price · premium / 2³²⌋` (floor: the
    divisor is positive); saturating mode clamps to `[1, u64::MAX]`, checked mode refuses a result
    outside it. -/
def applyPremium (price : Nat) (prem : Int) (saturate : Bool) : Except Nat Nat :=
  let r : Int := price + (price * prem) / 2 ^ 32
  if saturate then .ok (max 1 (min r U64_MAX)).toNat
  else if r ≤ 0 ∨ (U64_MAX : Int) < r then .error OVERFLOW else .ok r.toNat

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

/-- `inventory_transition_parent_v1` (execution.rs:151): the new skew (refused when it leaves
    `i64`) and the premium moved toward the target of the new skew (zero at zero skew). -/
def inventoryTransition (m : Market) (b : Runtime) (delta : Int) : Except Nat (Int × Int) :=
  let ns := b.skew + delta
  if ¬(-2 ^ 63 ≤ ns ∧ ns < 2 ^ 63) then .error OVERFLOW
  else if ns = 0 then .ok (ns, 0)
  else
    match deriveInventoryPremium ns m.power b.depth m.maxTotal with
    | .error e => .error e
    | .ok target =>
      match smoothedPremium b.prem target with
      | .error e => .error e
      | .ok np => .ok (ns, np)

/-- `quote_execution_parent_v1` (execution.rs:88): mark = point moved by the new premium; total
    spread of the new skew; execution price = mark with the spread applied on the trade's side. -/
def quoteExecution (m : Market) (b : Runtime) (delta : Int) (saturate : Bool) : Except Nat Quote :=
  match inventoryTransition m b delta with
  | .error e => .error e
  | .ok (ns, np) =>
    match applyPremium b.point np saturate with
    | .error e => .error e
    | .ok mark =>
      match effectiveTotalSpread m.spread m.maxTotal m.power b.depth m.volMult b.volEma ns with
      | .error e => .error e
      | .ok total =>
        match applySpread mark total delta saturate with
        | .error e => .error e
        | .ok exec => .ok ⟨total, exec, ns, np⟩

/-- The execution a caller hands to the bound check is refused: spread above the cap or a zero
    price. -/
def execRefused (maxTotal : Nat) : Option (Nat × Nat) → Bool
  | some (s, p) => decide (maxTotal < s ∨ p = 0)
  | none => false

/-- The execution price is above the bound. -/
def execAbove (bound : Nat) : Option (Nat × Nat) → Bool
  | some (_, p) => decide (bound < p)
  | none => false

/-- `max_abs_execution_closeout_price_parent_v1` (execution.rs:118): the largest buy price the
    candidate state allows (point moved by the full premium cap, then the full spread cap), and
    the refusals: an inconsistent market or state is `VNextInvariant`, an arithmetic refusal of
    the two steps is `VNextArithmetic`. -/
def maxAbsBound (m : Market) (c : Runtime) (execution : Option (Nat × Nat)) (saturate : Bool) :
    Except Nat Nat :=
  if m.maxTotal < m.spread ∨ 5000 < m.maxTotal ∨ c.point = 0 then .error VNEXT_INVARIANT
  else
    match q32FromSignedBps m.maxTotal with
    | .error _ => .error VNEXT_ARITHMETIC
    | .ok cap =>
      if cap.natAbs < c.prem.natAbs then .error VNEXT_INVARIANT
      else if execRefused m.maxTotal execution then .error VNEXT_INVARIANT
      else
        match applyPremium c.point cap saturate with
        | .error _ => .error VNEXT_ARITHMETIC
        | .ok markHi =>
          match applySpread markHi m.maxTotal 1 saturate with
          | .error _ => .error VNEXT_ARITHMETIC
          | .ok bound =>
            if bound = 0 ∨ execAbove bound execution = true then .error VNEXT_INVARIANT
            else .ok bound

end RealSpec.Quote
