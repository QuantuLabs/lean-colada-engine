/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specifications of the constants and the funding functions (module copy)

Module copy of the reused hand specifications `ColadaEngine/Spec/Basic.lean` and
`ColadaEngine/Spec/Funding.lean`, for the Lean `module` proofs: the same declarations word for
word, in the namespaces `ColadaEngineM` and `ColadaEngineM.Funding`.

Rust source: `math.rs` and `funding.rs` under `colada-engine/src` at commit 5a45cbd, as
`ColadaEngine.Spec.Basic` gives it.
-/

@[expose] public section

/-
  Shared constants, the engine's error type and the integer bounds every specification uses.
  Rust source: colada-engine/src/math.rs (constants, `MathError`).
-/
namespace ColadaEngineM

/-- `Q64_ONE`: prices are Q64.64 fixed point. -/
def Q64 : Nat := 2 ^ 64
/-- `SECURE_ONE_Q32` / `Q32_ONE_I64`. -/
def Q32 : Nat := 2 ^ 32
/-- `QUOTE_E6_SCALE`: quote amounts carry six decimals. -/
def E6 : Nat := 1000000
/-- `BPS_DENOMINATOR`. -/
def BPS : Nat := 10000
/-- `COLLATERAL_FACTOR_BPS`: token margin is credited at 50 %. -/
def CF_BPS : Nat := 5000

/-- `u64::MAX`, the largest value of a Rust `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1
/-- `u128::MAX`, the largest value of a Rust `u128`. -/
def U128_MAX : Nat := 2 ^ 128 - 1
/-- `U256::MAX`, the largest value of the engine's 256-bit integer. -/
def U256_MAX : Nat := 2 ^ 256 - 1

/-- `math.rs:5` `CollateralAtoms` (`u64`): a token collateral amount in the mint's smallest unit. -/
abbrev CollateralAtoms := Nat
/-- The values a Rust `CollateralAtoms` can hold: `0 ≤ x ≤ u64::MAX`. -/
abbrev CollateralAtoms.InRange (x : CollateralAtoms) : Prop := x ≤ U64_MAX

/-- `math.rs:6` `QuoteE6` (`u64`): a quote (USD) amount with six decimals. -/
abbrev QuoteE6 := Nat
/-- The values a Rust `QuoteE6` can hold: `0 ≤ x ≤ u64::MAX`. -/
abbrev QuoteE6.InRange (x : QuoteE6) : Prop := x ≤ U64_MAX

/-- `math.rs:7` `QuoteE6Wide` (`U256`): a quote amount with six decimals widened to 256 bits for
intermediate products. -/
abbrev QuoteE6Wide := Nat
/-- The values a Rust `QuoteE6Wide` can hold: `0 ≤ x ≤ 2^256 - 1`. -/
abbrev QuoteE6Wide.InRange (x : QuoteE6Wide) : Prop := x ≤ U256_MAX

/-- `math.rs:8` `SignedQuoteE6` (`i128`): a signed quote amount with six decimals (a profit or
a loss). -/
abbrev SignedQuoteE6 := Int
/-- The values a Rust `SignedQuoteE6` can hold: `-2^127 ≤ x ≤ 2^127 - 1`. -/
abbrev SignedQuoteE6.InRange (x : SignedQuoteE6) : Prop := -2 ^ 127 ≤ x ∧ x ≤ 2 ^ 127 - 1

/-- `math.rs:9` `PriceQ64` (`u128`): a price in Q64.64 fixed point (`Q64` is 1). -/
abbrev PriceQ64 := Nat
/-- The values a Rust `PriceQ64` can hold: `0 ≤ x ≤ u128::MAX`. -/
abbrev PriceQ64.InRange (x : PriceQ64) : Prop := x ≤ U128_MAX

/-- `MathError`, same variants and order as the Rust enum. -/
inductive MathError where
  | invalidDecimals
  | zeroPrice
  | invertedPriceBounds
  | defaultValueRejected
  | identityAddressMismatch
  | outOfEnvelope
  | u256Overflow
  | u256Underflow
  | zeroDenominator
  | invalidNarrowing
  | insufficientFreeAtoms
  deriving DecidableEq, Repr

/-- Ceiling division on naturals, `0` when the divisor is `0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

end ColadaEngineM

/-!
  Funding accrual, funding settlement and directional profit/loss.
  Rust source: colada-engine/src/funding.rs and src/math.rs:480-516 (commit 5a45cbd).

  Every function takes its Rust arguments as unbounded `Int`/`Nat` (the caller passes values
  that already fit the Rust parameter types) and checks every intermediate result against the
  width the Rust uses, returning the Rust error exactly where a `checked_*` call fails.
-/

namespace ColadaEngineM.Funding

/-- `FundingError` (funding.rs:4), same variants and order. -/
inductive FundingError where
  | overflow
  | invalidInput
  deriving DecidableEq, Repr

/-- `i64::MIN`, the smallest value of a Rust `i64`. -/
def I64_MIN : Int := -2 ^ 63
/-- `i64::MAX`, the largest value of a Rust `i64`. -/
def I64_MAX : Int := 2 ^ 63 - 1
/-- `i128::MIN`, the smallest value of a Rust `i128`. -/
def I128_MIN : Int := -2 ^ 127
/-- `i128::MAX`, the largest value of a Rust `i128`. -/
def I128_MAX : Int := 2 ^ 127 - 1

/-- `FUNDING_RATE_UNIT_SLOTS` (funding.rs:9): the rate is quoted per 9000 slots. -/
def UNIT_SLOTS : Int := 9000
/-- `Q64_ONE_I128` (funding.rs:11): one unit of a Q64.64 funding rate or index, as an `i128`. -/
def Q64_ONE_I128 : Int := 2 ^ 64

/-- `FUNDING_DEADBAND_Q32` (funding.rs:12) = (2^32 / 10000) * 5, about 0.05 %. -/
def DEADBAND_Q32 : Int := (2 ^ 32 / 10000) * 5
/-- `MAX_FUNDING_PREMIUM_Q32` (funding.rs:13) = (2^32 / 10000) * 300, about 3 %. -/
def MAX_PREMIUM_Q32 : Int := (2 ^ 32 / 10000) * 300
/-- `FUNDING_RATE_CAP_Q64_64` (funding.rs:14) = (2^64 / 10000) * 10, about 0.1 % per 9000 slots. -/
def RATE_CAP : Int := (2 ^ 64 / 10000) * 10

/-- The 0.1 % cap this file uses is exactly the Rust expression `(Q64_ONE_I128 / 10_000) * 10`
(funding.rs:14), integer division included: the cap a trader is charged against is the Rust one. -/
theorem rateCap_eq : RATE_CAP = (Q64_ONE_I128 / 10000) * 10 := by decide

/-- A `checked_*` i128 result: `Overflow` outside `[-2^127, 2^127 - 1]`. -/
def ckI128 (x : Int) : Except FundingError Int :=
  if I128_MIN ≤ x ∧ x ≤ I128_MAX then .ok x else .error .overflow

/-- A `checked_add` u64 result. -/
def ckU64 (x : Nat) : Except FundingError Nat :=
  if x ≤ U64_MAX then .ok x else .error .overflow

/-- Rust's `Ord::clamp(self, lo, hi)` (callers always pass `lo ≤ hi`). -/
def rustClamp (x lo hi : Int) : Int :=
  if x < lo then lo else if hi < x then hi else x

/-- funding.rs:26 `clamp_funding_premium_q32`: a mark/index premium smaller than 0.05 % in
    absolute value pays no funding; any larger premium is capped at ±3 %.
    `saturating_abs` maps `i64::MIN` to `i64::MAX`. -/
def clampPremium (p : Int) : Int :=
  let a := if p < 0 then min (-p) I64_MAX else p
  if a < DEADBAND_Q32 then 0 else rustClamp p (-MAX_PREMIUM_Q32) MAX_PREMIUM_Q32

/-- funding.rs:39 `div_i128_trunc_toward_zero`: Rust's `checked_div`, rounding toward zero;
    fails on a zero divisor and on `i128::MIN / -1`. -/
def divTrunc (n d : Int) : Except FundingError Int :=
  if d = 0 ∨ (n = I128_MIN ∧ d = -1) then .error .overflow else .ok (n.tdiv d)

/-- funding.rs:49 `funding_rate_q64_64_from_premium_q32`: the Q64.64 funding rate per 9000
    slots is one eighth of the clamped premium, capped at ±0.1 %.
    `checked_shl(32)` only fails for a shift ≥ 128 and `checked_div(8)` only for a zero divisor
    or `i128::MIN / -1`, so neither ever fails; the shifted value is below 2^95 in absolute
    value, so the shift never discards bits. -/
def fundingRate (p : Int) : Except FundingError Int :=
  let s := clampPremium p * 2 ^ 32
  .ok (rustClamp (s.tdiv 8) (-RATE_CAP) RATE_CAP)

/-- funding.rs:17 `FundingIndexStep`. -/
structure IndexStep where
  /-- funding.rs:18 `cumulative_funding_index_q64_64`: the cumulative funding paid per unit of
  position since the market opened, Q64.64. -/
  index : Int
  /-- funding.rs:19 `funding_rate_q64_64_per_9000_slots`: the rate in force, Q64.64 per 9000
  slots. -/
  rate : Int
  /-- funding.rs:20 `funding_index_pre_division_remainder`: the part of `rate * elapsed` not yet
  divided into the index, carried to the next accrual so no funding is lost to rounding. -/
  carry : Int
  /-- funding.rs:21 `last_funding_accrual_slot`: the slot funding was last accrued to. -/
  lastSlot : Nat
  /-- funding.rs:22 `changed`: whether the step moved anything. -/
  changed : Bool
  deriving DecidableEq, Repr

/-- funding.rs:18 `FundingIndexStep::cumulative_funding_index_q64_64`, under its Rust name. -/
abbrev IndexStep.cumulative_funding_index_q64_64 (s : IndexStep) : Int := s.index
/-- funding.rs:19 `FundingIndexStep::funding_rate_q64_64_per_9000_slots`, under its Rust name. -/
abbrev IndexStep.funding_rate_q64_64_per_9000_slots (s : IndexStep) : Int := s.rate
/-- funding.rs:20 `FundingIndexStep::funding_index_pre_division_remainder`, under its Rust name. -/
abbrev IndexStep.funding_index_pre_division_remainder (s : IndexStep) : Int := s.carry
/-- funding.rs:21 `FundingIndexStep::last_funding_accrual_slot`, under its Rust name. -/
abbrev IndexStep.last_funding_accrual_slot (s : IndexStep) : Nat := s.lastSlot

/-- funding.rs:59 `funding_index_step_q64_64`: advances the cumulative funding index by
    `rate * slots / 9000`, rounding toward zero, and keeps the exact remainder as a carry for
    the next step. Every check fails with `Overflow`, in the Rust order. -/
def indexStep (index carry : Int) (last k : Nat) (rate : Int) :
    Except FundingError IndexStep :=
  if k = 0 then .ok ⟨index, rate, carry, last, false⟩ else do
    let m ← ckI128 (rate * k)
    let num ← ckI128 (m + carry)
    let delta ← divTrunc num UNIT_SLOTS
    let d9 ← ckI128 (delta * UNIT_SLOTS)
    let rem ← ckI128 (num - d9)
    let idx ← ckI128 (index + delta)
    let slot ← ckU64 (last + k)
    .ok ⟨idx, rate, rem, slot, true⟩

/-- funding.rs:141 `div_i128_floor`: integer division rounding toward minus infinity, built
    from the truncating quotient and remainder. -/
def divFloor (n d : Int) : Except FundingError Int :=
  if d = 0 ∨ (n = I128_MIN ∧ d = -1) then .error .overflow else
    let q := n.tdiv d
    let r := n.tmod d
    if r ≠ 0 ∧ ((0 < r) ≠ (0 < d)) then ckI128 (q - 1) else .ok q

/-- funding.rs:105 `funding_pnl_for_signed_size_values`: the funding a position of
    `size` receives (negative: pays) when the index moves from `entry` to `current`, in whole
    quote atoms rounded down, the sub-atom dust (Q64 fraction) carried in `[0, 2^64)`. -/
def fundingPnl (size entry current : Int) (carry : Nat) : Except FundingError (Int × Nat) :=
  if size = 0 then .ok (0, carry) else do
    let d ← ckI128 (current - entry)
    let prod ← ckI128 (size * d)
    let neg ← ckI128 (-prod)
    let cn ← ckI128 (neg + carry)
    let pnl ← divFloor cn (2 ^ 64)
    if I64_MAX < pnl ∨ pnl < I64_MIN then .error .overflow else do
      let realized ← ckI128 (pnl * 2 ^ 64)
      let rem ← ckI128 (cn - realized)
      if rem < 0 ∨ (U64_MAX : Int) < rem then .error .overflow else
        .ok (pnl, rem.toNat)

/-- funding.rs:156 `price_pnl_for_quote_notional`: the quote profit of closing `closeAbs` of a
    position opened at `entry` at price `exec`, rounded down and saturated to the `i64` range on
    both sides (funding.rs:177: `clamp`, then `i64::try_from`). -/
def pricePnl (positionSize : Int) (closeAbs entry exec : Nat) : Except FundingError Int :=
  if positionSize = 0 ∨ closeAbs = 0 ∨ entry = 0 ∨ exec = 0 then .error .invalidInput else do
    let signed : Int := if 0 < positionSize then closeAbs else -(closeAbs : Int)
    let diff ← ckI128 ((exec : Int) - entry)
    let num ← ckI128 (diff * signed)
    let pnl ← divFloor num entry
    let v := if pnl < I64_MIN then I64_MIN else if I64_MAX < pnl then I64_MAX else pnl
    if v < I64_MIN ∨ I64_MAX < v then .error .overflow else .ok v

/-- math.rs:480 `FUNDED_MAX_ENTRY` = 2^44: the largest position size `funded_net_and_capped`
    accepts. -/
def FUNDED_MAX_ENTRY : Nat := 2 ^ 44

/-- math.rs:482 `funded_signed_floor`: the floor of a signed quotient given its magnitude's
    floor quotient and whether a remainder exists. The Rust `as i128` cast is exact for every
    call from `funded_net_and_capped` (the quotient is below 2^109, see
    `fundedNet_intermediates_fit`). -/
def fundedSignedFloor (negative : Bool) (quotient : Nat) (remainder : Bool) : Int :=
  if negative then -((quotient + (if remainder then 1 else 0) : Nat) : Int) else quotient

/-- math.rs:490 `funded_net_and_capped`: a funded position's net result in quote atoms — price
    profit/loss plus funding (only debits when `creditFunding` is false), both rounded down —
    and that net clamped between minus the allocation and plus the size. -/
def fundedNet (size : Int) (entry exit : Nat) (checkpoint current : Int) (allocated : Nat)
    (creditFunding : Bool) : Except MathError (Int × Int) :=
  let n := size.natAbs
  if n = 0 ∨ FUNDED_MAX_ENTRY < n ∨ entry = 0 ∨ exit = 0 then .error .outOfEnvelope else
    let priceMag := n * (if entry ≤ exit then exit - entry else entry - exit)
    let price := fundedSignedFloor (decide (size < 0) != decide (exit < entry))
      (priceMag / entry) (priceMag % entry != 0)
    let delta := (current - checkpoint).natAbs
    let low := n * (delta % 2 ^ 64)
    let fundingQ := n * (delta / 2 ^ 64) + low / 2 ^ 64
    let funding := fundedSignedFloor (decide (0 < size) == decide (checkpoint ≤ current))
      fundingQ (low % 2 ^ 64 != 0)
    let raw := price + if creditFunding then funding else min funding 0
    .ok (raw, rustClamp raw (-(allocated : Int)) n)

end ColadaEngineM.Funding
