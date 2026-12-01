/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.QuoteM
public import Spec.PolicyM

/-!
# Interface of the quote functions of `quote/`

The quote functions of `quote/` at the program candidate 006d4f53 (`006d4f53` of the Colada
program repository; `quote/` is the same at 3131d3ec): `inventory_widening_q32_bps`
(spread.rs:73), `effective_total_spread_q32_bps` (spread.rs:42), `apply_spread` (spread.rs:7),
`apply_signed_q32_premium` (premium.rs:69), `derive_inventory_premium_q32` (premium.rs:31),
`inventory_transition_parent_v1` (execution.rs:180), `quote_execution_parent_v1`
(execution.rs:87), `max_abs_execution_closeout_price_parent_v1` (execution.rs:142),
`degraded_quote` (execution.rs:374) and `execution_guard_for_status_and_oracle` (guard.rs:23).
Their signatures as Aeneas gives them, and what they return, read through the fields of
`ParentMarketPricingV1`, `ParentRuntimePricingV1`, `ParentExecutionQuoteV1`,
`MatcherMarketVNext` and `MatcherRuntimeVNext` and stated against `Spec/QuoteM.lean` and
`Spec/PolicyM.lean`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Quote
open RealSpec.QuoteM (Market Runtime Quote wideningQ32 totalSpreadQ32 applySpreadQ32
  applyPremiumQ32 derivePremiumQ32 transitionQ32 quoteExecutionQ32 maxAbsBoundQ32
  degradedQuoteQ32)

/-- The extracted functions, with the error types of the extraction (`EngineError` read through
    `code`, `MatcherError` through `mcode`), the four fields of `ParentMarketPricingV1`, the five of
    `ParentRuntimePricingV1`, the four of `ParentExecutionQuoteV1`, and the fields of
    `MatcherMarketVNext` and `MatcherRuntimeVNext` that `degraded_quote` reads. -/
structure Model where
  E : Type
  code : E → Nat
  ME : Type
  mcode : ME → Nat
  Mkt : Type
  spread_bps : Mkt → Std.U16
  max_total_spread_bps : Mkt → Std.U16
  fast_curve_power : Mkt → Std.U16
  volatility_spread_multiplier_bps : Mkt → Std.U16
  Rt : Type
  point_price : Rt → Std.U64
  depth_quote_e6 : Rt → Std.U64
  inventory_skew_quote_e6 : Rt → Std.I64
  oracle_premium_q32 : Rt → Std.I64
  vol_ema_q32 : Rt → Std.U64
  Q : Type
  total_spread_bps : Q → Std.U16
  execution_price : Q → Std.U64
  next_inventory_skew_quote_e6 : Q → Std.I64
  next_oracle_premium_q32 : Q → Std.I64
  MM : Type
  mm_spread_bps : MM → Std.U16
  mm_max_total_spread_bps : MM → Std.U16
  mm_fast_curve_power : MM → Std.U16
  mm_volatility_spread_multiplier_bps : MM → Std.U16
  MR : Type
  mr_depth_quote_e6 : MR → Std.U64
  mr_inventory_skew_quote_e6 : MR → Std.I64
  mr_oracle_premium_q32 : MR → Std.I64
  mr_vol_ema_q32 : MR → Std.U64
  inventory_widening_q32_bps : Std.I64 → Std.U16 → Std.U64 → Std.U16 →
    Result (core.result.Result Std.U64 E)
  effective_total_spread_q32_bps : Std.U16 → Std.U16 → Std.U16 → Std.U64 → Std.U16 → Std.U64 →
    Std.I64 → Result (core.result.Result Std.U64 E)
  apply_spread : Std.U64 → Std.U64 → Std.I64 → Bool → Result (core.result.Result Std.U64 E)
  apply_signed_q32_premium : Std.U64 → Std.I64 → Std.I64 → Bool →
    Result (core.result.Result Std.U64 E)
  derive_inventory_premium_q32 : Std.I64 → Std.U16 → Std.U64 → Std.U16 →
    Result (core.result.Result Std.I64 E)
  inventory_transition_parent_v1 : Mkt → Rt → Std.I64 →
    Result (core.result.Result (Std.I64 × Std.I64 × Std.I64) E)
  quote_execution_parent_v1 : Mkt → Rt → Std.I64 → Bool → Result (core.result.Result Q E)
  max_abs_execution_closeout_price_parent_v1 : Mkt → Rt → Option (Std.U16 × Std.U64) → Bool →
    Result (core.result.Result Std.U64 ME)
  degraded_quote : MM → MR → Std.U64 → Std.I64 → Result (core.result.Result (Q × Std.U64) E)
  execution_guard_for_status_and_oracle : Std.U8 → Std.U8 → Result Std.U8

/-- A `ParentMarketPricingV1` read through its four fields. -/
def Model.market (m : Model) (x : m.Mkt) : Market :=
  ⟨(m.spread_bps x).val, (m.max_total_spread_bps x).val, (m.fast_curve_power x).val,
    (m.volatility_spread_multiplier_bps x).val⟩

/-- A `ParentRuntimePricingV1` read through its five fields. -/
def Model.runtime (m : Model) (x : m.Rt) : Runtime :=
  ⟨(m.point_price x).val, (m.depth_quote_e6 x).val, (m.inventory_skew_quote_e6 x).val,
    (m.oracle_premium_q32 x).val, (m.vol_ema_q32 x).val⟩

/-- A `ParentExecutionQuoteV1` read through its four fields. -/
def Model.quote (m : Model) (q : m.Q) : Quote :=
  ⟨(m.total_spread_bps q).val, (m.execution_price q).val, (m.next_inventory_skew_quote_e6 q).val,
    (m.next_oracle_premium_q32 q).val⟩

/-- The four pricing fields of a `MatcherMarketVNext`, read as a market. -/
def Model.matcherMarket (m : Model) (x : m.MM) : Market :=
  ⟨(m.mm_spread_bps x).val, (m.mm_max_total_spread_bps x).val, (m.mm_fast_curve_power x).val,
    (m.mm_volatility_spread_multiplier_bps x).val⟩

/-- On every input, each function returns (no panic, no failed arithmetic check) and its Rust
    result reads as the specification of the same name: an `Ok` value as its number (as a triple of
    numbers for `inventory_transition_parent_v1`, through `Model.quote` for a quote), an `Err` as
    its code. `degraded_quote` reads the carried price, the depth, skew, premium and volatility of
    the matcher runtime and the four pricing fields of the matcher market.
    `execution_guard_for_status_and_oracle` returns `RealSpec.PolicyM.executionGuard`. -/
structure Refines (m : Model) : Prop where
  inventory_widening_q32_bps : ∀ (skew : Std.I64) (power : Std.U16) (depth : Std.U64)
    (cap : Std.U16),
    Interface.Refines m.code (m.inventory_widening_q32_bps skew power depth cap) (·.val)
      (wideningQ32 skew.val power.val depth.val cap.val)
  effective_total_spread_q32_bps : ∀ (base maxTotal power : Std.U16) (depth : Std.U64)
    (volMult : Std.U16) (volEma : Std.U64) (skew : Std.I64),
    Interface.Refines m.code
      (m.effective_total_spread_q32_bps base maxTotal power depth volMult volEma skew) (·.val)
      (totalSpreadQ32 base.val maxTotal.val power.val depth.val volMult.val volEma.val skew.val)
  apply_spread : ∀ (price spread : Std.U64) (size : Std.I64) (saturate : Bool),
    Interface.Refines m.code (m.apply_spread price spread size saturate) (·.val)
      (applySpreadQ32 price.val spread.val size.val saturate)
  apply_signed_q32_premium : ∀ (price : Std.U64) (prem size : Std.I64) (saturate : Bool),
    Interface.Refines m.code (m.apply_signed_q32_premium price prem size saturate) (·.val)
      (applyPremiumQ32 price.val prem.val size.val saturate)
  derive_inventory_premium_q32 : ∀ (skew : Std.I64) (power : Std.U16) (depth : Std.U64)
    (maxTotal : Std.U16),
    Interface.Refines m.code (m.derive_inventory_premium_q32 skew power depth maxTotal) (·.val)
      (derivePremiumQ32 skew.val power.val depth.val maxTotal.val)
  inventory_transition_parent_v1 : ∀ (mk : m.Mkt) (rt : m.Rt) (delta : Std.I64),
    Interface.Refines m.code (m.inventory_transition_parent_v1 mk rt delta)
      (fun p => (p.1.val, p.2.1.val, p.2.2.val))
      (transitionQ32 (m.market mk) (m.runtime rt) delta.val)
  quote_execution_parent_v1 : ∀ (mk : m.Mkt) (rt : m.Rt) (delta : Std.I64) (saturate : Bool),
    Interface.Refines m.code (m.quote_execution_parent_v1 mk rt delta saturate) m.quote
      (quoteExecutionQ32 (m.market mk) (m.runtime rt) delta.val saturate)
  max_abs_execution_closeout_price_parent_v1 : ∀ (mk : m.Mkt) (rt : m.Rt)
    (execution : Option (Std.U16 × Std.U64)) (saturate : Bool),
    Interface.Refines m.mcode (m.max_abs_execution_closeout_price_parent_v1
        mk rt execution saturate)
      (·.val)
      (maxAbsBoundQ32 (m.market mk) (m.runtime rt) (execution.map fun p => (p.1.val, p.2.val))
        saturate)
  degraded_quote : ∀ (mm : m.MM) (mr : m.MR) (carried : Std.U64) (delta : Std.I64),
    Interface.Refines m.code (m.degraded_quote mm mr carried delta)
      (fun p => (m.quote p.1, p.2.val))
      (degradedQuoteQ32 (m.matcherMarket mm) carried.val (m.mr_depth_quote_e6 mr).val
        (m.mr_inventory_skew_quote_e6 mr).val (m.mr_oracle_premium_q32 mr).val
        (m.mr_vol_ema_q32 mr).val delta.val)
  execution_guard_for_status_and_oracle : ∀ (status oracle : Std.U8),
    ∃ g, m.execution_guard_for_status_and_oracle status oracle = ok g ∧
      g.val = RealSpec.PolicyM.executionGuard status.val oracle.val

end Interface.Quote
