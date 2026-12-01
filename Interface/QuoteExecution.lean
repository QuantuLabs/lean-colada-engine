/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.QuoteM
public import Spec.QuoteAdmitM
public import Spec.QuoteModesM
public import Spec.QuoteCloseM
public import Spec.QuoteResizeM

/-!
# Interface of the other quote functions of `quote/`

The other quote functions of `quote/` at the program candidate 006d4f53 (the same extraction at
d8a4d29f): in `quote/execution.rs`, `oracle_deviation_ok` (:12), the two `from_vnext`
constructors (:52, :69), `VNextMode::action` (:229) and `VNextMode::mode` (:243),
`cached_close_revision_contract` (:259), `position_lifecycle_admissible` (:280),
`position_notional_admissible` (:296), `funding_remainder_is_canonical` (:311), `position_resize`
(:319) and `observation_span_within_limit` (:416); in `quote/premium.rs`, `next_vol_ema_q32`
(:7), `smoothed_oracle_premium_q32` (:47) and `q32_from_signed_bps` (:59); in `quote/spread.rs`,
`default_max_total_spread_bps` (:36). Their signatures as Aeneas gives them, and what they
return, stated against `Spec/QuoteM.lean`, `Spec/QuoteAdmitM.lean`, `Spec/QuoteModesM.lean`,
`Spec/QuoteCloseM.lean` and `Spec/QuoteResizeM.lean`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.QuoteExecution
open RealSpec.QuoteM (Market Runtime oracleDeviationOk nextVolEma defaultMaxTotalSpread
  q32FromSignedBps smoothedPremium)
open RealSpec.QuoteAdmitM RealSpec.QuoteModesM RealSpec.QuoteCloseM RealSpec.QuoteResizeM

/-- The mode is `Open`. -/
def isOpen : Mode → Bool
  | .open_ => true
  | _ => false

/-- The mode is `CloseFull`. -/
def isCloseFull : Mode → Bool
  | .closeFull => true
  | _ => false

/-- The three revisions of a `[u64; 3]`. -/
def tri (a : Std.Array Std.U64 3#usize) : Nat × Nat × Nat :=
  ((a.val.getD 0 0#u64).val, (a.val.getD 1 0#u64).val, (a.val.getD 2 0#u64).val)

/-- The extracted functions, with the error type of the extraction (`EngineError`, read through
    `code`), `VNextMode` and `PositionResize` read as the modes of the specifications, the ten
    fields of `PositionVNext` that `position_resize` reads, the two input slots of
    `CollateralObservation`, the four fields of `ParentMarketPricingV1` and the five of
    `ParentRuntimePricingV1`. -/
structure Model where
  E : Type
  code : E → Nat
  VMode : Type
  spec_mode : VMode → Mode
  PR : Type
  spec_resize : PR → Resize
  Position : Type
  status : Position → Std.U8
  signed_size_quote_e6 : Position → Std.I64
  entry_price_parent_mantissa : Position → Std.U64
  entry_notional_quote_e6 : Position → Std.U64
  pnl_remainder : Position → Std.I128
  funding_checkpoint : Position → Std.I128
  funding_remainder : Position → Std.I128
  forced_close_reward_revision : Position → Std.U64
  final_nonce : Position → Std.U64
  terminal_transition_nonce : Position → Std.U64
  Obs : Type
  input0_slot : Obs → Std.U64
  input1_slot : Obs → Std.U64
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
  oracle_deviation_ok : Std.U64 → Std.U64 → Std.U16 → Result (core.result.Result Bool E)
  market_from_vnext : Std.U16 → Std.U16 → Std.U16 → Std.U16 → Result Mkt
  runtime_from_vnext : Std.U64 → Std.U64 → Std.I64 → Std.I64 → Std.U64 → Result Rt
  action : VMode → Result Std.U8
  mode : VMode → Result Std.U8
  cached_close_revision_contract : Std.Array Std.U64 3#usize → Std.Array Std.U64 3#usize →
    Std.Array Std.U64 3#usize → Bool → Bool → Result Bool
  position_lifecycle_admissible : VMode → Std.U8 → Std.U8 → Std.U8 → Result Bool
  position_notional_admissible : VMode → Std.U64 → Std.U64 → Std.U64 → Std.U64 → Result Bool
  funding_remainder_is_canonical : Position → Result Bool
  position_resize : Position → Std.I64 → VMode → Result (core.result.Result PR E)
  observation_span_within_limit : Option Std.U64 → Obs → Result Bool
  next_vol_ema_q32 : Std.U64 → Std.U64 → Std.U64 → Result (core.result.Result Std.U64 E)
  smoothed_oracle_premium_q32 : Std.I64 → Std.I64 → Result (core.result.Result Std.I64 E)
  q32_from_signed_bps : Std.I64 → Result (core.result.Result Std.I64 E)
  default_max_total_spread_bps : Std.U16 → Result Std.U16

/-- A `PositionVNext` read through the ten fields `position_resize` reads. -/
def Model.pos (m : Model) (p : m.Position) : RealSpec.QuoteResizeM.Pos :=
  ⟨(m.status p).val, (m.signed_size_quote_e6 p).val, (m.entry_price_parent_mantissa p).val,
    (m.entry_notional_quote_e6 p).val, (m.pnl_remainder p).val, (m.funding_checkpoint p).val,
    (m.funding_remainder p).val, (m.forced_close_reward_revision p).val, (m.final_nonce p).val,
    (m.terminal_transition_nonce p).val⟩

/-- A `ParentMarketPricingV1` read through its four fields. -/
def Model.market (m : Model) (x : m.Mkt) : Market :=
  ⟨(m.spread_bps x).val, (m.max_total_spread_bps x).val, (m.fast_curve_power x).val,
    (m.volatility_spread_multiplier_bps x).val⟩

/-- A `ParentRuntimePricingV1` read through its five fields. -/
def Model.runtime (m : Model) (x : m.Rt) : Runtime :=
  ⟨(m.point_price x).val, (m.depth_quote_e6 x).val, (m.inventory_skew_quote_e6 x).val,
    (m.oracle_premium_q32 x).val, (m.vol_ema_q32 x).val⟩

/-- On every input, each function returns (no panic, no failed arithmetic check) and its result
    reads as the specification of the same name: a Boolean as itself, an `Ok` value as its number
    (through `spec_resize` for a resize), an `Err` as its code. The reading of a mode tells the
    eleven modes apart. -/
structure Refines (m : Model) : Prop where
  spec_mode_injective : ∀ a b, m.spec_mode a = m.spec_mode b → a = b
  oracle_deviation_ok : ∀ (prev next : Std.U64) (maxDev : Std.U16),
    Interface.Refines m.code (m.oracle_deviation_ok prev next maxDev) id
      (oracleDeviationOk prev.val next.val maxDev.val)
  market_from_vnext : ∀ (a b c d : Std.U16), ∃ x, m.market_from_vnext a b c d = ok x ∧
    m.market x = ⟨a.val, b.val, c.val, d.val⟩
  runtime_from_vnext : ∀ (p d : Std.U64) (k q : Std.I64) (v : Std.U64),
    ∃ x, m.runtime_from_vnext p d k q v = ok x ∧ m.runtime x = ⟨p.val, d.val, k.val, q.val, v.val⟩
  action : ∀ x, ∃ a, m.action x = ok a ∧ a.val = (actionMode (m.spec_mode x)).1
  mode : ∀ x, ∃ a, m.mode x = ok a ∧ a.val = (actionMode (m.spec_mode x)).2
  cached_close_revision_contract : ∀ r o q pn cn,
    m.cached_close_revision_contract r o q pn cn =
      ok (cachedCloseRevision (tri r) (tri o) (tri q) pn cn)
  position_lifecycle_admissible : ∀ x (ms rs pl : Std.U8),
    m.position_lifecycle_admissible x ms rs pl =
      ok (lifecycleAdmissible (isOpen (m.spec_mode x)) (isCloseFull (m.spec_mode x)) ms.val rs.val
        pl.val)
  position_notional_admissible : ∀ x (mag lo hi cap : Std.U64),
    m.position_notional_admissible x mag lo hi cap =
      ok (notionalAdmissible (isOpen (m.spec_mode x)) (isCloseFull (m.spec_mode x)) mag.val lo.val
        hi.val cap.val)
  funding_remainder_is_canonical : ∀ p,
    m.funding_remainder_is_canonical p =
      ok (fundingRemainderCanonical (m.pos p).size (m.pos p).fundingRemainder)
  position_resize : ∀ p (d : Std.I64) x,
    Interface.Refines m.code (m.position_resize p d x) m.spec_resize
      (positionResize (isOpen (m.spec_mode x)) (isCloseFull (m.spec_mode x)) (m.pos p) d.val)
  observation_span_within_limit : ∀ (o : Option Std.U64) c,
    m.observation_span_within_limit o c =
      ok (observationSpanOk (o.map (·.val)) (m.input0_slot c).val (m.input1_slot c).val)
  next_vol_ema_q32 : ∀ (prev pp np : Std.U64),
    Interface.Refines m.code (m.next_vol_ema_q32 prev pp np) (·.val)
      (nextVolEma prev.val pp.val np.val)
  smoothed_oracle_premium_q32 : ∀ (prev target : Std.I64),
    Interface.Refines m.code (m.smoothed_oracle_premium_q32 prev target) (·.val)
      (smoothedPremium prev.val target.val)
  q32_from_signed_bps : ∀ (b : Std.I64),
    Interface.Refines m.code (m.q32_from_signed_bps b) (·.val) (q32FromSignedBps b.val)
  default_max_total_spread_bps : ∀ (b : Std.U16),
    ∃ z, m.default_max_total_spread_bps b = ok z ∧ z.val = defaultMaxTotalSpread b.val

end Interface.QuoteExecution
