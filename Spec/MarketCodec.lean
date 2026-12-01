/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CodecBytes

/-!
# Hand specification of the market record of `state/matcher.rs`

Hand specification of the market record of `state/matcher.rs` (`MatcherMarketVNext`, 576 bytes),
programs/engine at the program candidate d8a4d29f: the record, with each `[u8; 32]` as its 32 bytes,
each unsigned integer as its value, `max_staleness_secs` (`i64`) and `price_exponent` (`i32`) as the
value of their bits (two's complement); the 576 bytes `encode` writes (matcher.rs:269), and what
`decode` (matcher.rs:196) returns. Plain Lean; nothing here is extracted.

A hand-written model: `Interface.MarketCodec` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace Spec.MarketCodec
open Spec.CodecBytes

/-- `MatcherError::VNextAccountLength`, read as its code: `EngineError::Custom(40)`. -/
def VNEXT_ACCOUNT_LENGTH : Nat := 40
/-- `MatcherError::VNextAccountDiscriminator`: `EngineError::Custom(41)`. -/
def VNEXT_ACCOUNT_DISCRIMINATOR : Nat := 41
/-- `MatcherError::VNextAccountVersion`: `EngineError::Custom(42)`. -/
def VNEXT_ACCOUNT_VERSION : Nat := 42
/-- `MatcherError::VNextAccountReserved`: `EngineError::Custom(43)`. -/
def VNEXT_ACCOUNT_RESERVED : Nat := 43

/-- A `MatcherMarketVNext`, its fields in the order of the Rust struct (matcher.rs:142): each
    `[u8; 32]` as its 32 bytes, each unsigned integer as its value, `max_staleness_secs` and
    `price_exponent` as the value of their 64 and 32 bits. -/
structure Record where
  close_phase : Nat
  status : Nat
  bump : Nat
  template_id : Nat
  template_version : Nat
  market_incarnation : Nat
  market : List Nat
  runtime : List Nat
  view : List Nat
  collateral_descriptor : List Nat
  descriptor_hash : List Nat
  quote_mint : List Nat
  quote_decimals : Nat
  collateral_factor_bps : Nat
  conversion_mode : Nat
  collateral_price_config : List Nat
  last_collateral_price_revision : Nat
  forced_close_reward_revision : Nat
  terminal_positive_quote_e6_total : Nat
  position_obligation_count : Nat
  capabilities : Nat
  market_revision : Nat
  market_oracle_policy : List Nat
  market_feed_config : List Nat
  market_feed_id : List Nat
  market_policy_hash : List Nat
  max_staleness_secs : Nat
  price_exponent : Nat
  max_confidence_bps : Nat
  spread_bps : Nat
  initial_margin_bps : Nat
  maintenance_margin_bps : Nat
  max_total_spread_bps : Nat
  fast_curve_power : Nat
  volatility_spread_multiplier_bps : Nat
  max_trader_open_interest_bps : Nat
  max_strategy_open_interest_bps : Nat
  model_version : Nat
  position_lot_decimals : Nat
  oracle_enabled : Nat
  market_class : Nat
  max_position_notional_quote_e6 : Nat
  min_position_notional_quote_e6 : Nat
  min_activation_depth_quote_e6 : Nat
  created_slot : Nat
  transition_nonce : Nat
  market_seed : List Nat
  creator : List Nat
  execution_lookup_table_recent_slot : Nat
  deriving DecidableEq

/-- The ranges of the Rust types of the fields: each byte below `2^8`, each `[u8; 32]` 32 bytes,
    each integer below 2 to the power of its width. -/
def Fits (r : Record) : Prop :=
  r.close_phase < 2 ^ 8 ∧ r.status < 2 ^ 8 ∧ r.bump < 2 ^ 8 ∧ r.template_id < 2 ^ 16 ∧
    r.template_version < 2 ^ 16 ∧ r.market_incarnation < 2 ^ 64 ∧ Key r.market ∧ Key r.runtime ∧
    Key r.view ∧ Key r.collateral_descriptor ∧ Key r.descriptor_hash ∧ Key r.quote_mint ∧
    r.quote_decimals < 2 ^ 8 ∧ r.collateral_factor_bps < 2 ^ 16 ∧ r.conversion_mode < 2 ^ 8 ∧
    Key r.collateral_price_config ∧ r.last_collateral_price_revision < 2 ^ 64 ∧
    r.forced_close_reward_revision < 2 ^ 64 ∧ r.terminal_positive_quote_e6_total < 2 ^ 64 ∧
    r.position_obligation_count < 2 ^ 32 ∧ r.capabilities < 2 ^ 64 ∧
    r.market_revision < 2 ^ 64 ∧ Key r.market_oracle_policy ∧ Key r.market_feed_config ∧
    Key r.market_feed_id ∧ Key r.market_policy_hash ∧ r.max_staleness_secs < 2 ^ 64 ∧
    r.price_exponent < 2 ^ 32 ∧ r.max_confidence_bps < 2 ^ 16 ∧ r.spread_bps < 2 ^ 16 ∧
    r.initial_margin_bps < 2 ^ 16 ∧ r.maintenance_margin_bps < 2 ^ 16 ∧
    r.max_total_spread_bps < 2 ^ 16 ∧ r.fast_curve_power < 2 ^ 16 ∧
    r.volatility_spread_multiplier_bps < 2 ^ 16 ∧ r.max_trader_open_interest_bps < 2 ^ 16 ∧
    r.max_strategy_open_interest_bps < 2 ^ 16 ∧ r.model_version < 2 ^ 16 ∧
    r.position_lot_decimals < 2 ^ 8 ∧ r.oracle_enabled < 2 ^ 8 ∧ r.market_class < 2 ^ 8 ∧
    r.max_position_notional_quote_e6 < 2 ^ 64 ∧ r.min_position_notional_quote_e6 < 2 ^ 64 ∧
    r.min_activation_depth_quote_e6 < 2 ^ 64 ∧ r.created_slot < 2 ^ 64 ∧
    r.transition_nonce < 2 ^ 64 ∧ Key r.market_seed ∧ Key r.creator ∧
    r.execution_lookup_table_recent_slot < 2 ^ 64

/-- `MARKET_DISCRIMINATOR`, `b"mktclv16"`. -/
def DISC : List Nat := [109, 107, 116, 99, 108, 118, 49, 54]

/-- The 576 bytes `encode` writes (matcher.rs:270-321): it starts from 576 zero bytes and writes the
    discriminator at 0, the version 1 at 8, then each field at its offset, integers little-endian;
    bytes 11..16 stay zero. Offsets: status 9, bump 10, template_id 16, template_version 18,
    market_incarnation 20, market 28, runtime 60, view 92, collateral_descriptor 124,
    descriptor_hash 156, quote_mint 188, quote_decimals 220, collateral_factor_bps 221,
    conversion_mode 223, collateral_price_config 224, last_collateral_price_revision 256,
    forced_close_reward_revision 264, terminal_positive_quote_e6_total 272,
    position_obligation_count 280, capabilities 284, market_revision 292, market_oracle_policy 300,
    market_feed_config 332, market_feed_id 364, market_policy_hash 396, max_staleness_secs 428,
    price_exponent 436, max_confidence_bps 440, spread_bps 442, initial_margin_bps 444,
    maintenance_margin_bps 446, max_total_spread_bps 448, fast_curve_power 450,
    volatility_spread_multiplier_bps 452, max_trader_open_interest_bps 454,
    max_strategy_open_interest_bps 456, model_version 458, position_lot_decimals 460, oracle_enabled
    461, market_class 462, close_phase 463, max_position_notional_quote_e6 464,
    min_position_notional_quote_e6 472, min_activation_depth_quote_e6 480, created_slot 488,
    transition_nonce 496, market_seed 504, creator 536, execution_lookup_table_recent_slot 568. -/
def bytes (r : Record) : List Nat :=
  DISC ++ ([1] ++ ([r.status] ++ ([r.bump] ++ (zeros 5 ++ (le 2 r.template_id ++ (
    le 2 r.template_version ++ (le 8 r.market_incarnation ++ (r.market ++ (r.runtime ++ (
    r.view ++ (r.collateral_descriptor ++ (r.descriptor_hash ++ (r.quote_mint ++ (
    [r.quote_decimals] ++ (le 2 r.collateral_factor_bps ++ ([r.conversion_mode] ++ (
    r.collateral_price_config ++ (le 8 r.last_collateral_price_revision ++ (
    le 8 r.forced_close_reward_revision ++ (le 8 r.terminal_positive_quote_e6_total ++ (
    le 4 r.position_obligation_count ++ (le 8 r.capabilities ++ (le 8 r.market_revision ++ (
    r.market_oracle_policy ++ (r.market_feed_config ++ (r.market_feed_id ++ (
    r.market_policy_hash ++ (le 8 r.max_staleness_secs ++ (le 4 r.price_exponent ++ (
    le 2 r.max_confidence_bps ++ (le 2 r.spread_bps ++ (le 2 r.initial_margin_bps ++ (
    le 2 r.maintenance_margin_bps ++ (le 2 r.max_total_spread_bps ++ (
    le 2 r.fast_curve_power ++ (le 2 r.volatility_spread_multiplier_bps ++ (
    le 2 r.max_trader_open_interest_bps ++ (le 2 r.max_strategy_open_interest_bps ++ (
    le 2 r.model_version ++ ([r.position_lot_decimals] ++ ([r.oracle_enabled] ++ (
    [r.market_class] ++ ([r.close_phase] ++ (le 8 r.max_position_notional_quote_e6 ++ (
    le 8 r.min_position_notional_quote_e6 ++ (le 8 r.min_activation_depth_quote_e6 ++ (
    le 8 r.created_slot ++ (le 8 r.transition_nonce ++ (r.market_seed ++ (r.creator ++ (
    le 8 r.execution_lookup_table_recent_slot)))))))))))))))))))))))))))))))))))))))))))))))))))

/-- The fields `decode` reads from `b` (matcher.rs:201-251), each at its offset. -/
def fields (b : List Nat) : Record where
  close_phase := (seg b 463 1).headD 0
  status := (seg b 9 1).headD 0
  bump := (seg b 10 1).headD 0
  template_id := leValue (seg b 16 2)
  template_version := leValue (seg b 18 2)
  market_incarnation := leValue (seg b 20 8)
  market := seg b 28 32
  runtime := seg b 60 32
  view := seg b 92 32
  collateral_descriptor := seg b 124 32
  descriptor_hash := seg b 156 32
  quote_mint := seg b 188 32
  quote_decimals := (seg b 220 1).headD 0
  collateral_factor_bps := leValue (seg b 221 2)
  conversion_mode := (seg b 223 1).headD 0
  collateral_price_config := seg b 224 32
  last_collateral_price_revision := leValue (seg b 256 8)
  forced_close_reward_revision := leValue (seg b 264 8)
  terminal_positive_quote_e6_total := leValue (seg b 272 8)
  position_obligation_count := leValue (seg b 280 4)
  capabilities := leValue (seg b 284 8)
  market_revision := leValue (seg b 292 8)
  market_oracle_policy := seg b 300 32
  market_feed_config := seg b 332 32
  market_feed_id := seg b 364 32
  market_policy_hash := seg b 396 32
  max_staleness_secs := leValue (seg b 428 8)
  price_exponent := leValue (seg b 436 4)
  max_confidence_bps := leValue (seg b 440 2)
  spread_bps := leValue (seg b 442 2)
  initial_margin_bps := leValue (seg b 444 2)
  maintenance_margin_bps := leValue (seg b 446 2)
  max_total_spread_bps := leValue (seg b 448 2)
  fast_curve_power := leValue (seg b 450 2)
  volatility_spread_multiplier_bps := leValue (seg b 452 2)
  max_trader_open_interest_bps := leValue (seg b 454 2)
  max_strategy_open_interest_bps := leValue (seg b 456 2)
  model_version := leValue (seg b 458 2)
  position_lot_decimals := (seg b 460 1).headD 0
  oracle_enabled := (seg b 461 1).headD 0
  market_class := (seg b 462 1).headD 0
  max_position_notional_quote_e6 := leValue (seg b 464 8)
  min_position_notional_quote_e6 := leValue (seg b 472 8)
  min_activation_depth_quote_e6 := leValue (seg b 480 8)
  created_slot := leValue (seg b 488 8)
  transition_nonce := leValue (seg b 496 8)
  market_seed := seg b 504 32
  creator := seg b 536 32
  execution_lookup_table_recent_slot := leValue (seg b 568 8)

/-- The checks `header` makes (matcher.rs:741): 576 bytes, the discriminator, the version 1 at
    byte 8, bytes 11..16 zero. -/
def header (b : List Nat) : Bool :=
  b.length == 576 && seg b 0 8 == DISC && seg b 8 1 == [1] && seg b 11 5 == zeros 5

/-- The checks of `decode` on the fields it read (matcher.rs:252-264): the template id `0x434d`
    (17229) and version 2, 6 quote decimals, a collateral factor of 5,000 basis points, conversion
    mode 0, the capabilities `0x7fe3f` (523839), model version 1, 6 position lot decimals, the
    oracle enabled (1) and market class 1. -/
def consts (r : Record) : Bool :=
  r.template_id == 17229 && r.template_version == 2 && r.quote_decimals == 6 &&
    r.collateral_factor_bps == 5000 && r.conversion_mode == 0 && r.capabilities == 523839 &&
    r.model_version == 1 && r.position_lot_decimals == 6 && r.oracle_enabled == 1 &&
    r.market_class == 1

/-- A record `decode` accepts: a close phase of at most 4 and the checks of `consts`. -/
def valid (r : Record) : Bool := decide (r.close_phase ≤ 4) && consts r

/-- `decode` (matcher.rs:196), in the order of its checks: the length (`VNextAccountLength`), the
    discriminator (`VNextAccountDiscriminator`), the version byte (`VNextAccountVersion`), bytes
    11..16 (`VNextAccountReserved`), a close phase above 4 (`VNextAccountReserved`), then the checks
    of `consts` (`VNextAccountVersion`); otherwise the fields read. -/
def decode (b : List Nat) : Except Nat Record :=
  if b.length ≠ 576 then .error VNEXT_ACCOUNT_LENGTH
  else if seg b 0 8 ≠ DISC then .error VNEXT_ACCOUNT_DISCRIMINATOR
  else if seg b 8 1 ≠ [1] then .error VNEXT_ACCOUNT_VERSION
  else if seg b 11 5 ≠ zeros 5 then .error VNEXT_ACCOUNT_RESERVED
  else if 4 < (fields b).close_phase then .error VNEXT_ACCOUNT_RESERVED
  else if consts (fields b) = false then .error VNEXT_ACCOUNT_VERSION
  else .ok (fields b)

end Spec.MarketCodec
