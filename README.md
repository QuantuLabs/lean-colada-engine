# lean-colada-engine

Lean 4 theorems about the Rust crate `colada-engine` (directory `programs/engine` of the Colada
program repository) at commit 8f7606dd (`8f7606dda0e255b804a37aa4ad0f7568ea43128b`). Two islands
are stated on a candidate source of the same crate, commit c28dc4d3
(`c28dc4d3f8e3b15e4e35db6fd1820a27d345cb2a`): the open cost and the pool fee charged on an Open.
Twenty-two functions are stated on the program candidate 006d4f53
(`006d4f533b453f9d9acf7658219fcfd88329e598`): `accounting::solvency::step_side`, the episode
readers `state::episode::read_u64` and `read_i64`, the four `secure` functions of the reference
step and the open breaker, ten `quote` functions and five `pnl` functions. The section "At the
program candidate 006d4f53" says which of the other theorems hold there. Two functions of `accounting::ring`, `plan_trader_ring` and
`advance_trader_ring`, are stated on the program candidate 3131d3ec
(`3131d3eccedf21fedf23729532f6ce15a8d29587`), whose engine differs from 006d4f53 in two files,
`accounting/ring.rs` and `num/u256.rs`; the section "At the program candidate 3131d3ec" says what
was checked there. The net exposure test `accounting::solvency::net_exposure_within_limit` is
stated on the program candidate 65ad1449 (`65ad1449864cc1b7dcab14495c34314134577219`), whose
engine differs from 3131d3ec in `accounting/solvency.rs`, `error.rs` and `accounting/tests.rs`;
the section "At the program candidate 65ad1449" says what was checked there.

The engine's rounding is proven, on a model extracted automatically from the Rust by an unverified
translator (Charon and Aeneas, nightly 2026-11-25). For each proven function, a theorem says that
the extracted function equals a hand-written specification for every input of a stated domain,
including when it fails and with which error. The properties are proven on the specifications and
carry over to the extracted functions through these equalities.

## Layout

| Directory | Contents |
|---|---|
| `Spec/`, `ColadaEngine/Spec/` | Hand-written specifications of the engine's functions, in plain Lean (`Nat`, `Int`, `Bool`, `Except`). |
| `Props/`, `ColadaEngine/Proofs/` | Properties proven on the specifications. |
| `Interface/` | For each island, a structure `Model` that lists the extracted functions with the signatures Aeneas gives them, and a `Prop` structure `Refines` whose fields state what each function returns. No extracted body. |
| `Headline/` | The headline theorems. Each one takes `Refines m` as a hypothesis and states a property of the functions of `m`. |
| `TRUST.md` | What the theorems rely on. |

The Lean code extracted from the Rust, and the proofs that it satisfies each `Refines` structure,
are kept outside this repository, next to the Rust source they come from. This repository builds
without them.

## Coverage at 8f7606dd

Functions are the functions and methods defined in each Rust module (a census of the crate).
"Translated": Charon and Aeneas
produce Lean for it. "Proven": a theorem says that the extracted function equals its specification
(on the extracted code, outside this repository). "Stated here": its `Refines` statement is in
`Interface/`.

| Rust module | Functions | Translated | Proven | Not yet proven | Stated here |
|---|---:|---:|---:|---:|---:|
| `quote::{spread, premium, execution}` | 24 | 24 | 24 | 0 | 0 |
| `quote::{policy, guard}` | 15 | 15 | 15 | 0 | 0 |
| `funding`, `margin`, `num::i128` | 12 | 12 | 12 | 0 | 10 |
| `pnl` | 4 | 4 | 4 | 0 | 0 |
| `oracle::route` | 20 | 19 | 18 (a) | 2 | 0 |
| `oracle::caps` | 16 | 15 | 3 | 13 | 1 |
| `oracle::admission` | 11 | 10 | 9 | 2 | 9 |
| `oracle::liveness` | 14 | 14 | 10 | 4 | 10 |
| `oracle::{stored, frontier, composite, evidence}` | 57 | 42 | 0 | 57 | 0 |
| `exposure` | 10 | 10 | 10 | 0 | 0 |
| `secure` | 6 | 6 | 4 | 2 | 0 |
| `convert` | 13 | 13 | 4 | 9 | 4 |
| `session` | 18 | 18 | 18 | 0 | 12 |
| `cross` | 8 | 8 | 8 | 0 | 5 |
| `accounting::pool` | 7 | 7 | 7 | 0 | 0 |
| `accounting::terminal` | 17 | 1 | 1 | 16 | 1 |
| `accounting::{close, liquidation, position, ring, solvency}`, `accounting` | 75 | 0 | 0 | 75 | 0 |
| `state::accounts` | 58 | 25 | 17 (b) | 41 | 6 |
| `state::orders` | 16 | 10 | 10 | 6 | 4 |
| `state::cross` | 9 | 7 | 5 | 4 | 0 |
| `state::matcher` | 25 | 18 | 18 | 7 | 12 |
| `state::feed_oi` | 3 | 3 | 2 | 1 | 0 |
| `state::{episode, reward}` | 10 | 8 | 0 | 10 | 0 |
| `num::{u256, bytes, q64}`, `error` | 20 | 19 | 12 | 8 | 12 |
| **Total** | **468** | **308** | **211** | **257** | **86** |

(a) 9 of the 18 hold whatever the two opaque functions `caps::overlap` and `caps::sampled_floor_usdc`
return. (b) 16, plus `free_user_atoms_total`, proven with `accounting::pool`.

The candidate c28dc4d3 adds 5 translated functions, of which 4 are proven (`open_cost_quote_e6`,
`candidate_open_pool_fee` and its 2 callers) and 2 are stated here (`open_cost_quote_e6`,
`candidate_open_pool_fee`).

### At the program candidate 006d4f53

Charon and Aeneas were run again at 006d4f53 with the commands used at 8f7606dd, and each new
extraction was compared with the old one after the same post-processing, source line numbers
aside.

- 21 extractions are identical, and the Charon output of `cross` is identical without source
  positions. Their 164 proven functions, and the 4 proven functions of the candidate c28dc4d3, have
  at 006d4f53 the extracted code their theorems are about.
- The 4 proven `secure` functions were proven again on their 006d4f53 extraction, against
  `Spec/SecureCandidateM.lean`: `secure_reference_step_at`, where a step whose allowed movement is
  zero keeps the reference, its slot and its unix time in every mode, `secure_reference_step`,
  which calls it, and the two open breaker functions. The four are stated here
  (`Interface/SecureStep.lean`).
- In the extractions of `quote` and `pnl`, other definitions changed. The 32 proven functions there
  whose extracted definition is identical (`quote` 28, `pnl` 4) were proven again on the 006d4f53
  extraction files, in `module` files, against the `module` specifications `Spec/FundingM`,
  `Spec/PnlCloseM`, `Spec/QuoteM`, `Spec/PolicyM`, `Spec/QuoteAdmitM`, `Spec/QuoteResizeM`,
  `Spec/QuoteCloseM` and `Spec/QuoteModesM`.
- The 7 `quote` functions whose source changed (3 in `quote::execution`, `quote::guard`, 2 in
  `quote::premium`, `quote::spread::apply_spread`) and `degraded_quote`, which calls them, are
  proven against the specifications of 006d4f53 (`Spec/QuoteM.lean`, `Spec/PolicyM.lean`), with the
  two new spread functions `inventory_widening_q32_bps` and `effective_total_spread_q32_bps`. Their
  properties are in `Props/QuotePropsM.lean`. In `Spec/PolicyM.lean`, a market status that the
  guard does not name gives the halt guard (3); at 8f7606dd it gave 1. 3 proven `quote` functions
  no longer exist (`concentration_caps_admissible`, `effective_total_spread_bps`,
  `inventory_widening_bps`). These ten functions are stated here (`Interface/Quote.lean`), with
  headline theorems (`Headline/Quote.lean`); the other 28 `quote` functions proven again at
  006d4f53 are not.
- Five functions of the `pnl` island are stated here (`Interface/Pnl.lean`):
  `num::i128::div_i128_floor`, `funding::funding_pnl_for_signed_size_values`,
  `pnl::funded_net_and_capped`, `pnl::price_pnl_for_quote_notional` and `pnl::close_owner_delta`,
  with headline theorems (`Headline/Pnl.lean`).
- 3 functions are translated at 006d4f53 and not at 8f7606dd: `accounting::solvency::step_side`
  (solvency.rs:437) and `state::episode::read_u64`, `read_i64` (episode.rs:136, 147). All three
  are proven and stated here.
- Taken whole, the modules `accounting::{solvency, position, liquidation, close, ring, terminal}`
  still give no Lean file at 006d4f53. On `solvency`, `position` and `liquidation`, Aeneas reports
  an error on `num::u256::div_rem_bounded` and passes the 2.5 GB memory cap used for this work; on
  `close`, `ring` and `terminal`, it stops on the early returns inside the loops of
  `accounting::ring`. Both pieces of source are in their 8f7606dd forms there.

### At the program candidate 3131d3ec

The engine of 3131d3ec differs from 006d4f53 in two files. In `accounting/ring.rs`, the loops of
`plan_trader_ring` and `advance_trader_ring` index the ring and leave on an overflow through a flag
and `break`, in place of `?` inside the loop. In `num/u256.rs`, `div_rem_bounded` counts its
significant bits with a `match` in place of `map_or`. Charon and Aeneas were run at 3131d3ec on
these two files.

- `accounting::ring::plan_trader_ring` (ring.rs:108) and `advance_trader_ring` (ring.rs:19) are
  translated from their own extraction, with no refused body, and both are proven for every input.
  They are stated here (`Interface/Ring.lean`), with headline theorems (`Headline/Ring.lean`).
  Neither calls `checked_bucket_claim_total` nor `num::u256`.
- The 7 proven `num::u256` functions have at 3131d3ec the extracted code their theorems are about
  (identical extraction, one source line comment aside).
- Taken whole, `num::u256` is translated at 3131d3ec, the body of `div_rem_bounded` included (at
  006d4f53 Aeneas does not translate it). The Lean of its `iter_mut().enumerate()` limb loops
  (`checked_add`, `checked_sub`, `checked_mul_u64` and the shift loop of `div_rem_bounded`) does not
  typecheck against the Aeneas library. With these loops written as index loops
  (`for index in 0..4`), the whole module typechecks, given hand models of three library functions
  (`PartialEq<Ordering>::eq` and two `rposition`). No other `num::u256` function is proven at
  3131d3ec.
- Taken whole, `accounting::ring`, `close` and `terminal` stop on the signatures of
  `Chain::try_fold` and `Iterator::try_fold`, used by `checked_bucket_claim_total` (ring.rs:4). With
  that function kept opaque, `accounting::ring` is translated, but the file is not usable as it is:
  the `FnOnce` instances of the function items `overflow_error`, `conservation_error` and
  `ledger_error`, passed to `ok_or_else`, get the same Lean name; `close` and `terminal` pass the
  2.5 GB memory cap used for this work. `accounting::{solvency, position, liquidation}` pass the
  cap.
- The other modules were not extracted again: their source at 3131d3ec is that of 006d4f53.

### At the program candidate 65ad1449

The engine of 65ad1449 differs from 3131d3ec in three files: `accounting/solvency.rs` adds
`net_exposure_within_limit` after its other functions, `error.rs` adds the variant
`ColadaError::NetExposureLimitExceeded = 131`, and `accounting/tests.rs` adds tests.

- `accounting::solvency::net_exposure_within_limit` (solvency.rs:774) is translated from its own
  extraction (`--start-from` on the function and on `ColadaError`), with no refused body and no
  hand model, and it is proven for every input against `Spec/NetM.lean`. It is stated here
  (`Interface/Net.lean`), with headline theorems (`Headline/Net.lean`). The function computes
  `lead · point · 10000` and `backing · limit · 2^64` in 64-bit limbs, from 32-bit products, and
  compares them limb by limb; the proof shows that this is the comparison of the two integers.
- The other source files are those of 3131d3ec. The 15 other extractions that carry `ColadaError`
  were not taken again at 65ad1449: their theorems are about a `ColadaError` without the variant
  131.

## Headline theorems

Each theorem below holds for every model `m` with `Refines m`, for every input of the Rust types
unless a domain is stated.

Oracle-free exit timeout (`Headline/ExitTimeout.lean`, `oracle::liveness`, `accounting::terminal`):
- `timeout_never_fails`: the exit timeout never fails or panics.
- `timeout_true`: when it answers `true`, `now_slot` is more than 3,600 slots after `slot` and past
  `valid_until`, and `now_unix` is more than 1,800 seconds after `publish_time`.
- `retained_implies_timeout`: the retained exit (3,024,000 slots, 1,209,600 seconds) implies the
  exit timeout.
- `terminal_eq_liveness`: `accounting::terminal::oracle_free_exit_timeout_reached` and
  `oracle::liveness::timeout_reached` are the same function.

FeedOI admission budget (`Headline/OracleBudget.lean`, `oracle::admission`):
- `budget_le_cap'`: an accepted budget is at most the FeedOI cap of 5 · 10^10 (quote e6).
- `budget_mono'`: more depth never gives a smaller budget, at the same multiple.
- `quality_round_trip`: a hash built by `quality_policy_hash` is recognised by `is_quality`, for every
  binding.

Open cost at c28dc4d3 (`Headline/CandOpen.lean`, `quote::execution::open_cost_quote_e6`):
- `open_cost_never_fails`: the open cost never panics or fails.
- `open_cost_rounded_against_trader`: the cost `c` charged for a size `delta` is what the price
  spread would have cost, rounded up, against the trader:
  `|delta| · adverse ≤ c · point < |delta| · adverse + point`, where `adverse` is the distance from
  the point to the execution price on the trader's adverse side; it is 0 when the execution price
  is at the point or on the trader's side of it.
- `open_cost_zero_point`: a zero point is refused with `InvalidOraclePrice`.

Pool fee at c28dc4d3 (`Headline/PoolFee.lean`, `accounting::position::candidate_open_pool_fee`):
- `pool_fee_conserves`: the trader's free atoms, the pool backing and the fee claims sum to the same
  total before and after the fee.
- `zero_rate_all_to_pool`: with a trader fee rate of 0, the charge is the pool cost, nothing goes to
  the protocol or the creator, and every debited atom goes to the pool backing.

Session checks (`Headline/Session.lean`, `session`):
- `confidence_le_10000`, `score_le_10000`: the confidence and the legitimacy score are at most
  10,000 basis points.
- `scores_zero_under_review`: under review (bit 1 of the eighth metric), both are 0.
- `long_lived_limits_exact`: `validate_long_lived_limits` never fails, and accepts exactly the limits
  of `limitsOk`; it refuses the others with `TradingSessionScopeExceeded`.
- `long_lived_accepted_bounds`: accepted limits have at most 8 open orders, a position notional of at
  most 25,000 and a cumulative notional of at most 250,000 (quote e6), a loss budget of at most
  2,500, and at most 120 actions per window of at least 100 slots.
- `add_u128_no_wrap`: `add_u128` never wraps: the 16-byte counter either holds the old value plus
  the delta, with `Ok`, or is unchanged, with `Overflow`.
- `lanes_accepted`: in an accepted lane list, the lanes below `lane_count` (at most 4) are non-zero
  and in strictly increasing byte order, so no lane appears twice, and the lanes after them are zero.
- `market_scope_accepted`: an accepted market scope has a count of 1 to 4; the markets below the
  count are non-zero and in strictly increasing (market bytes, incarnation) order, and the markets
  after them are zero with incarnation 0.

Session metrics (`Headline/SessionMetrics.lean`, `session`):
- `as_i64_exact`: `as_i64` never fails; below `2^63` it returns the same value, and from `2^63` on
  it refuses with `InvalidAccountData`.
- `metrics_of_account`: when `legit_metric_values` returns the metrics of a trader account, they are
  the account's eight fields in order (the 16-byte counters read little-endian), and every one but
  the worst return is non-negative.
- `scores_of_account`: for the metrics that `legit_metric_values` returns, `legit_confidence_bps`
  and `legit_score_bps` both return a value, never an error, and that value is the formula of the
  account's fields (0 under review).

Byte readers (`Headline/Readers.lean`, `state::accounts`, `state::episode`, `oracle::admission`,
`oracle::liveness`):
- `account_read_u64`: `read_u64` returns the little-endian value of the 8 bytes at the offset when
  they are inside the input, and `InvalidAccountData` when they are not; it never panics.
- `episode_read_u64`, `episode_read_i64`: at 006d4f53, the episode `read_u64` and `read_i64` do the
  same (`read_i64` returns the `i64` of those 64 bits) when `offset + 8` is at most `usize::MAX`.
- `ticker_kind_zero`: on an account of at least 325 bytes of kind 0, `canonical_ticker` accepts
  exactly when bytes 313..325 are zero.
- `ticker_other_kind`: on an account of at least 325 bytes of a kind other than 0 and 1,
  `canonical_ticker` refuses.
- `t1_true_stale_snapshot`: when `t1` returns `true`, the data is a 512-byte snapshot that starts
  with `MIMIRSNP`, its slot is more than 3,600 slots and its publish time more than 1,800 seconds
  before now, and its valid-until slot is before now.
- `t1_short_panics`: on data shorter than 140 bytes, `t1` panics: it reads bytes 116..140 before it
  checks the header.

State codecs (`Headline/Codec.lean`, `state::orders`):
- `frontier_decode_encode`, `position_decode_encode`: an order frontier, and a position order index,
  encoded by `encode` decode back to the same value.
- `frontier_encode_injective`, `position_encode_injective`: two values that `encode` accepts with the
  same bytes are equal.

Cross collateral moves (`Headline/Cross.lean`, `cross`):
- `fund_conserves`, `reserve_conserves`, `cancel_conserves`, `consume_conserves`: funding, reserving,
  cancelling and consuming keep the bucket's free plus deployed atoms.
- `sweep_moves`: a sweep changes nothing, or takes the allocation's funded atoms out of the deployed
  atoms and adds its returnable atoms to the free atoms.
- `moves_check_revisions`: fund, reserve, cancel and consume, called with an expected bucket or
  allocation revision that is not the stored one, return no accounts.

Error codes (`Headline/Error.lean`, `error`):
- `from_colada_code`, `from_matcher_code`: `EngineError::from` a `ColadaError` or a `MatcherError`
  never fails, and its code is the variant's number, below `2^32`.
- `from_math_codes`: over every `MathError`, `EngineError::from` reports exactly the codes 12
  (`Overflow`), 13 (`Underflow`), 22 (`InsufficientBalance`), 29 (`InvalidOraclePrice`) and 72
  (`InvalidCollateralProfile`).
- `from_math_code`: `OutOfEnvelope`, `U256Overflow`, `ZeroDenominator` and `InvalidNarrowing` report
  12; `ZeroPrice` and `InvertedPriceBounds` report 29.

16-byte values (`Headline/NumBytes.lean`, `num::bytes`):
- `read_write`: writing a `u128` with `write_u128_le` then reading the 16 bytes back with
  `read_u128_le` returns the value.
- `write_read`: reading 16 bytes then writing the value read returns the same 16 bytes.

256-bit integers (`Headline/U256.lean`, `num::u256`; a `U256` is read as the value of its four
64-bit limbs, the least significant at index 0):
- `compare_iff`: `compare a b` returns `Less`, `Equal` or `Greater` exactly when `a` is below, equal
  to or above `b`.
- `checked_shl_64_exact`: `checked_shl_64` returns the value times `2^64` exactly when the product
  is below `2^256`, and `U256Overflow` otherwise.
- `try_u64_ok_iff`: `try_u64` returns a value exactly when the `U256` is below `2^64`, and
  `try_u64_from_u64`: on `from_u64 v` it returns `v`.
- `value_lt`: every `U256` is below `2^256`.

Side aggregates at 006d4f53 (`Headline/SolvStep.lean`, `accounting::solvency::step_side`; the open
longs of a market, as pairs (base, entry price), satisfy `Bound` when the long base is the sum of
their bases, each base is at least 1, and a non-zero `long_entry_max` is at least every entry
price):
- `step_ok`: when `step_side` returns `Ok`, the new aggregates are the ones of
  `Interface.SolvStep.step`: the long base or the short entry notional moves by the position's
  amount, and `long_entry_max` becomes 0 when the long base reaches 0, and the maximum with the
  entry price when a long is added to an empty side or to a non-zero `long_entry_max`.
- `open_long_keeps_bound`: opening a long of base at least 1 keeps the bound, with the new long
  added.
- `close_long_keeps_bound`: closing one of the open longs keeps the bound for the others.
- `short_keeps_bound`: the step of a short position keeps the bound.
- `entries_below_closeout`: under the bound, a non-zero `long_entry_max` at most the closeout price
  puts the entry price of every open long at most the closeout price (the test of close.rs:168).

Secure reference at 006d4f53 (`Headline/SecureStep.lean`, `secure`; a reference is read through its
four fields `lifted`, `ref_q32`, `slot`, `unix`):
- `step_bounds`, `step_at_bounds`: from a reference whose price is at most `P_MAX_Q32`, in every
  mode and for every `u64` price and slot and `i64` unix time, `secure_reference_step` (and
  `secure_reference_step_at` at every rate below `2^55`) returns a reference whose price is within
  1 % of the old one, between the old one and the oracle price and at most `P_MAX_Q32`, whose slot
  and unix time are not below the old ones, with the same `lifted` flag.
- `step_at_frozen`: in the frozen mode, the step returns a reference with the same four fields.
- `breaker_iff`: for every reference price below `2^114`, `secure_breaker_allows_open` allows an
  open exactly when the oracle price is within 5 % of the reference.

Claim ring at 3131d3ec (`Headline/Ring.lean`, `accounting::ring`; a ring is read as the values of
its 50 cells, a plan through its seven fields, a side of an owner bucket through its cells, mature
amount, cursor and maturity slot):
- `mask`: an enabled plan clears exactly the cells that mature from the maturity slot to the issue
  slot: all 50 when they are 50 slots apart or more, and otherwise the cells `(slot + e) mod 50`
  for `e = 1, …, gap`.
- `balance`: applying an enabled plan as `apply_trader_ring_plan` (ring.rs:179) writes it adds
  exactly `atoms` to the mature amount plus the 50 cells.
- `advance_conserves`: when `advance_trader_ring` returns `Ok`, the mature amount plus the 50 cells
  of the side that its kind names are unchanged. `Interface/Ring.lean` states that the other side
  is unchanged.

Quote at 006d4f53 (`Headline/Quote.lean`, `quote::spread`, `quote::premium`; spreads in
bps · 2³²):
- `apply_spread_buyer`, `apply_spread_seller`: the price `apply_spread` gives a buyer is at least
  the price it is applied to; the price it gives a seller is at least 1 and at most that price,
  when that price is at least 1.
- `apply_spread_saturating`: in saturating mode, `apply_spread` answers on every input.
- `total_spread_bounds`: the total spread is between the base spread and the larger of the base
  and the maximum total spread.
- `widening_le_cap`: the inventory widening is at most its cap.
- `premium_buy`, `premium_sell`, `premium_range`: the premium-moved price of a buyer is at least
  the exact `price · (1 + premium / 2³²)` unless it is capped at `u64::MAX`, that of a seller is at
  most it unless it is floored at 1, and it is always at least 1.

Pnl at 006d4f53 (`Headline/Pnl.lean`, `num::i128`, `pnl`):
- `div_floor_q64`: `div_i128_floor` by `2^64` answers the floor quotient, for every `i128`
  numerator.
- `close_funded_bounds`: on the funded path, an accepted close delta never takes more than the
  position's allocated atoms and never pays more than its entry notional.
- `close_never_overflow`: `close_owner_delta` never refuses with `ArithmeticOverflow`.

Funding (`Headline/Funding.lean`, `funding`):
- `rate_props`: the funding rate is within `±RATE_CAP`, 0 inside the deadband
  (`|premium| < 2147480`), and never of the opposite sign of the premium.
- `index_step_conserves`: from a carry strictly between -9000 and 9000, a successful index step
  over `k` slots creates and loses no funding: `index · 9000 + carry` grows by exactly
  `rate · k`; the new carry stays strictly between -9000 and 9000, the rate is kept and the
  accrual slot moves by `k`.

Margin (`Headline/Margin.lean`, `margin`):
- `margin_ceiling`: a returned margin requirement `r` is the margin owed rounded up to the next
  atom: `notional · bps ≤ r · 10⁴ < notional · bps + 10⁴`.
- `validate_accepts`: a requested initial margin is accepted exactly when it is the market's, or
  at least the market's and at most 5000 bps.

Net exposure (`Headline/Net.lean`, `accounting::solvency` at 65ad1449):
- `total`: `net_exposure_within_limit` answers on every input.
- `within_iff`, `refuses_iff`: with side aggregates, a trade is within exactly when
  `lead · point · 10000 ≤ backing · limit · 2^64`, compared on integers, where `lead` is how far
  the trade's side is ahead of the other side after the trade (0 when it is not ahead).
- `within_of_no_side`, `within_of_behind`: a candidate without side aggregates, and a trade whose
  side is not ahead after it, are within, whatever the limit.
- `buy_or_sell_within`: on the same candidate, a buy and a sell are not both refused.
- `within_mono`: a larger backing and a larger limit keep a trade within.
- `net_exposure_limit_exceeded_num`: the error `NetExposureLimitExceeded` has number 131.

Convert (`Headline/Convert.lean`, `convert`):
- `collateral_scale_ok`, `collateral_scale_refuses`: `collateral_scale` accepts exactly 6 to 9
  decimals, and then answers `10^decimals`, the atoms in one whole token; on other decimals it
  answers `InvalidDecimals`.
- `checked_price_bounds_accepts`, `checked_price_bounds_ok`: `checked_price_bounds` accepts exactly
  the bands with `0 < lo ≤ hi`, and then answers the band `[lo, hi]`.
- `compose_dispersion_bounds`: a composed dispersion is at least the sum of the two dispersions and
  at most 10000 bps.
- `compose_dispersion_comm`: `compose_dispersion_bps(l, r)` and `compose_dispersion_bps(r, l)` give
  the same result.
- `compose_dispersion_zero`: composing a zero dispersion with a dispersion `r` of at most 10000 bps
  answers `r`.

## Rounding properties of the specifications

These are proven on the specifications, in `Props/`, `ColadaEngine/Proofs/` and, for the secure
step at 006d4f53, `Spec/SecureCandidateM.lean`. The equality of each of these specifications to its
extracted function is proven outside this repository; it is stated in `Interface/` for the secure
step, ten `quote` functions and five `pnl` functions at 006d4f53 (`Interface/SecureStep.lean`,
`Interface/Quote.lean`, `Interface/Pnl.lean`) and for the `funding` and `margin` functions
(`Interface/Funding.lean`, `Interface/Margin.lean`), and not yet for the others.
- `spreadAmount_exact` (`Props/QuoteProps.lean`): for a `u64` price and up to 100 %
  (`bps ≤ 10^4`), the spread amount is `⌊price · bps / 10^4⌋`.
- `quoteExecution_bounds` (`Props/QuoteExecProps.lean`): the mark is in `[1, u64::MAX]`, the total
  spread is in `[base, max(base, maxTotal)]`, a buyer's execution price is at least the mark and a
  seller's at most the mark.
- `marginRequirementCeil_ceiling` (`ColadaEngine/Proofs/Margin.lean`): a returned margin requirement
  `r` covers the margin owed, `r · 10,000 ≥ notional · rate`, and one atom less would not cover it.
- `indexStep_invariant` (`ColadaEngine/Proofs/Funding.lean`): the funding index step creates and
  loses no funding: `index · 9000 + carry` grows by exactly `rate · slots`, and the carry stays
  between -9000 and 9000.
- `indexChain_eq_single` (`ColadaEngine/Proofs/Funding.lean`): when one step over a whole period
  succeeds, any split of the period into cranks succeeds and ends on the same index, carry, rate
  and slot.
- `funded_closed`, `carry_effect` (`Props/PnlCloseProps.lean`): a funded close is the floor of the
  price move over the entry price plus the funding with the carried remainder, clamped to
  `[-allocated, entry notional]`; the remainder changes it by 0 or 1 atom.
- `candidateStepAt_props` (`Spec/SecureCandidateM.lean`): at 006d4f53, for every rate, elapsed
  time, mode and `u64` oracle price, and a reference at most `P_MAX_Q32`, one secure reference step
  moves the reference toward the oracle price, by at most 1 % of itself and never past it, keeps
  it at most `P_MAX_Q32`, and never moves its slot or unix time backwards.

## What is not covered

- The wrapper and matcher programs, account decoding by the programs, signer checks and CPI.
- The SBF compilation (rustc, LLVM) and the Solana runtime.
- The functions of the "Not yet proven" column, in particular `accounting::{close, liquidation,
  position, ring, solvency}` (not extracted at 8f7606dd; `step_side` is at 006d4f53,
  `plan_trader_ring` and `advance_trader_ring` at 3131d3ec), the
  `num::u256` division (refused by Aeneas) and the `secure` fill and nine `convert` functions that
  use it, and the oracle evidence, composite, stored and frontier paths.
- The `num::u256` addition, subtraction and multiplications (`checked_add`, `checked_sub`,
  `checked_mul_u64`, `checked_mul_u128`) and the `num::q64` products `mul_q64_floor` and
  `mul_q64_ceil`: the Lean that Aeneas generates for their `iter_mut().enumerate()` limb loops does
  not typecheck against the Aeneas library of the same release.
- Whether a specification is the right rule. The specifications were written from the Rust and its
  documentation comments; a specification that copies a mistake of the code is still proven equal
  to it.
- The plain islands (quote, policy, pnl, route, pool, exposure, secure at 8f7606dd, and part of
  `session` and `state`): their equality to the specification is
  proven outside this repository, but they have no `Interface/` statement yet. At 006d4f53, the
  28 unchanged `quote` functions proven again in `module` files have no `Interface/` statement
  either.
- The value of the `U256` atom conversions in the pool fee: they are opaque, and the statements hold
  whatever they return.
- When the cross moves and the pool fee fail, and the bytes of the accounts they return:
  `Interface/Cross.lean` and `Interface/PoolFee.lean` leave the account types abstract and describe
  a call that succeeds.
- The 11 proven functions whose source changed between 8f7606dd and c28dc4d3: their theorems are
  about 8f7606dd.
- At 3131d3ec, the functions outside `accounting/ring.rs` and `num/u256.rs`: their source is that
  of 006d4f53, and they were not extracted again.
- At 65ad1449, the extractions other than `net_exposure_within_limit`: they were not taken again,
  and those that carry `ColadaError` have it without the variant 131.
- The two limit rules of the program's wrapper around `net_exposure_within_limit`: a limit of
  10,000 bps or more skips the check, and a limit of 0 is read as 1,000 bps. They are in the
  wrapper, outside the engine.
- The bucket that `advance_trader_ring` returns with an `Err`: the Rust function has then written
  the cells and the mature amount it matured before the overflow, and `Interface/Ring.lean` says
  nothing about them.
- That no function other than `step_side` changes the side aggregates of a market, and that they
  start at zero, so that the bound of `Headline/SolvStep.lean` holds for the market's actual open
  longs.
- The episode readers for an offset within 8 of `usize::MAX`, where `offset + 8` overflows.
- That the callers of `t1` pass at least 140 bytes (`t1_short_panics` shows what happens otherwise).
- Any statement about the solvency of the whole system or about the value of funds.

## How to check

You need elan (it installs the Lean v4.36.0 of `lean-toolchain`) and the Lean backend of the Aeneas
release `nightly-2026.11.25-fb44cb4` (directory `backends/lean` of the release).

```
scripts/link-aeneas.sh <aeneas release>/backends/lean
lake exe cache get
scripts/check.sh
```

`scripts/check.sh` is the check. It builds the 103 modules of `modules.txt` one at a time. It refuses
`sorry`, an `axiom` declaration, `native_decide`, an import of the extracted code and a Lean file
missing from `modules.txt`. Then it runs `scripts/axioms.sh`, which prints the axioms of every
theorem (506) and refuses any axiom other than `propext`, `Classical.choice` and `Quot.sound`.
Measured on 2026-11-28 on a fresh clone of commit 6cfc297, with Mathlib and the Aeneas library
already built: 657 seconds in all (641 for the build, 15 for the axioms), peak resident memory
1.9 GB (1,905 MB, one Lean process at a time). The last lines read `build exit=0 forbidden=0
private_imports=0 ... missing=0` and `lean exit=0 ... nonstandard=0 errors=0`.

## Trust

1. Every theorem about the Rust is proven on a model extracted automatically from the Rust by an
   unverified translator (Charon and Aeneas, nightly builds).
2. The extracted model and the proofs of the `Refines` statements are kept outside this repository;
   here, Lean checks the statements, the specifications and the theorems derived from them.
3. Library functions without an Aeneas model, and five pieces of Rust that Aeneas does not
   translate faithfully, are modelled by hand from the Rust documentation or from the Rust body.
4. The theorems use the axioms `propext`, `Classical.choice` and `Quot.sound`, as `scripts/axioms.sh`
   checks.
5. `TRUST.md` lists each of these points and the choices made in the `Interface/` statements.

## History

The earlier content of this repository (hand models of the public `colada-engine` extract and of
Percolator, with their proofs and test harnesses) remains in the history at commit a816211, the
parent of commit 68ead99, which removed it.

## License

Apache License 2.0: see `LICENSE` and `NOTICE`.
