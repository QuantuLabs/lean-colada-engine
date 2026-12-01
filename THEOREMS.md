# Theorems

A catalogue of the headline theorems of `Headline/` and `Shared/Headline/`, one entry per theorem
or per family of theorems with one statement, grouped by subject; every file of the two
directories has a group. Lemmas used inside the proofs are not listed:
`scripts/expected/theorems.txt` lists every theorem of the repository. Each group gives the file,
the namespace (the full name of a theorem is the namespace, a dot and the name of the entry, unless
the entry gives a longer name or another file), the Rust module and the source commit the statement
was proven at.

Terms used in every group:

- A theorem about an extracted call takes the `Refines` statement of its `Interface/` file as a
  hypothesis and holds for every model `m` that satisfies it; a theorem on the specifications, or a
  witness evaluated on a concrete input, takes none. The proofs that the extracted code satisfies
  those statements are kept with the extraction, outside this repository (`TRUST.md`, section 1).
- A theorem holds for every input of the Rust types unless its group or its entry states a domain
  or a premise. A function returns a value, refuses with an error (a code in parentheses is the
  error's number), or panics; "never fails" means it returns a value or a refusal on every input.
- A callee "kept opaque" has no translated body in the extraction; a group that assumes it
  returns says so. A "hand model" is a body written by hand in place of the translated one
  (`NOTES.md`, section 4).
- "Both ways": the statement gives what the function returns and when it refuses, each refusal with
  its condition. "With no hypothesis on" a callee: the same statement with the callee's own
  statement composed in place of a premise on its answer.

## Oracle-free exit timeout
[`Headline/ExitTimeout.lean`](Headline/ExitTimeout.lean), namespace `Headline.ExitTimeout`; source
commit 8f7606dd; Rust `oracle::liveness`, `accounting::terminal`.
- `timeout_never_fails`: the exit timeout never fails or panics.
- `timeout_true`: when it answers `true`, `now_slot` is more than 3,600 slots after `slot` and past
  `valid_until`, and `now_unix` is more than 1,800 seconds after `publish_time`.
- `retained_implies_timeout`: the retained exit (3,024,000 slots, 1,209,600 seconds) implies the
  exit timeout.
- `terminal_eq_liveness`: `accounting::terminal::oracle_free_exit_timeout_reached` and
  `oracle::liveness::timeout_reached` are the same function.

## FeedOI admission budget
[`Headline/OracleBudget.lean`](Headline/OracleBudget.lean), namespace `Headline.OracleBudget`;
source commit 8f7606dd; Rust `oracle::admission`.
- `budget_le_cap'`: an accepted budget is at most the FeedOI cap of 5 · 10^10 (quote e6).
- `budget_mono'`: more depth never gives a smaller budget, at the same multiple.
- `quality_round_trip`: a hash built by `quality_policy_hash` is recognised by `is_quality`, for
  every binding.

## Open cost
[`Headline/CandOpen.lean`](Headline/CandOpen.lean), namespace `Headline.CandOpen`; source commit
c28dc4d3; Rust `quote::execution::open_cost_quote_e6`.
- `open_cost_never_fails`: the open cost never panics or fails.
- `open_cost_rounded_against_trader`: the cost `c` charged for a size `delta` is what the price
  spread would have cost, rounded up, against the trader:
  `|delta| · adverse ≤ c · point < |delta| · adverse + point`, where `adverse` is the distance from
  the point to the execution price on the trader's adverse side; it is 0 when the execution price is
  at the point or on the trader's side of it.
- `open_cost_zero_point`: a zero point is refused with `InvalidOraclePrice`.

## Pool fee
[`Headline/PoolFee.lean`](Headline/PoolFee.lean), namespace `Headline.PoolFee`; source commit
c28dc4d3; Rust `accounting::position::candidate_open_pool_fee`.
- `pool_fee_conserves`: the trader's free atoms, the pool backing and the fee claims sum to the same
  total before and after the fee.
- `zero_rate_all_to_pool`: with a trader fee rate of 0, the charge is the pool cost, nothing goes to
  the protocol or the creator, and every debited atom goes to the pool backing.

## Session checks
[`Headline/Session.lean`](Headline/Session.lean), namespace `Headline.Session`; source commit
8f7606dd; Rust `session`.
- `confidence_le_10000`, `score_le_10000`: the confidence and the legitimacy score are at most
  10,000 basis points.
- `scores_zero_under_review`: under review (bit 1 of the eighth metric), both are 0.
- `long_lived_limits_exact`: `validate_long_lived_limits` never fails, and accepts exactly the
  limits of `limitsOk`; it refuses the others with `TradingSessionScopeExceeded`.
- `long_lived_accepted_bounds`: accepted limits have at most 8 open orders, a position notional of
  at most 25,000 and a cumulative notional of at most 250,000 (quote e6), a loss budget of at most
  2,500, and at most 120 actions per window of at least 100 slots.
- `add_u128_no_wrap`: `add_u128` never wraps: the 16-byte counter either holds the old value plus
  the delta, with `Ok`, or is unchanged, with `Overflow`.
- `lanes_accepted`: in an accepted lane list, the lanes below `lane_count` (at most 4) are non-zero
  and in strictly increasing byte order, so no lane appears twice, and the lanes after them are
  zero.
- `market_scope_accepted`: an accepted market scope has a count of 1 to 4; the markets below the
  count are non-zero and in strictly increasing (market bytes, incarnation) order, and the markets
  after them are zero with incarnation 0.

## Session metrics
[`Headline/SessionMetrics.lean`](Headline/SessionMetrics.lean), namespace `Headline.SessionMetrics`;
source commit 8f7606dd; Rust `session`.
- `as_i64_exact`: `as_i64` never fails; below `2^63` it returns the same value, and from `2^63` on
  it refuses with `InvalidAccountData`.
- `metrics_of_account`: when `legit_metric_values` returns the metrics of a trader account, they are
  the account's eight fields in order (the 16-byte counters read little-endian), and every one but
  the worst return is non-negative.
- `scores_of_account`: for the metrics that `legit_metric_values` returns, `legit_confidence_bps`
  and `legit_score_bps` both return a value, never an error, and that value is the formula of the
  account's fields (0 under review).

## Byte readers
[`Headline/Readers.lean`](Headline/Readers.lean), namespace `Headline.Readers`; source commit
8f7606dd; Rust `state::accounts`, `state::episode`, `oracle::admission`, `oracle::liveness`.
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

## State codecs
[`Headline/Codec.lean`](Headline/Codec.lean), namespace `Headline.Codec`; source commit 8f7606dd;
Rust `state::orders`.
- `frontier_decode_encode`, `position_decode_encode`: an order frontier, and a position order index,
  encoded by `encode` decode back to the same value.
- `frontier_encode_injective`, `position_encode_injective`: two values that `encode` accepts with
  the same bytes are equal.

## State byte helpers
[`Headline/StateBytes.lean`](Headline/StateBytes.lean), namespace `Headline.StateBytes`; source
commit 8f7606dd; Rust `state::{orders, cross}`.
- `get64_put64`, `get32_put32`, `read_u64_write_u64`, `read_array32_write_array32`: a value written
  by `put64`, `put32`, `write_u64` or `write_array32` at an offset inside the data is read back at
  that offset by `get64`, `get32`, `read_u64` or `read_array32`.

## Sampled collateral path
[`Headline/RouteRest.lean`](Headline/RouteRest.lean), namespace `Headline.RouteRest`; source commit
8f7606dd; Rust `oracle::route`; `caps::sampled_floor_usdc` and `caps::overlap`, kept opaque, are
assumed to return.
- `clamp_never_raises`: a joint observation that `clamp_sampled_via` returns has a cap at most that
  of the observation it was given.
- `finish_route_never_raises`, `finish_sampled_never_raises`: the collateral observation that
  `finish_route_collateral` or `finish_sampled_collateral` returns, with or without a refusal, has a
  cap at most that of the observation it was given.

## The sampled collateral path with its `caps` callees
[`Headline/RouteRestCaps.lean`](Headline/RouteRestCaps.lean), namespace `Headline.RouteRestCaps`;
source commit d8a4d29f; Rust `oracle::route`; from `Interface/RouteRestCaps.lean`.
- `floor_returns`, `overlap_returns`: the two callees return on every input, their specification or
  `InvalidAccountData` where it refuses.
- `sampled_floor`, `shared_cap`: on every input, the route's sampled floor is `routeFloor` of the
  sample's floor and the converter's low price (the floor converted with 9 decimals when there is a
  converter), and the shared cap is its shared FeedOI cap; a conversion the specification refuses
  gives `InvalidAccountData`.
- `clamp_refused`, `clamp_none`, `clamp_single`, `clamp_dual_point`, `clamp_dual_refused`,
  `clamp_dual`: what `clamp_sampled_via` returns in each case, in terms of `sampledFloorUsdc`,
  `sampledCaps` and `livePointCap`.
- `finish_route_refused`, `finish_route_kept`, `finish_route_lowered`, `finish_sampled_refused`,
  `finish_sampled_binding`, `finish_sampled_kept`, `finish_sampled_lowered`: the two finishing
  steps, a common support that the specification refuses giving `InvalidAccountData`.
- `clamp_never_raises`, `finish_route_never_raises`, `finish_sampled_never_raises`: the three never
  raise a cap, now with no hypothesis on the callees.

## Cross collateral moves
[`Headline/Cross.lean`](Headline/Cross.lean), namespace `Headline.Cross`; source commit d8a4d29f;
Rust `cross`.
- `fund_conserves`, `reserve_conserves`, `cancel_conserves`, `consume_conserves`: funding,
  reserving, cancelling and consuming keep the bucket's free plus deployed atoms.
- `sweep_moves`: a sweep changes nothing, or takes the allocation's funded atoms out of the deployed
  atoms and adds its returnable atoms to the free atoms.
- `moves_check_revisions`: fund, reserve, cancel and consume, called with an expected bucket or
  allocation revision that is not the stored one, return no accounts.

## Cross collateral moves, both ways
[`Headline/CrossM.lean`](Headline/CrossM.lean), namespace `Headline.CrossM`; source commit d8a4d29f;
Rust `cross`; from `Interface/CrossM.lean` and `Props/CrossM.lean`.
- `principal_result`, `principal_deposit`, `principal_withdraw`: a principal move that returns a
  bucket had an amount other than 0 and the stored sequence and revision; a deposit adds exactly the
  amount to the free atoms, a withdrawal (of at most the free atoms) takes exactly the amount out of
  them; the deployed basis is unchanged, the sequence and the revision grow by 1, the other fields
  are kept.
- `principal_accepts`, `sweep_accepts`: under their conditions the principal move and the sweep
  return the encodings of the accounts they describe (they are not refused).
- `fund_result`, `reserve_result`, `cancel_result`, `consume_result`, `decrease_result`,
  `pendingReturn_result`, `sweep_result`: what each move that returns accounts required and wrote.
- `fund_conserves`, `reserve_conserves`, `cancel_conserves`, `consume_conserves`: free plus deployed
  atoms are kept; funding and reserving add the basis to the deployed basis, cancelling takes the
  reserved basis out of it.
- `sweep_swept`: a sweep of a `Swept` allocation returns both accounts as they are, whatever the
  expected revisions; `sweep_moves`: otherwise the bucket's collateral plus the allocation's basis
  after equals its collateral plus the returnable atoms before.
- Refusals, each with its condition (the earlier tests passing) and its code:
  `principal_refused_zero` (`InvalidInstructionData`), `principal_refused_version` (35),
  `principal_refused_balance` (22), `principal_refused_deposit_overflow` and
  `principal_refused_counter_overflow` (12); `fund_refused_version` (35), `fund_refused_shape` (76),
  `fund_refused_balance` (22), `fund_refused_overflow` (12); the same four for `reserve`;
  `cancel_refused_version` (35), `cancel_refused_status` (76), `cancel_refused_free_overflow` (12),
  `cancel_refused_conservation` (77), `cancel_refused_revision_overflow` (12);
  `consume_refused_version` (35), `consume_refused_shape` (76), `consume_refused_balance` (22);
  `decrease_refused_version` (35), `decrease_refused_shape` (76), `decrease_refused_overflow` (12);
  `pendingReturn_refused_version` (35), `pendingReturn_refused_sequence` (75),
  `pendingReturn_refused_overflow` (12); `sweep_refused_version` (35), `sweep_refused_sequence`
  (75), `sweep_refused_conservation` (77), `sweep_refused_overflow` (12). The remaining overflow
  refusals of `consume` are stated in `Spec/CrossM.lean` and carried by the equality of
  `Interface/CrossM.lean`.

## Cross collateral moves with their encoders
[`Headline/CrossMEnc.lean`](Headline/CrossMEnc.lean), namespace `Headline.CrossMEnc`; source commit
d8a4d29f; Rust `cross`; from `Interface/CrossMEnc.lean` and `Props/CrossMEnc.lean`.
- `principal_valid`, `fund_valid`, `reserve_valid`, `cancel_valid`, `sweep_valid`, `consume_valid`,
  `decrease_valid`, `pendingReturn_valid`: on accounts that pass their checks (for a consumption, a
  decrease and a pending return, an allocation that also passes the status rule), each move returns
  exactly what `Spec/CrossM.lean` says, its refusal and code or the accounts it writes; no encoder
  refuses.
- `principal_invalid`, `fund_invalid`, `reserve_invalid`, `cancel_invalid`, `consume_invalid`,
  `sweep_invalid`, `decrease_invalid`, `pendingReturn_invalid`: a move that the specification lets
  write, on a bucket that fails its check or an allocation whose keys fail theirs, is refused with
  `InvalidAccountData`.
- `encB_valid`, `encA_valid`, `encBA_valid`, `encB_invalid`, `encA_invalid`, `encBA_invalid_bucket`,
  `encBA_invalid_alloc`: the encoders on their own: accounts that pass come back as they are, an
  account that fails is refused with `InvalidAccountData`.
- `fund_status`, `reserve_status`, `cancel_status`, `sweep_status` (`Props/CrossMEnc.lean`): the
  allocation a funding, a reservation, a cancellation or a sweep writes always passes the status
  rule; `consume_status`, `decrease_status`, `pendingReturn_status`: a consumption, a decrease and a
  pending return keep it.

## Cross collateral moves with their encoders, on every input
[`Headline/CrossMWrite.lean`](Headline/CrossMWrite.lean), namespace `Headline.CrossMWrite`; source
commit 5b65de6c; Rust `cross` and `state::cross`; on any model of `Interface.CrossMEnc`, with no
premise on the inputs and no hypothesis on what an encoder returns.
- `principal_done`, `fund_done`, `reserve_done`, `cancel_done`, `consume_done`, `decrease_done`,
  `pendingReturn_done`, `sweep_done`: each of the eight moves returns exactly what
  `Spec.CrossMWrite` says: a refusal by its code, the refusals of its encoders included; a write as
  the accounts whose read fields are the written ones and whose other fields are the input's; an
  answer without a write as the input itself.
- `principal_deposit_writes`, `principal_deposit_invalid_bucket`: a deposit of 1 on an empty bucket
  that passes its check writes 1 free atom and moves the sequence and the revision to 1; on a bucket
  that fails its check it is refused with `InvalidAccountData`.
- `consume_status_refused`: a consumption that keeps the basis of a `Reserved` allocation holding
  returnable atoms writes an `Active` allocation that fails the status rule: refused with
  `InvalidAccountData`, although `Spec.CrossM.consume` writes it.

## Error codes
[`Headline/Error.lean`](Headline/Error.lean), namespace `Headline.Error`; source commit 8f7606dd;
Rust `error`.
- `from_colada_code`, `from_matcher_code`: `EngineError::from` a `ColadaError` or a `MatcherError`
  never fails, and its code is the variant's number, below `2^32`.
- `from_math_codes`: over every `MathError`, `EngineError::from` reports exactly the codes 12
  (`Overflow`), 13 (`Underflow`), 22 (`InsufficientBalance`), 29 (`InvalidOraclePrice`) and 72
  (`InvalidCollateralProfile`).
- `from_math_code`: `OutOfEnvelope`, `U256Overflow`, `ZeroDenominator` and `InvalidNarrowing` report
  12; `ZeroPrice` and `InvertedPriceBounds` report 29.

## Conversions to `ProgramError`
[`Headline/ProgramError.lean`](Headline/ProgramError.lean), namespace `Headline.ProgramError`;
source commit d8a4d29f; Rust `error`, feature `solana`.
- `never_fail`: none of the four conversions to `ProgramError` fails.
- `of_colada_custom`, `of_matcher_custom`: a `ColadaError` or a `MatcherError` becomes `Custom` of
  its variant's number, below `2^32`.
- `of_math_custom`: a `MathError` becomes `Custom` of the code 12, 13, 22, 29 or 72 that `mathCode`
  names.
- `of_engine`, `of_engine_custom_iff`: an `EngineError` keeps the name of a built-in error and the
  code of a `Custom` one; the result is `Custom c` exactly when the `EngineError` was `Custom c`.
- `of_engine_inj`: two `EngineError`s that give the same `ProgramError` are the same.
- `of_colada_via_engine`, `of_matcher_via_engine`, `of_math_via_engine`: an error converted to
  `ProgramError` directly, or first to `EngineError` and then to `ProgramError`, gives the same
  `ProgramError`.

## 16-byte values
[`Headline/NumBytes.lean`](Headline/NumBytes.lean), namespace `Headline.NumBytes`; source commit
8f7606dd; Rust `num::bytes`.
- `read_write`: writing a `u128` with `write_u128_le` then reading the 16 bytes back with
  `read_u128_le` returns the value.
- `write_read`: reading 16 bytes then writing the value read returns the same 16 bytes.

## 256-bit integers
[`Headline/U256.lean`](Headline/U256.lean), namespace `Headline.U256`; source commit 8f7606dd; Rust
`num::u256`; a `U256` is read as the value of its four 64-bit limbs, the least significant at index
0.
- `compare_iff`: `compare a b` returns `Less`, `Equal` or `Greater` exactly when `a` is below, equal
  to or above `b`.
- `checked_shl_64_exact`: `checked_shl_64` returns the value times `2^64` exactly when the product
  is below `2^256`, and `U256Overflow` otherwise.
- `try_u64_ok_iff`: `try_u64` returns a value exactly when the `U256` is below `2^64`, and
  `try_u64_from_u64`: on `from_u64 v` it returns `v`.
- `value_lt`: every `U256` is below `2^256`.

## 256-bit operations and `q64` products
[`Headline/U256Ops.lean`](Headline/U256Ops.lean), namespace `Headline.U256Ops`; source commit
d8a4d29f; Rust `num::u256` and `num::q64` at d8a4d29f, on the hand model of their limb loops,
`NOTES.md`, section 4, item 6.
- `checked_add_exact`, `checked_sub_exact`, `checked_mul_u64_exact`, `checked_mul_u128_exact`: a
  value they return is the exact sum, difference or product, and it is below `2^256` (for the
  difference, the first value is at least the second); an error they return is `U256Overflow`
  (`U256Underflow` for the difference), and the exact result is out of range.
- `div_rem_bounded_exact`: a quotient and a remainder are returned only for a nonzero denominator,
  and the value is the quotient times the denominator plus the remainder, the remainder below the
  denominator; `ZeroDenominator` is returned only for a zero denominator.
- `div_ceil_bounded_exact`: a quotient is returned only for a nonzero denominator, and its product
  with the denominator reaches the value by less than the denominator (the quotient rounded up).
- `mul_q64_floor_exact`, `mul_q64_ceil_exact`: a value they return is the product of the two factors
  divided by `2^64`, rounded down or up, and neither factor is zero; `mul_q64_floor_ceil`: when both
  return a value, the one rounded up is the one rounded down, plus one exactly when the product is
  not a multiple of `2^64`.

## Side aggregates
[`Headline/SolvStep.lean`](Headline/SolvStep.lean), namespace `Headline.SolvStep`; source commit
006d4f53; Rust `accounting::solvency::step_side`; the open longs of a market, as pairs (base, entry
price), satisfy `Bound` when the long base is the sum of their bases, each base is at least 1, and a
non-zero `long_entry_max` is at least every entry price.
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

## Secure reference
[`Headline/SecureStep.lean`](Headline/SecureStep.lean), namespace `Headline.SecureStep`; source
commit 006d4f53; Rust `secure`; a reference is read through its four fields `lifted`, `ref_q32`,
`slot`, `unix`.
- `step_bounds`, `step_at_bounds`: from a reference whose price is at most `P_MAX_Q32`, in every
  mode and for every `u64` price and slot and `i64` unix time, `secure_reference_step` (and
  `secure_reference_step_at` at every rate below `2^55`) returns a reference whose price is within 1
  % of the old one, between the old one and the oracle price and at most `P_MAX_Q32`, whose slot and
  unix time are not below the old ones, with the same `lifted` flag.
- `step_at_frozen`: in the frozen mode, the step returns a reference with the same four fields.
- `breaker_iff`: for every reference price below `2^114`, `secure_breaker_allows_open` allows an
  open exactly when the oracle price is within 5 % of the reference.
- On every input (`Interface/SecureStepTotal.lean`): the total specifications give either a value or
  the way the call stops. A frozen step keeps the reference; otherwise the step stops when
  `rate * min(du, ds)`, `ref_q32 * num` or `ref_q32 + delta` is above `u128::MAX`, or at
  `Ord::clamp` when its bounds are crossed; the breaker stops when `|pq - ref_q32| * 10_000` or
  `500 * ref_q32` is above `u128::MAX`. Inside the premises above they agree with the statements
  above. Every reference stored in a solvency account is inside the premises
  (`Interface/SecureReferenceBound.lean`).

## Claim ring
[`Headline/Ring.lean`](Headline/Ring.lean), namespace `Headline.Ring`; source commit 3131d3ec; Rust
`accounting::ring`; a ring is read as the values of its 50 cells, a plan through its seven fields, a
side of an owner bucket through its cells, mature amount, cursor and maturity slot.
- `mask`: an enabled plan clears exactly the cells that mature from the maturity slot to the issue
  slot: all 50 when they are 50 slots apart or more, and otherwise the cells `(slot + e) mod 50` for
  `e = 1, …, gap`.
- `balance`: applying an enabled plan as `apply_trader_ring_plan` (ring.rs:179) writes it adds
  exactly `atoms` to the mature amount plus the 50 cells.
- `advance_conserves`: when `advance_trader_ring` returns `Ok`, the mature amount plus the 50 cells
  of the side that its kind names are unchanged. `Interface/Ring.lean` states that the other side is
  unchanged.

## Claim ring
[`Headline/RingClaim.lean`](Headline/RingClaim.lean), namespace `Headline.RingClaim`; source commit
d8a4d29f; Rust `accounting::ring`; a side's holding is its mature amount plus its 50 cells.
- `total_eq`, `total_overflow`: the claim total is the two mature amounts plus the 100 cells of the
  bucket, and a bucket whose sum is not below `2^64` is refused with `Overflow`.
- `apply_adds`: an enabled plan that `plan_trader_ring` returns, applied by `apply_trader_ring_plan`
  to the same ring, mature amount, cursor and maturity slot, adds exactly the issued atoms to the
  mature amount plus the 50 cells.
- `pays_mature`: a claim pays exactly the mature amount of its side once advanced to the slot; the
  payout is positive and at most what the side held, the margin's payable claim atoms, its
  recognized raw atoms and the vault.
- `conserves`: mature plus the 50 cells is conserved: after a claim the side holds what it held
  minus the payout, with no mature amount left; the other side is unchanged; the side's paid nonce
  was `expected` and becomes `expected + 1`; the bucket revision grows by 1.
- `margin_pays`: the payable claim atoms, the recognized raw atoms and the vault each drop by the
  payout; the margin revision grows by 1; the vault after the payout still covers the recognized raw
  atoms; before the claim, both sides together were within the payable claim atoms.
- `no_replay`: once a claim with the paid nonce `expected` returns a candidate, the same claim on
  the candidate's bucket returns no candidate, whatever the margin, vault and slot.
- `keeps`, `refuses_profile`: no other field of the margin or the bucket is written; a margin and a
  bucket that do not name the same market, incarnation, collateral descriptor and descriptor hash
  are refused with `CollateralProfileMismatch`.

## Quote
[`Headline/Quote.lean`](Headline/Quote.lean), namespace `Headline.Quote`; source commit 006d4f53;
Rust `quote::spread`, `quote::premium`; spreads in bps · 2³².
- `apply_spread_buyer`, `apply_spread_seller`: the price `apply_spread` gives a buyer is at least
  the price it is applied to; the price it gives a seller is at least 1 and at most that price, when
  that price is at least 1.
- `apply_spread_saturating`: in saturating mode, `apply_spread` answers on every input.
- `total_spread_bounds`: the total spread is between the base spread and the larger of the base and
  the maximum total spread.
- `widening_le_cap`: the inventory widening is at most its cap.
- `premium_buy`, `premium_sell`, `premium_range`: the premium-moved price of a buyer is at least the
  exact `price · (1 + premium / 2³²)` unless it is capped at `u64::MAX`, that of a seller is at most
  it unless it is floored at 1, and it is always at least 1.

## Pnl
[`Headline/Pnl.lean`](Headline/Pnl.lean), namespace `Headline.Pnl`; source commit 006d4f53; Rust
`num::i128`, `pnl`.
- `div_floor_q64`: `div_i128_floor` by `2^64` answers the floor quotient, for every `i128`
  numerator.
- `close_funded_bounds`: on the funded path, an accepted close delta never takes more than the
  position's allocated atoms and never pays more than its entry notional.
- `close_never_overflow`: `close_owner_delta` never refuses with `ArithmeticOverflow`.

## Funding
[`Headline/Funding.lean`](Headline/Funding.lean), namespace `Headline.Funding`; source commit
8f7606dd; Rust `funding`.
- `rate_props`: the funding rate is within `±RATE_CAP`, 0 inside the deadband
  (`|premium| < 2147480`), and never of the opposite sign of the premium.
- `index_step_conserves`: from a carry strictly between -9000 and 9000, a successful index step over
  `k` slots creates and loses no funding: `index · 9000 + carry` grows by exactly `rate · k`; the
  new carry stays strictly between -9000 and 9000, the rate is kept and the accrual slot moves by
  `k`.

## Margin
[`Headline/Margin.lean`](Headline/Margin.lean), namespace `Headline.Margin`; source commit 8f7606dd;
Rust `margin`.
- `margin_ceiling`: a returned margin requirement `r` is the margin owed rounded up to the next
  atom: `notional · bps ≤ r · 10⁴ < notional · bps + 10⁴`.
- `validate_accepts`: a requested initial margin is accepted exactly when it is the market's, or at
  least the market's and at most 5000 bps.

## Net exposure
[`Headline/Net.lean`](Headline/Net.lean), namespace `Headline.Net`; source commit d8a4d29f; Rust
`accounting::solvency` at 65ad1449.
- `total`: `net_exposure_within_limit` answers on every input.
- `within_iff`, `refuses_iff`: with side aggregates, a trade is within exactly when
  `lead · point · 10000 ≤ backing · limit · 2^64`, compared on integers, where `lead` is how far the
  trade's side is ahead of the other side after the trade (0 when it is not ahead).
- `within_of_no_side`, `within_of_behind`: a candidate without side aggregates, and a trade whose
  side is not ahead after it, are within, whatever the limit.
- `buy_or_sell_within`: on the same candidate, a buy and a sell are not both refused.
- `within_mono`: a larger backing and a larger limit keep a trade within.
- `net_exposure_limit_exceeded_num`: the error `NetExposureLimitExceeded` has number 131.

## The product in two limbs
[`Headline/NetWide.lean`](Headline/NetWide.lean), namespace `Headline.NetWide`; source commit
d8a4d29f; Rust `accounting::solvency`, `wide`. The function is test code or no longer in the program
at 5b65de6c: these theorems hold for the engine of d8a4d29f, not for the program at 5b65de6c.
- `total`: `wide` answers on every input.
- `product`, `limbs`: the high limb times `2^64` plus the low limb is the product; the high limb is
  the product divided by `2^64`, the low limb the product modulo `2^64`.
- `high_zero_iff`, `high_le`: the high limb is 0 exactly when the product fits 64 bits, and is at
  most `2^64 - 2`.
- `comm`, `by_zero`, `by_one`: the order of the arguments does not matter; a product by 0 is
  `(0, 0)`, by 1 is `(0, a)`.
- `lex_le_iff`, `lex_lt_iff`: comparing two results limb by limb, high limbs first, compares the two
  products.

## Net exposure above the floor
[`Headline/NetFloor.lean`](Headline/NetFloor.lean), namespace `Headline.NetFloor`; source commit
d8a4d29f; Rust `accounting::solvency`. The function is test code or no longer in the program at
5b65de6c: these theorems hold for the engine of d8a4d29f, not for the program at 5b65de6c.
- `total`: `net_exposure_above_floor_allowed` answers on every input.
- `eq_within_not_held`, `allowed_iff`: it answers true exactly when the trade is within 3,000 bps
  (`NET_CAP_BPS`) after the trade, `lead · point · 10000 ≤ backing · 3000 · 2^64`, and the trade's
  own side before the trade is not held: a buy when the longs' entry notional `e` is not 0 and
  `e · 10300 · 2^64 < long base · point · 10000`, a sell when the shorts' entry notional `e` is not
  0 and `short base · point · 10000 < e · 9700 · 2^64` (at equality it is not held,
  `RealSpec.NetFloorM.not_held_at_equality`).
- `lead_le_cap`: an accepted trade with side aggregates has
  `lead · point · 10000 ≤ backing · 3000 · 2^64`.
- `none_before`, `no_entry`: without side aggregates before the trade, or when the trade's own side
  has no entry notional, the function answers as `net_exposure_within_limit` at 3,000 bps.
- `point_value_cmp_exact`: `point_value_cmp` returns the exact comparison of `base · point · 10000`
  and `quote · bps · 2^64` for every 128-bit base and 64-bit point, quote and bps, on the model of
  `Interface.NetFloor` (commit d8a4d29f). For the release tree 5b65de6c the same comparison is
  `Headline.PointValueCmp.exact` (section "Comparison in limbs").
- `constants`: `NET_FLOOR_DEFAULT_BPS` is 500, `NET_CAP_BPS` 3,000 and `NET_SIDE_GAIN_BPS` 300.

## Convert
[`Headline/Convert.lean`](Headline/Convert.lean), namespace `Headline.Convert`; source commit
8f7606dd; Rust `convert`.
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

## Wrapper net test
[`Headline/WrapperNetGate.lean`](Headline/WrapperNetGate.lean), namespace `Headline.WrapperNetGate`;
source commit d8a4d29f; a hand specification of wrapper code that is not extracted, composed with
the two extracted net functions.
- `skip`: a stored floor of 10,000 bps or more turns the test off.
- `zero_is_default`: a stored floor of 0 gives the same answers as `NET_FLOOR_DEFAULT_BPS` (500
  bps).
- `refused_iff`: without a secure step and below 10,000 bps, an open with side aggregates is refused
  with `NetExposureLimitExceeded` exactly when `backing · floor · 2^64 < lead · point · 10000` and,
  either `backing · 3000 · 2^64 < lead · point · 10000`, or the trade's own side before the trade is
  held, with the floor read as above.
- `accepted_lead_le_max`: an open that the test lets go on, with a stored floor below 10,000 bps,
  has `lead · point · 10000 ≤ backing · max(floor, 3000) · 2^64`.
- `accepts_of_within`: an open that `net_exposure_within_limit` accepts at the floor goes on.
- `eq_old_of_cap_le`: at a floor of 3,000 bps or more, the test answers as the test of 65ad1449
  (`gateX65`: 0 read as 1,000 bps, one call) on every input.
- `behind`, `buy_or_sell`: an open whose side is not ahead after it goes on, and on the same
  candidate a buy or a sell goes on, whatever the stored floor.

## LP pool
[`Headline/Pool.lean`](Headline/Pool.lean), namespace `Headline.Pool`; source commit d8a4d29f; Rust
`accounting::pool`.
- `pool_add_shares`: a successful deposit of `c` atoms into a pool of `s` shares and `d` recognized
  atoms mints `n` shares, the exact proportion rounded down: `n · d ≤ c · s < (n + 1) · d`, at least
  1 and at least the minimum asked; the backing and the recognized atoms rise by exactly `c`, and
  the free user atoms of the account are unchanged.
- `pool_close_ok`: a successful close was on an active or settled account whose recognized atoms
  were its backing plus the pending fees; it returns zero backing, claims and recognized atoms, and
  a revision one higher.
- `fee_claim_floor`: the LP fee claim of `sh` shares for an accumulator growth `d` (Q64) is
  `sh · d / 2^64` rounded down: never more than the exact share, and less than one atom below it.
- `checkpoint_then_pending`: after a checkpoint at an accumulator, the pending claim of the written
  position at the same accumulator is the amount the checkpoint answered: a second checkpoint
  credits nothing.
- `decode_encode`: every count up to `2^48 − 1` is encoded in six bytes and decoded back.
- `checkpoint_path_vs_one` (from `checkpointFees_advance`, `checkpointPath_eq`,
  `credit_sum_add_dust`, `dust_le_length_sub_one`): on the specification `checkpointFees`, the same
  at 5b65de6c, for shares `s` held fixed over `k ≥ 1` successive checkpoints with accumulator
  advances `d₁ … d_k` (`checkpointPath`) from a pending claim below `2^64`: one checkpoint over the
  whole advance credits the sum of the successive credits `⌊s · dᵢ / 2^64⌋` plus
  `⌊Σ ((s · dᵢ) mod 2^64) / 2^64⌋`, between 0 and `k − 1` atoms; the successive checkpoints succeed
  exactly when every `s · dᵢ < 2^128` and the pending claim stays below `2^64`, the one checkpoint
  exactly when `s · Σ dᵢ < 2^128` and its pending claim stays below `2^64`, and each refusal is
  `Overflow`. The position does not store the fractional part of a credit; where the atoms of the
  difference stay is not stated by the engine.
- `path_ok_of_one_ok`: when the one checkpoint succeeds, the successive checkpoints succeed and its
  claim is theirs plus the difference; `one_refuses_where_path_accepts`: the converse fails, by
  evaluation (the sum leaves `u64`, or the product reaches `2^128`, in the one checkpoint only).
- `checkpoint_two_halves`, `checkpoint_five_halves`: by evaluation, one share: checkpoints at
  `2^63` then `2^64` credit 0 and 0 where one checkpoint at `2^64` credits 1; five half-unit
  checkpoints credit 0 where one checkpoint over the five credits 2.

## Open interest
[`Headline/Exposure.lean`](Headline/Exposure.lean), namespace `Headline.Exposure`; source commit
d8a4d29f; Rust `exposure`, `state::feed_oi`.
- `cap_accepted`: an accepted post-trade notional is at most `2^44`, the policy cap, `κ` of the free
  equity and the open-interest share of the free equity (both rounded down).
- `touch_accepted`, `increment_accepted`: a successful touch or fill increment writes the total open
  interest as reserved plus filled, within the budget, and changes no field but the open-interest
  fields, the count, the revision and the last mutation; the increment adds exactly its amount to
  the filled open interest.
- `risk_unfunded_sum`, `risk_funded`: the unfunded risk total plus the funded filled notional is the
  total open interest; the funded risk total is the funded filled notional.
- `adjust_cases`: the funded adjustment either writes the new funded notional and changes no byte of
  the account outside its 24 funded bytes, or refuses with `Overflow` (an increase) or `Underflow`
  (a decrease) and returns the account unchanged.
- `beta_limit_off`: a beta limit whose effective raw value is 16,777,215 is off.

## Exit incentives
[`Headline/Incentive.lean`](Headline/Incentive.lean), namespace `Headline.Incentive`; source commit
d8a4d29f; Rust `accounting::liquidation`, `accounting::terminal`; a plan is read through the fields
the functions read or write.
- `liquidation_conserves`, `terminal_liquidation_conserves`: a successful liquidation moves the
  reward, 5 % of the released atoms rounded down and at most the cap, from the bucket's free atoms
  to the margin's payable claims: their sum is unchanged, and no other field of the plan changes.
- `liquidation_cases`: the liquidation incentive answers exactly when the free atoms cover the
  reward and the claims plus the reward fit in 64 bits; otherwise `Underflow` when the free atoms
  are short, else `Overflow`.
- `protective_takes`, `terminal_settlement_takes`: a successful protective or terminal settlement
  takes the same reward, 10 % of the fee claim rounded down, from the fee claim and from the fee
  ring's next issued cell.
- `surplus_conserves`, `surplus_refused`: a successful surplus route keeps the plan's backing plus
  payable claims, and when no terminal total is left no backing is left; a refused one answers
  `Overflow`, and then the claims plus the backing pass `2^64 − 1`.

## Partial and degraded close
[`Headline/CloseExit.lean`](Headline/CloseExit.lean), namespace `Headline.CloseExit`; source commit
d8a4d29f; Rust `accounting::close`.
- `decrease_keeps_ceil`: after a partial close by `r` of a position of absolute size `s`, the
  allocation kept is `allocated · (s − r) / s` rounded up, at most the allocation: the released
  slice is rounded down.
- `decrease_refused_iff`: a partial close by zero, or by at least the absolute size, is refused with
  `InvalidArgument`; any other one answers.
- `degraded_no_reference_facts`, `degraded_fill_facts`: a degraded close price is not 0; a buy
  executes at no less than the quote (with a reference, the secure fill, whose answer is a
  hypothesis) and than the carried upper bound times the ceiling multiplier rounded up, unless that
  passes `2^64 − 1`, and at most the limit; a sell at no more than the quote (or the fill) and than
  the carried lower bound times the floor multiplier rounded down, when that is at least 1, and at
  least the limit.
- `degraded_fill_refused`: when the secure fill refuses, the degraded close is refused with
  `Overflow`.

## Close rewards
[`Headline/CloseReward.lean`](Headline/CloseReward.lean), namespace `Headline.CloseReward`; source
commit d8a4d29f; Rust `accounting::liquidation`; a reward and a market margin account are read
through the fields the three functions read or write, and through the rest of their fields.
- `claim_pays_within`: a successful claim was made on the margin's market, incarnation, collateral
  descriptor and descriptor hash, with the reward's revision and paid nonce; it pays the liquidation
  atoms plus the settlement atoms of the margin's epoch, at most the payable claims and at most the
  recognized raw atoms, which are at most the vault; the payable claims, the recognized raw atoms
  and the vault each lose exactly the payout, the pending settler reward atoms exactly the
  settlement atoms paid; the reward owes nothing after it; every other field of the reward and of
  the margin is the input's.
- `claim_refused`: a claim or a forfeit on another market, incarnation, collateral descriptor or
  descriptor hash, or with another revision or paid nonce than the reward's, is refused with
  `StateVersionMismatch` (35).
- `forfeit_keeps_backing`: a successful forfeit leaves the payable claims and the recognized raw
  atoms as they were, takes exactly the settlement atoms paid from the pending settler reward atoms,
  leaves the reward owing nothing, and writes no other field.
- `accrue_adds`: a successful accrual adds exactly the atoms to the liquidation atoms, or to the
  settlement atoms of the given epoch (from 0 in a new epoch), grows the revision by one and writes
  no other field; `accrue_refused`: an accrual with another revision than the reward's is refused
  with `StateVersionMismatch` (35).

## Solvency at the close
[`Headline/SolvencyClose.lean`](Headline/SolvencyClose.lean), namespace `Headline.SolvencyClose`;
source commit d8a4d29f; Rust `accounting::solvency`; a funded loss is read through its remaining
allowance and spent total, a solvency account through the fields the two functions write and through
the rest of its fields.
- `spend_without_funded`: on a market without a funded loss, `spend_funded_loss` returns none.
- `spend_refused_iff`: on a market with a funded loss, the call is refused with
  `ExecutionBoundsExceeded` (36) exactly when the loss is above the position's allocated atoms, the
  gross credit above its entry notional or above the remaining allowance, or the spent total plus
  the gross credit passes `2^128 − 1`.
- `spend_accepted`: an accepted call took a gross credit of at most the remaining allowance and the
  entry notional, and a loss of at most the allocated atoms; the remaining allowance after it is the
  allowance before minus the gross credit plus the loss, capped at `2^64 − 1`, and the spent total
  grows by exactly the gross credit.
- `apply_close_writes`: `apply_live_close_full_solvency_plan` never fails; the account it returns
  holds the given observation, the funding candidate's four fields, the plan's live liability, next
  revision and next funded loss, and every other field of the input.

## Settler rewards at the end of a market
[`Headline/SettlerExpiry.lean`](Headline/SettlerExpiry.lean), namespace `Headline.SettlerExpiry`;
source commit d8a4d29f; Rust `accounting::liquidation`; a margin is read through its pending settler
reward atoms, settlement reward epoch and revision, and through the rest of its fields; the margin
encoder, kept opaque, is assumed to return.
- `reclassify_hands_pending`: a successful `candidate_reclassify_frozen_settler_rewards` was made on
  the margin's own market, once the market was settled and its terminal claims ready, with some
  settler reward atoms pending; the creator surplus is exactly those atoms; the margin after it has
  none pending, the next epoch and the next revision, and every other field of the margin.
- `reclassify_refused`: a reclassification between a margin and a solvency account of another
  market, incarnation, collateral descriptor or descriptor hash is refused with
  `CollateralProfileMismatch` (73); on the same market, one with no settler reward atoms pending is
  refused with `OperationSequenceMismatch` (75).

## Cross principal, decrease and pending return
[`Headline/CrossCalls.lean`](Headline/CrossCalls.lean), namespace `Headline.CrossCalls`; source
commit d8a4d29f; Rust `cross`; a bucket and an allocation are read through the fields each call
writes and through the rest of their fields.
- `withdraw_within_free`: a successful withdrawal from a cross bucket (`candidate_cross_principal`
  with `withdraw`) never takes more than its free atoms, and leaves the free atoms minus the amount.
- `deposit_adds`: a successful deposit adds exactly the amount to the free atoms and changes no
  other field than the sequence and the revision.
- `decrease_never_raises`: a successful `candidate_cross_decrease` never raises the required margin
  of an allocation and never sets it to zero.
- `pending_return_changes_active_only`: `candidate_cross_pending_return` changes only an `Active`
  allocation; any other allocation it accepts is returned as it was.

## Open fee callers
[`Headline/PoolFeeCallers.lean`](Headline/PoolFeeCallers.lean), namespace `Headline.PoolFeeCallers`;
source commit c28dc4d3; Rust `accounting::position` at c28dc4d3.
- `open_with_fee_conserves`: a successful `candidate_open_allocation_with_pool_fee` neither creates
  nor loses an atom against the allocation candidate `candidate_open_allocation` returned: the free
  atoms, the pool backing and the fee claims after it add up to those of that candidate.
- `increase_with_fee_conserves`: the same for `candidate_increase_allocation_with_pool_fee`, whose
  charge is the trader fee plus the pool cost.

## Open fee and its two callers, both ways
[`Headline/OpenFee.lean`](Headline/OpenFee.lean), namespace `Headline.OpenFee`; source commit
d8a4d29f; Rust `accounting::position` at d8a4d29f; from `Interface/OpenFee.lean`; a value is in
quote units × `10^dec · 2^64`, a price × `10^6`.
- `pool_fee_charge`: a candidate is returned only when `0 < p_lo ≤ p_hi`, the creator share is at
  most 2,500 bps and the decimals are 6 to 9. The charge in quote units is the trader fee
  `⌊notional · rate / 10^6⌋` plus the pool cost. The debit is
  `⌈charge · 10^dec · 2^64 / (p_lo · 10^6)⌉`. The protocol atoms are
  `⌊⌊trader fee · protocol share / 10^4⌋ · 10^dec · 2^64 / (p_hi · 10^6)⌋`; the creator atoms are
  the same with the creator share.
- `pool_fee_rounding`: the debit is the least number of atoms whose value at `p_lo` covers the
  charge. The protocol's and the creator's atoms are the largest numbers of atoms whose value at
  `p_hi` does not exceed their share of the trader fee.
- `pool_fee_moves`: the debit, at most the trader's free atoms, leaves them. The protocol and
  creator atoms, together at most the debit, go to the payable claims, and the rest of the debit
  goes to the backing. The free atoms, the backing and the payable claims sum to the same total
  before and after. The other fields read are kept.
- `pool_fee_zero_rate`: with a trader fee rate of 0, the charge is the pool cost, nothing goes to
  the protocol or the creator, and every debited atom goes to the backing.
- `pool_fee_zero_charge`: a zero charge leaves the margin and the bucket as they are and charges
  nothing.
- `pool_fee_price_refused` (29), `pool_fee_share_refused` (104), `pool_fee_charge_refused` (12),
  `pool_fee_decimals_refused` (72), `pool_fee_balance_refused` (22): the refusals of the fee in the
  order of the Rust. Each comes with its condition, the earlier tests passing.
- `open_with_fee_allocation_refused`, `open_with_fee_is_fee`: the Open with fee first refuses as the
  Open allocation does, with its code. After a successful allocation, its answer is the fee's on the
  allocated margin and bucket, refusals included.
- `open_with_fee_moves`: in a successful Open with fee, the bucket had no allocated atoms. The
  amount moves from its free atoms to its allocated atoms, and the debit leaves its free atoms. The
  market's allocated user atoms grow by the amount. The two shares go to the payable claims and the
  rest of the debit to the backing. The bucket's free and allocated atoms, the backing and the
  payable claims sum to the same total before and after.
- `increase_profile_refused` (73), `increase_shape_refused`, `increase_ledger_refused`,
  `increase_allocation_refused` (76), `increase_bad_debt_refused` (118): the refusals of the
  Increase before the fee, in the order of the Rust, each with its condition.
- `increase_with_fee_moves`: the same for a successful Increase with fee, whose bucket's allocated
  atoms were the position's.
- `pool_fee_no_underflow`, `open_with_fee_no_underflow`, `increase_with_fee_no_underflow`: with a
  protocol share and a creator share of at most 10,000 bps together, none of the three refuses with
  `Underflow` (13). The two shares converted at `p_hi` and rounded down are then together at most
  the debit (`shares_le_debit`).

## Liquidation reward cap and closeout capacity
[`Headline/CloseoutCap.lean`](Headline/CloseoutCap.lean), namespace `Headline.CloseoutCap`; source
commit d8a4d29f; Rust `accounting::liquidation`; the wide conversion each one calls, kept opaque, is
assumed to return, and its answer is read as a `U256` value or the code of a `MathError`.
- `reward_cap_value`: when the conversion of 50,000,000 quote units at the collateral's upper price
  returns the value `w`, `liquidation_reward_cap_atoms` returns the smaller of `w` and `2^64 − 1`.
- `reward_cap_error`: when that conversion refuses, the reward cap refuses with the code its error
  becomes.
- `sufficient_true`: `closeout_capacity_sufficient_vnext` answers that the capacity covers the
  required quote only with a certificate in the solvency account that is ready, accepted at the
  margin's revision and at the solvency revision just before the present one, with a live valuation,
  whose maximum covers the quote, and when the converted backing less the bad debt covers it too.
- `sufficient_refused`: its only refusal is `CloseoutCapacityUnavailable` (117), and only when the
  solvency account holds no usable certificate.

## Non-oracle incident
[`Headline/Incident.lean`](Headline/Incident.lean), namespace `Headline.Incident`; source commit
d8a4d29f; Rust `accounting::liquidation`; the margin encoder, kept opaque, is assumed to return.
- `enter_protective`: after a successful call, the market is `CloseOnly` or `SafetyOnly` with its
  incident active, its revision is the same or one more, and no field of the margin but its
  lifecycle, incident flag, incident stamps and revision changes.
- `enter_new_requires`: a new incident is entered only on a market that was `Active` with no
  incident entered before, at the expected revision, with a slot and a positive unix time, and
  eligible (the solvency account's closeout capacity certificate, not ready, taken at the margin's
  revision, at the solvency revision just before the present one and on its last joint observation,
  for a market with bad debt); the margin is then `SafetyOnly`, stamped with that slot and time,
  with its revision plus one.
- `enter_stale_refused`: a call at a revision other than the margin's is refused with
  `StateVersionMismatch` (35).

## Reclassification and non-oracle incident with the margin encoder
[`Headline/MarginEncoder.lean`](Headline/MarginEncoder.lean), namespace `Headline.MarginEncoder`;
source commit d8a4d29f; on `SettlerRefines` and `IncidentRefines` of
`Interface/MarginEncoder.lean`, with no hypothesis on the encoder. `reclassify_answer`,
`reclassify_hands_pending`, `reclassify_refused`, `enter_answer`, `enter_protective`,
`enter_new_requires` and `enter_stale_refused` state the reclassification of
[`Headline/SettlerExpiry.lean`](Headline/SettlerExpiry.lean) and the entry of
[`Headline/Incident.lean`](Headline/Incident.lean) (theorems of the same names there assume that
the encoder returns).
## Solvency checks of a full close
[`Headline/SolvencyCheck.lean`](Headline/SolvencyCheck.lean), namespace `Headline.SolvencyCheck`;
source commit d8a4d29f; Rust `accounting::solvency`.
- `identity_iff`: an observation passes `observation_is_identity_shape` exactly when it has the
  identity shape (no collateral input, observation or materialization slot, a zero ordered input
  hash, the collateral revision and valid-until slot those of the ordinary snapshot, a collateral
  price that is one point, not 0); otherwise it is refused with `InvalidAccountData`.
- `liability_ok`: a live liability candidate passes its check only with an entry notional of at most
  `2^44`, an obligation count that is 0 exactly when the notional is and at most the notional, a
  floor base of at most the notional times `2^64`, a funding product of 0 or below the notional
  times `2^127`, and an open positive liability upper bound that is 0 exactly when the count is.
- `aggregate_ok`: the first four of these bounds for `validate_aggregate_shape` on its own.
- `lt_order`: `u192_lt` is the order of the two 192-bit numbers.
- `close_ok`: a full close passes `validate_live_close_full_solvency_plan` only on a `Live` solvency
  account in the `Inactive` terminal phase, with no terminal funding freeze and its market,
  collateral descriptor, descriptor hash and market margin set; with its last joint observation and
  the given observation of the identity shape; with the plan's live liability passing its check;
  with the funding candidate at the account's funding revision (plus one when it changed), accrued
  at the observation's acceptance slot and not before the account's, unchanged in index, slot and
  remainder when it did not change and at a new slot when it did, with a remainder within ±8999 and
  represented by the observation; and with the plan's next solvency revision the account's plus one.
- `close_revision_refused`: a plan whose next solvency revision is not the account's plus one is
  refused by the live check.
- `close_not_live_refused`: a solvency account that is not `Live` is refused by the live check with
  `InvalidAccountData`.
- `degraded_disagree_refused`: the degraded check refuses with `StateVersionMismatch` an observation
  that is not equal to the account's last joint observation on every field but the joint observation
  hash, the represented funding revision and the accepted feed OI revision.
- `degraded_ok`: a full close passes the degraded check only with such an observation, and with
  every test of the live check passing at the issue slot in place of the acceptance slot.

## Position shape, the 192-bit product, sum and difference, and the contribution of a position
[`Headline/PositionShape.lean`](Headline/PositionShape.lean), namespace `Headline.PositionShape`;
source commit d8a4d29f; Rust `accounting::solvency`.
- `shape_iff`: a position passes `validate_position_shape` exactly when it is `Open`, with a size
  that is neither 0 nor `i64::MIN`, an entry price, an entry notional equal to the absolute value of
  the size, no pnl remainder, a funding checkpoint other than `i128::MIN`, a funding remainder at
  least 0 and below the absolute value of the size, no terminal gross credit and a locked fee rate
  from 100 to 5,000 bps.
- `refused_code`: every refusal of the check is `InvalidAccountData`.
- `returns`: the check accepts or refuses every position.
- `mul_exact`: `u192_mul_u64_u128` returns the 192-bit number `lhs · rhs` on every input.
- `add_exact`: `u192_checked_add` returns the sum of two 192-bit numbers when it is below `2^192`.
- `add_overflow`: `u192_checked_add` refuses with `Overflow` a sum that reaches `2^192`.
- `sub_exact`: `u192_checked_sub` returns the difference of two 192-bit numbers when the first is at
  least the second.
- `sub_underflow`: `u192_checked_sub` refuses with `Underflow` when the second number is above the
  first.
- `contribution_values`: on a position the check accepts, `position_contribution` returns the floor
  base `⌊|size| · 2^64 / entry price⌋`, the notional `|size|` and the funding product
  `|size| · |funding checkpoint| + funding remainder`: it never overflows.
- `contribution_refused`: a position the check refuses is refused by `position_contribution` with
  `InvalidAccountData`.

## Live liability
[`Headline/LiveLiability.lean`](Headline/LiveLiability.lean), namespace `Headline.LiveLiability`;
source commit d8a4d29f; Rust `accounting::solvency`; the numerator of the live liability of
aggregates on a price base `pb` and a price notional `pn` is
`(pb + count) · price + pn · 2^64 + |funding index| · entry notional + funding product`.
- `live_upper_bound`: a value `live_upper` returns is at most `u64::MAX`, and its product with
  `2^64` is at least the numerator, unless it saturates at `u64::MAX`.
- `observe_upper`: on an account without a funded loss allowance, the observed candidate has the
  account's aggregates, and its upper bound is at most `u64::MAX` and, times `2^64`, at least the
  numerator of the account's live liability, unless it is `u64::MAX`.
- `open_upper`: on an account without a funded loss allowance, an opened candidate has an upper
  bound at most the parent cap and, times `2^64`, at least the numerator of its own live liability.
- `remove_never_raises`: when the account is observed and a position removed from it at the same
  price and funding index, the removal's floor base, entry notional, funding product, obligation
  count and upper bound are at most the observed ones.

## Open allocation
[`Headline/OpenAllocation.lean`](Headline/OpenAllocation.lean), namespace `Headline.OpenAllocation`;
source commit d8a4d29f; Rust `accounting::position`; the market's free atoms at a vault balance are
the recognized raw atoms minus the seed, allocated user, backing and payable claim atoms,
`validate_vault_ledger`.
- `allocation_within_free`: when `candidate_open_allocation` returns a candidate, the margin and the
  bucket name the same market, which is `Active` without bad debt, the bucket had no allocated atoms
  and no open unsettled position, and the atoms allocated are the ones asked, at least 1, at most
  the bucket's free atoms and at most the market's free atoms.
- `allocation_moves_atoms`: the bucket then has that many fewer free atoms, that many allocated
  atoms (the two still sum to its free atoms before), one open unsettled position and the next
  revision; the margin has that many more allocated user atoms and the next revision; every other
  field of the margin and of the bucket is kept.
- `market_free_after`: the market's free atoms at the same vault balance are then its free atoms
  before, minus the atoms allocated.

## Settler reward expiry
[`Headline/ExpireRewards.lean`](Headline/ExpireRewards.lean), namespace `Headline.ExpireRewards`;
source commit d8a4d29f; Rust `accounting::liquidation`; each statement assumes that the margin
encoder, kept opaque, returns on every margin, and that the wide conversion `atoms_debit_ceil_wide`,
kept opaque, returns on the terminal positive quote.
- `expiry_within_pending`: when `candidate_expire_settler_rewards` returns a candidate, the margin
  and the solvency account name the same market, which is settled, with the solvency account
  terminal, collecting and its funding not frozen; the creator surplus is at most the pending
  settler reward atoms; the rest of them moves from the payable claim atoms to the backing atoms; no
  settler reward atoms stay pending; the market's free atoms do not change; and every other field of
  the margin is kept.
- `expiry_without_pending`: without pending settler reward atoms, the margin is unchanged and the
  creator surplus is 0.

## Settler reward expiry with its conversion and the margin encoder
[`Headline/ExpireExact.lean`](Headline/ExpireExact.lean), namespace `Headline.ExpireExact`; source
commit d8a4d29f; `sc` is the scale of the collateral decimals, `pLo` the low price.
- `debit_value`, `debit_invalid_decimals`, `debit_zero_price`: the debit's value is
  `⌈quote · sc · 2^64 / (price · 10^6)⌉`; decimals outside 6..9 are refused with 72, a zero price
  with 29.
- `answer`: on every input, the expiry answers as its specification of the fields read, of the
  debit's answer and of the encoder's answers.
- `expiry_within_pending`, `expiry_without_pending`: the theorems of `Headline/ExpireRewards.lean`
  with no hypothesis.
- `expiry_closed`: with a closed pool and pending rewards, the backing delta is
  `min(pending, min(⌈quote · sc · 2^64 / (pLo · 10^6)⌉, u64::MAX))`.
- `expiry_open`: with an open pool and pending rewards, no creator surplus: all the pending rewards
  move from the payable claim atoms to the backing atoms.
- `expiry_invalid_decimals`, `expiry_zero_price`: with a closed pool and pending rewards, once the
  other checks pass, bad decimals are refused with 72 and a zero low price with 29.

## Solvency encoding check
[`Headline/SolvencyEncodes.lean`](Headline/SolvencyEncodes.lean), namespace
`Headline.SolvencyEncodes`; source commit d8a4d29f; Rust `accounting::solvency`; the solvency
encoder, kept opaque, is assumed to return on the account.
- `encodes_to_eq`, `encodes_to_true`: when the encoder writes bytes on the account,
  `solvency_encodes_to` answers whether they are the bytes given, so `true` exactly when they are.
- `encodes_to_refused`: when the encoder refuses the account, the function refuses it with an error
  of the same code.

## Live solvency check
[`Headline/ValidateLive.lean`](Headline/ValidateLive.lean), namespace `Headline.ValidateLive`;
source commit d8a4d29f; Rust `accounting::solvency`; the solvency encoder, kept opaque, is assumed
to return on the account.
- `validated_is_live`: an account that `validate_live_inactive_unlatched_solvency` accepts is
  `Live`, in the `Inactive` terminal phase, with its terminal funding not frozen, none of its
  market, collateral descriptor, descriptor hash and market margin keys is 32 zero bytes, its last
  joint observation has the identity shape, and the bytes returned are those the encoder writes.

## Terminal finalize of a position
[`Headline/TerminalFinalize.lean`](Headline/TerminalFinalize.lean), namespace
`Headline.TerminalFinalize`; source commit d8a4d29f; Rust `accounting::terminal`; each statement but
the last assumes that the position encoder, kept opaque, accepts the position.
- `ok_notional_zero`: a position that the terminal finalize returns is the position given, or that
  position with its entry notional set to 0; either way it reads as the position given with an entry
  notional of 0 and every other field unchanged.
- `pending_status_refused`: in a pending episode, a vacant, initialized, open or liquidated position
  is refused with `OperationSequenceMismatch` (75).
- `pending_finalized_refused`: in a pending episode, a finalized position that still carries a
  transition nonce, a size, an entry price or notional, a pnl or funding remainder, a funding
  checkpoint, allocated atoms or a terminal gross credit is refused with
  `OperationSequenceMismatch`.
- `settled_notional_refused`: outside a pending episode, a position with an entry notional is
  refused with `InvalidAccountData`.
- `ok_iff`: the terminal finalize lets a position through exactly when, in a pending episode, it is
  collected, or finalized and carrying nothing, or, outside a pending episode, its entry notional is
  0.
- `Interface.TerminalFinalize.Refines.encode_err` (a field of the interface structure,
  `Interface/TerminalFinalize.lean`): when the encoder refuses the position with an error, the
  terminal finalize returns that error.

## Terminal finalize of a position with the position encoder
[`Headline/TerminalFinalizeEnc.lean`](Headline/TerminalFinalizeEnc.lean), namespace
`Headline.TerminalFinalizeEnc`; source commit d8a4d29f; the encoder accepts a position whose
locked fee is 0 or 100 to 5,000 bps and which `validate_intrinsic` accepts, read through the hand
model of `NOTES.md`, section 4, item 8.
- `answer`: on every position, the terminal finalize returns; it refuses with `InvalidAccountData` a
  position the encoder refuses, and otherwise answers as `Spec/TerminalFinalize.lean`.
- `invalid_refused`: a position the encoder refuses is refused with `InvalidAccountData`.
- `ok_notional_zero`, `ok_iff`: the statements of `Headline/TerminalFinalize.lean` with no
  hypothesis; a position goes through exactly when the encoder accepts it and the conditions of
  `ok_iff` hold.
- `pending_status_refused`, `pending_finalized_refused`, `settled_notional_refused`: the same, on a
  position the encoder accepts.

## Bucket appliers and terminal entry
[`Headline/BucketApply.lean`](Headline/BucketApply.lean), namespace `Headline.BucketApply`; source
commit d8a4d29f; Rust `accounting::{close, terminal}`; the ring applier, kept opaque, is assumed to
return on the owner ring and on the fee ring, and the margin encoder, kept opaque, to return.
- `close_full_clears`: after a full close, the trader bucket holds no allocated atom and no open
  unsettled position, its free atoms are the plan's, and no field but the two rings, the free atoms
  and the revision changes.
- `decrease_allocated_le`: after a decrease, the bucket's allocated atoms are at most the position's
  allocated atoms, and it has one open unsettled position.
- `decrease_refused`: a decrease by zero, or by at least the position's absolute size, is refused
  with `InvalidArgument`.
- `finalize_keeps_balances`: a terminal finalize changes neither the bucket's free atoms, nor its
  allocated atoms, nor its open unsettled count; only the two rings and the revision.
- `enter_settles`: a market enters its terminal state only from `Active`, `CloseOnly` or
  `SafetyOnly`; its margin is then `Settled`, with the revision plus one, and every other field as
  it was.
- `enter_refused`: from any other lifecycle, the entry is refused with `OperationSequenceMismatch`
  (75).

## Bucket appliers and terminal entry with the ring applier and the margin encoder
[`Headline/BucketRing.lean`](Headline/BucketRing.lean), namespace `Headline.BucketRing`; source
commit d8a4d29f; a ring plan fits when it is disabled or its issue index is below 50; `applyPlan`
is the side `Interface/RingClaim.lean` gives.
- `close_full_answer`, `finalize_answer`: with two plans that fit, the full close and the terminal
  finalize write what `Headline/BucketApply.lean` says, and the owner and fee rings `applyPlan`
  gives on the bucket's rings and the plans.
- `decrease_answer`, `decrease_allocated_le`: the same for the decrease, which keeps at most the
  position's allocated atoms.
- `decrease_refused`: a decrease by zero, or by at least the position's absolute size, is refused
  with `InvalidArgument`, whatever the plans.
- `close_full_panics`, `decrease_panics`, `finalize_panics`: with an owner or fee plan that does not
  fit, the step panics (the decrease once its reduction is accepted).
- `enter_answer`, `enter_settles`, `enter_refused`: the terminal entry of
  `Headline/BucketApply.lean` with no hypothesis on the encoder.

## Session arithmetic
[`Headline/SessionArith.lean`](Headline/SessionArith.lean), namespace `Headline.SessionArith`;
source commit d8a4d29f; Rust `session`.
- `net_return_bounds`: a net return is between −10,000 and 20,000 bps, at most 0 for a loss and at
  least 0 for a gain.
- `net_return_floor`: for a non-zero basis, the size of a net return `r` is the size of the result
  `p` over the basis, in bps, rounded toward zero: `|r| · basis ≤ |p| · 10000`, and, below the cap
  (10,000 for a loss, 20,000 for a gain), `|p| · 10000 < (|r| + 1) · basis`.
- `terminal_loss`: after a loss `p` above `i128::MIN`, the terminal value is `max(basis + p, 0)`, at
  most the basis.
- `long_lived_iff`: a session is long-lived exactly when it spans more than 1,512,000 slots or more
  than 604,800 seconds.
- `status_code`: the legitimacy status code never fails, and is one of 0, 2, 3, 4 and 5.

## Admission rules and guard order
[`Headline/Policy.lean`](Headline/Policy.lean), namespace `Headline.Policy`; source commit 006d4f53;
Rust `quote::policy`, `quote::guard`.
- `single_source_tier`: a market whose oracle flags carry a single-source proof passes the policy
  tier test either as tier A on route A with at least one source, venue and correlation group, or as
  tier C on route C with exactly one of each.
- `temporal_depth_single_source`: with a single-source proof, the temporal-depth rule passes a tier
  C market on route C with one source, venue and correlation group, a coverage of at least 9,000 bps
  and a dispersion of at most 50 bps, and no other shape.
- `strictest_guard`: the strictest of two guards is one of them, of a precedence at least that of
  each.
- `envelope_iff`: the numeric envelope accepts exactly an activation liquidity of at most
  8,645,182,914,643,402 whose widest notional is below `2^110`; it refuses the others with the error
  2.

## Execution rules
[`Headline/QuoteExecution.lean`](Headline/QuoteExecution.lean), namespace `Headline.QuoteExecution`;
source commit 006d4f53; Rust `quote::execution`, `quote::premium`, `quote::spread`; a mode and a
resize are read as the modes of the same name.
- `wire_codes_distinct`: two modes with the same `(action, mode)` bytes are the same mode.
- `lifecycle_admitted`: an admitted lifecycle is on a market and a runtime of status 1, and is
  either an `Open` on a parent in lifecycle mode 0 or a `CloseFull` on a parent in mode at most 2.
- `notional_open`: an admitted `Open` has a magnitude between the minimum and both the maximum and
  the cap.
- `cached_close_result`: a cached close revision whose result revisions differ from the observed
  ones does not pass.
- `resize_close_full`: a resize answered `CloseFull` is asked in mode `CloseFull`, on a position of
  status 2 and of non-zero size, for a delta of the opposite sign and the same magnitude.
- `smoothed_premium_between`: the smoothed premium always returns, between the previous premium and
  the target.
- `q32_toward_zero`: `q32_from_signed_bps` rounds toward zero: an answer `q` has
  `|q| · 10^4 ≤ |bps| · 2^32 < (|q| + 1) · 10^4`.
- `default_max_spread_le`: the default cap of the total spread is at most 5,000 bps and at most
  twice the base spread.

## Protective settlement timeout
[`Headline/ProtectiveTimeout.lean`](Headline/ProtectiveTimeout.lean), namespace
`Headline.ProtectiveTimeout`; source commit d8a4d29f; Rust `accounting::liquidation`.
- `admitted_after_timeout`: an admitted protective settlement is on a `CloseOnly` or `SafetyOnly`
  market with an active non-oracle incident, at least 43,200 slots and 18,000 seconds after the
  incident.
- `admitted_when`: under these conditions, with the time difference inside `i64`, it is admitted.
- `refused_code`: every refusal answers the code 109 (`ProtectiveSettlementNotEligible`).

## Wide conversions and secure fills
[`Headline/ConvertWide.lean`](Headline/ConvertWide.lean), namespace `Headline.ConvertWide`; source
commit d8a4d29f; Rust `convert`, `secure`; `s` is the scale of 6 to 9 decimals.
- `debit_rounds_up`: for a nonzero price and a quote with `quote · s < 2^192`, a debit `w` is the
  least number of atoms whose value at the price covers the quote:
  `quote · s · 2^64 ≤ w · price · 10^6`, and one atom less does not.
- `payout_rounds_down`: under the same conditions, a payout is the largest number of atoms whose
  value at the price does not exceed the quote.
- `quote_rounds_down`: a quote value is `⌊atoms · price · 10^6 / (s · 2^64)⌋`; a `u64` amount at a
  `u128` price never leaves the envelope.
- `debit_invalid_decimals`, `debit_zero_price`, `debit_out_of_envelope`; for the payout
  `payout_invalid_decimals`, `payout_zero_price`, `payout_out_of_envelope`; for the quote value
  `quote_invalid_decimals`, `quote_zero_price`: refused with `InvalidDecimals` outside 6 to 9
  decimals, with `ZeroPrice` for a zero price, with `OutOfEnvelope` (debit and payout) from
  `quote · s ≥ 2^192` on.
- `credited_value`: the credited value is the quote value rounded down, times 5000/10000 rounded
  down.
- `cap_min`: `cap_quote_wide` answers the smaller of the value and the cap.
- `open_ok`, `open_refused`: the requirement is twice the initial margin, with its atoms at the low
  price rounded up; refused with `InsufficientFreeAtoms` above the free atoms, with
  `InvalidNarrowing` above `u64`.
- `final_partition`: the atoms debited are the smaller of the debit rounded up and the eligible
  atoms; the covered and uncovered losses add up to the loss.
- `compose_ok`, `compose_inverted`, `compose_out_of_envelope`: the confidence is the half-width of
  the band in bps of the point, rounded up; refused with `InvertedPriceBounds` unless
  `0 < lower ≤ point ≤ upper`, and with `OutOfEnvelope` above 65,535 bps.
- `checked_buy_bounds`, `checked_sell_bounds`: a checked buy fill is at least the oracle price and
  pays at least the quote rescaled to the worse of the two prices; a checked sell fill is at least 1
  and at most the quote.
- `fill_agrees`, `fill_buy_saturates`, `fill_sell_saturates`: `secure_fill` answers as
  `checked_secure_fill` when it succeeds, `u64::MAX` for a refused buy, 1 or `u64::MAX` for a
  refused sell.

## Callers of the conversions
[`Headline/ConvertCallers.lean`](Headline/ConvertCallers.lean), namespace `Headline.ConvertCallers`;
source commit d8a4d29f; Rust `accounting::{close, liquidation, position}`; no hypothesis on a
conversion or a fill.
- `degraded_reference_fill`, `degraded_reference_refused`: with a reference, the degraded close
  price takes the checked fill when it answers, and no fill when it refuses.
- `reward_cap_value`, `reward_cap_invalid_decimals`: the reward cap is 50,000,000 quote units
  converted at the upper price and rounded down, `u64::MAX` when that does not fit, and
  `InvalidCollateralProfile` (72) outside 6 to 9 decimals.
- `sufficient_backing`: the capacity check reads the backing's quote value rounded down.
- `pool_fee_debit_rounds_up`, `pool_fee_protocol_rounds_down`, `pool_fee_creator_rounds_down`: the
  Open fee's debit is the charge converted at the lower price bound and rounded up; its protocol and
  creator atoms are their shares converted at the upper bound and rounded down.

## Decrease of a position
[`Headline/Decrease.lean`](Headline/Decrease.lean), namespace `Headline.Decrease`; source commit
d8a4d29f; Rust `accounting::position`.
- `size_moves_toward_zero`: the absolute size is the position's less the reduction, on the same
  side, and the reduction is above 0.
- `funding_basis_kept`: size times checkpoint plus remainder is the same before and after, with a
  remainder at least 0 and below the new absolute size.
- `notional_is_size`, `revision_plus_one`: the entry notional is the new absolute size; the revision
  grows by 1.
- `refuses_reduction`, `refuses_shape`: a reduction of 0 or of at least the absolute size is refused
  with `InvalidArgument`; a position the shape check refuses, with `InvalidAccountData`.

## Decrease plan
[`Headline/DecreasePlan.lean`](Headline/DecreasePlan.lean), namespace `Headline.DecreasePlan`;
source commit d8a4d29f; Rust `accounting::close`.
- `allocation_split`: the candidate's allocation and the released share
  `⌊allocated · reduce / |size|⌋` add up to the position's allocation; the released share times the
  absolute size is at most the allocation times the reduction; the candidate keeps part of a
  non-zero allocation.
- `candidate_is_decrease`: the candidate is the decrease of the position by the reduction, at the
  plan's revision.

## Increase of a position
[`Headline/Increase.lean`](Headline/Increase.lean), namespace `Headline.Increase`; source commit
d8a4d29f; Rust `accounting::position`; the three `U256` operations as `U256Exact` states.
- `allocates`: the candidate holds the position's allocated atoms plus the added atoms, below
  `2^64`.
- `entry_price`: the entry price is
  `(|size| + |delta|) · old · price / (|size| · price + |delta| · old)`, between the old entry price
  and the execution price, rounded up for a long and down for a short.
- `size_funding`: the size moves by `delta`; size times checkpoint plus remainder grows by
  `delta · index`; the revision grows by 1.
- `keeps`: no other field is written.
- `refuses_argument`, `refuses_shape`: a `delta` of 0, of `i64::MIN` or on the other side, or a
  price of 0, is refused with `InvalidArgument`; a position the shape check refuses, with
  `InvalidAccountData`.

## Increase at a merged entry price
[`Headline/IncreaseAt.lean`](Headline/IncreaseAt.lean), namespace `Headline.IncreaseAt`; source
commit 5b65de6c; Rust `accounting::position`; on `Interface.IncreaseAt` (`Refines`, and
`RefinesExact`, with the three `U256` operations exact); a position is read through the fields the
increase reads.
- `entry_answer`: on every input, `increase_entry_price` answers as `entryPrice`: a refusal of the
  same code, or the entry price it computes.
- `entry_ok`: an entry price it returns is `next · entry · price` over `old · price + dn · entry`,
  rounded up for a buy and down otherwise, and at least 1.
- `answer`: on every input, `candidate_increase_position_at` answers as `increaseAt` of the fields
  read: a refusal of the same code, or a candidate whose written fields are those of the
  specification and whose other fields are those of the position, after its encoding.
- `candidate_at`: a candidate it returns is the specification's answer.
- `refines_zero`, `exact_zero`: at a merged entry price of 0 it satisfies the statements of
  `Interface.Increase` and `Interface.IncreaseExact`, so the theorems of the groups "Increase of a
  position" and "Increase of a position with its `U256` operations" hold of it.
- `given`, `given_candidate`: at a merged entry price that is not 0, on a position and an increase
  that `RealSpec.IncreaseM.increase` accepts with the candidate `n`, it answers `n` with that entry
  price, after its encoding.

## Increase of a position with its `U256` operations
[`Headline/IncreaseExact.lean`](Headline/IncreaseExact.lean),
[`Headline/Increase.lean`](Headline/Increase.lean), namespaces `Headline.Increase`,
`Headline.IncreaseExact`; source commit d8a4d29f. The theorems of `Headline/Increase.lean` with no
hypothesis on the three operations: `answer`, `allocates`, `entry_price`, `size_funding`, `keeps`,
`refuses_argument`, `refuses_shape`.
## Funding accrual
[`Headline/FundingAccrual.lean`](Headline/FundingAccrual.lean), namespace `Headline.FundingAccrual`;
source commit d8a4d29f; Rust `accounting::solvency`.
- `funding_conserved`: `index · 9000 + remainder` grows by exactly the funding rate of the premium
  times the elapsed slots; the remainder stays between −8999 and 8999.
- `funding_follows_premium`: the funding has the sign of the premium, is 0 inside the 0.05 %
  deadband, and is at most the rate cap times the elapsed slots.
- `revision_on_change`, `same_slot_keeps`: the state and the revision change exactly when the target
  is after the last accrual slot.
- `refuses_live`, `refuses_state`: the live check's refusal is the accrual's; a last accrual slot of
  0, a remainder out of range or a target before the last accrual slot is refused with
  `InvalidAccountData`.

## Funding accrual with the solvency encoder
[`Headline/FundingAccrualEnc.lean`](Headline/FundingAccrualEnc.lean), namespace
`Headline.FundingAccrualEnc`; source commit d8a4d29f; the encoder accepts an account that
`validate_intrinsic` accepts, read through the hand model of `NOTES.md`, section 4, item 8, and
whose last joint observation `validate_common` accepts.
- `answer`, `returns`: on every account, premium and target slot, the accrual returns; it refuses
  with `InvalidAccountData` an account the encoder refuses, and otherwise answers as
  `Spec/FundingAccrualM.lean` with an encoder that returns.
- `invalid_refused`, `ok_valid`, `candidate`: an account the encoder refuses is refused with
  `InvalidAccountData`; a candidate is returned only on an account the encoder accepts, and is the
  specification's answer on it.
- `refuses_live`, `refuses_state`: the theorems of `Headline/FundingAccrual.lean` on an account the
  encoder accepts, with no hypothesis on the encoder's answer.
- `encode_total`: the encoder returns on every account.

## Joint observation acceptance
[`Headline/Accept.lean`](Headline/Accept.lean), namespace `Headline.Accept`; source commit d8a4d29f;
Rust `accounting::solvency`; on every input on which the encoder returns for the account and for the
candidate.
- `requires`: an answer that is not a refusal requires secure references both set or both unset, a
  live and inactive account, not frozen, with its four keys set, a live liability candidate of its
  shape, two observations of the identity shape, no funding revision overflow and a funding
  candidate that passes its tests.
- `noWrite_iff`: such an answer is no write exactly when the commit kind is `Observe` and the
  encoder writes the candidate to the account's bytes.
- `commit`: any other answer commits the candidate with the solvency revision plus one, below
  `2^64`, and the candidate's other fields.
- `refuses_secure`: exactly one secure reference set is refused with `InvalidAccountData`.

## Joint observation acceptance with the solvency encoder
[`Headline/AcceptEnc.lean`](Headline/AcceptEnc.lean),
[`Headline/FundingAccrualEnc.lean`](Headline/FundingAccrualEnc.lean), namespaces
`Headline.AcceptEnc`, `Headline.FundingAccrualEnc`; source commit d8a4d29f; the encoder accepts an
account as in the group "Funding accrual with the solvency encoder", and `img` is the bytes it
writes for an account it accepts.
- `answer`, `returns`: on every input, the acceptance returns; it answers as `Spec/AcceptM.lean` on
  the encoder's answers for the account and for the candidate (`img`, or `InvalidAccountData` for an
  account the encoder refuses), a commit returned when the encoder accepts it and refused with
  `InvalidAccountData` otherwise.
- `invalid_refused`, `ok_valid`: an account the encoder refuses is refused with
  `InvalidAccountData`, whatever the other inputs; an answer that is not a refusal comes from an
  account and a candidate the encoder accepts.
- `noWrite_iff`: such an answer is no write exactly when the commit kind is `Observe` and the
  candidate's bytes are the account's.
- `commit`: any other answer is the commit of an account the encoder accepts, with the solvency
  revision plus one, below `2^64`, and the candidate's other fields.
- `requires`, `refuses_secure`: the theorems of `Headline/Accept.lean`, with no hypothesis on the
  encoder's answer.
- `encode_total`, `encode_encA`, `encThen_valid`: the encoder returns on every account, its answer
  is `img` or `InvalidAccountData`, and a commit after its encoding is returned exactly when the
  encoder accepts it.

## Terminal entry
[`Headline/TerminalEntry.lean`](Headline/TerminalEntry.lean), namespace `Headline.TerminalEntry`;
source commit d8a4d29f; Rust `accounting::terminal`.
- `entry_checked`: the account was live, inactive, not frozen, with its four keys set, both
  observations have the identity shape, its four terminal fields were 0, and the observation
  represents its funding revision.
- `candidate_terminal`: the candidate is not live, holds the terminal observation, and has its nonce
  and its revision plus 1.
- `no_second_entry`, `no_entry_on_state`: an entered account is not entered again; nor is an account
  with a terminal field not 0 or an observation of another funding revision.

## Terminal entry with the solvency encoder
[`Headline/TerminalEntryEnc.lean`](Headline/TerminalEntryEnc.lean),
[`Headline/FundingAccrualEnc.lean`](Headline/FundingAccrualEnc.lean), namespaces
`Headline.FundingAccrualEnc`, `Headline.TerminalEntryEnc`; source commit d8a4d29f; the encoder
accepts an account as in the group "Funding accrual with the solvency encoder".
- `answer`, `returns`: on every account and observation, the entry returns; it refuses with
  `InvalidAccountData` an account the encoder refuses, and otherwise answers as
  `Spec/TerminalEntryM.lean` with an encoder that returns, its candidate returned when the encoder
  accepts it and refused with `InvalidAccountData` otherwise.
- `invalid_refused`, `candidate_valid`: an account the encoder refuses is refused with
  `InvalidAccountData`; a returned candidate comes from an account the encoder accepts, and the
  encoder accepts it.
- `refuses_live`, `refuses_state`: the theorems of `Headline/TerminalEntry.lean` on an account the
  encoder accepts, with no hypothesis on the encoder's answer.
- `encode_total`, `encThen_valid`: the encoder returns on every account, and a candidate after its
  encoding is returned exactly when the encoder accepts it.

## Closeout capacity refresh
[`Headline/CloseoutRefresh.lean`](Headline/CloseoutRefresh.lean), namespace
`Headline.CloseoutRefresh`; source commit d8a4d29f; Rust `accounting::liquidation`; for each answer
of the conversion.
- `fresh_certificate`: a written certificate is ready exactly when the margin has no bad debt,
  absorbs the smaller of the converted backing and `u64::MAX`, less the bad debt and floored at 0,
  and is accepted at the margin's revision and the account's solvency revision.
- `refresh_settles`: refreshing the candidate again at the same revisions returns it unchanged.
- `refuses_revision`, `refuses_link`: another revision is refused with `StateVersionMismatch`,
  unlinked accounts, an account not live or a zero observation hash with
  `OperationSequenceMismatch`, before the conversion.

## Terminal freeze
[`Headline/FreezeCore.lean`](Headline/FreezeCore.lean),
[`Headline/Freeze.lean`](Headline/Freeze.lean), namespaces `Headline.Freeze`, `Headline.FreezeCore`;
source commit d8a4d29f; Rust `accounting::terminal`; for each answer of the conversion.
- `writes`: the terminal asset is the backing's quote value at the lower price, narrowed to 64 bits
  and capped at the terminal positive quote total; the terminal prices and the funding freeze slot
  are the last observation's; the phase is `ClaimsReady`; the transition nonce and the solvency
  revision grow by 1; no other field changes.
- `covers`: the terminal asset is at most the total; the coverage is at most `2^64`, `2^64` for a
  total of 0, otherwise the asset over the total in Q64 rounded down, and `2^64` for a nonzero total
  exactly when the asset is the whole total.
- `requires`, `refuses_shape`, `refuses_link`, `refuses_ready`: the wrapper requires a bucket with
  no allocated atom and no open unsettled position, and a position with no size, price, notional,
  funding or atoms, initialized with nothing written or collected or finalized (otherwise refused
  with `OperationSequenceMismatch`); then linked accounts (otherwise `CollateralProfileMismatch`)
  and the seventeen tests of the freeze (otherwise `OperationSequenceMismatch`).

## Closeout refresh and terminal freezes with their conversion
[`Headline/QuoteCallers.lean`](Headline/QuoteCallers.lean), namespace `Headline.QuoteCallers`;
source commit d8a4d29f; Rust `accounting::{liquidation, terminal}`, `convert`; `sc` is the scale of
the collateral decimals, `pLo` the lower price.
- `quote_value`, `quote_invalid_decimals`, `quote_zero_price`: the conversion's value is
  `⌊atoms · price · 10^6 / (sc · 2^64)⌋`; decimals outside 6..9 are refused with 72, a zero price
  with 29.
- `refresh_answer`, `freeze_answer`, `wrap_answer`: on every input, the refresh, the freeze and its
  wrapper answer as their specifications of the fields read and of the conversion's answer.
- `refresh_certificate`: a written certificate absorbs
  `min(⌊backing · pLo · 10^6 / (sc · 2^64)⌋, u64::MAX)` less the bad debt, floored at 0.
- `freeze_writes`, `wrap_writes`: the terminal asset is
  `min(narrow(⌊backing · pLo · 10^6 / (sc · 2^64)⌋), total)`, with the other written fields.
- `refresh_invalid_decimals`, `refresh_zero_price`, `freeze_invalid_decimals`, `freeze_zero_price`,
  `wrap_invalid_decimals`, `wrap_zero_price`: once the checks pass, bad decimals are refused with 72
  and a zero lower price with 29.

## Account codecs
[`Headline/SolvencyCodec.lean`](Headline/SolvencyCodec.lean),
[`Headline/PositionCodec.lean`](Headline/PositionCodec.lean),
[`Headline/AccountChecks.lean`](Headline/AccountChecks.lean), namespaces `Headline.AccountChecks`,
`Headline.PositionCodec`, `Headline.SolvencyCodec`; source commit d8a4d29f; Rust `state::accounts`;
the solvency decoder and the two `validate_intrinsic` on the extraction of a copy of the source,
`NOTES.md`, section 4.
- `encode_returns` (both files), `jo_encode_returns`, `decode_returns` (both files),
  `jo_decode_returns`, `jo_is_zero_iff`: each encoder, each decoder and `is_zero` return on every
  value and every input (no panic, no divergence).
- `encode_ok_iff`, `jo_encode_ok_iff`: the solvency encoder returns `Ok` exactly when
  `validate_intrinsic` accepts the account and `validate_common` its last joint observation, the
  joint observation encoder exactly when `validate_common` accepts, the position encoder exactly
  when the locked fee is 0 or in 100..=5000 (`fee_ok_iff`) and `validate_intrinsic` accepts.
- `jo_is_zero_iff`, `validate_common_ok_iff`, `validate_common_refuses`: `is_zero` is `true` exactly
  when every field is zero; `validate_common` accepts exactly an all-zero observation or one to
  which none of its refusals (`JoFail`) applies, and refuses the others with `InvalidAccountData`;
  `encode_jo_valid`: the joint observation of an account the solvency encoder writes is one of
  those.
- `encode_layout`, `jo_encode_layout`: the bytes of an `Ok` are laid out field by field (`Layout`,
  `JoLayout`); `layout_bytes` (both files), `jo_layout_bytes`: those bytes are fixed by the fields.
- `encode_err_code`, `jo_encode_err_code`, `decode_err_code`, `jo_decode_err_code`: every refusal is
  `InvalidAccountData`.
- `decode_refused_iff`, `jo_decode_refused_iff`: a decoder refuses exactly the inputs that are not
  the bytes of a value its checks accept; `decode_ok_layout`: what it returns is laid out as the
  input and passes those checks; `decode_unique`: two solvency accounts the validations accept, laid
  out as the same input, are equal.
- `decode_encode` (both files), `jo_decode_encode`: decoding the bytes an encoder writes gives back
  the value; `encode_decode` (both files), `jo_encode_decode`: encoding a value the decoder returns
  gives back the input, byte for byte.
- `solvency_ok_iff`, `position_ok_iff`: each `validate_intrinsic` accepts exactly the values whose
  fields pass its checks (`SolvencyOk`, `PositionOk`, the checks of the Rust in its order);
  `solvency_encode_ok_iff`, `position_encode_ok_iff`: the solvency encoder returns `Ok` exactly when
  the account passes `SolvencyOk` and its joint observation is all zero or passes `validate_common`,
  the position encoder exactly when the fee is allowed and the position passes `PositionOk`;
  `solvency_decode_ok`, `position_decode_ok`: every value a decoder returns passes those checks.

## Close reward record
[`Headline/RewardCodec.lean`](Headline/RewardCodec.lean), namespace `Headline.RewardCodec`; source
commit d8a4d29f; Rust `state::reward`; 192 bytes.
- `decode_encode`: a record that `encode` accepts decodes back to itself.
- `encode_decode`: bytes that `decode` accepts are encoded back to the same bytes.
- `decode_accepts`: `decode` accepts exactly the bytes that pass its checks (192 bytes, the magic
  `clsrwrd1`, the version 1, bytes 10..16 and 188..192 zero) and whose fields pass the check of
  `encode`; it then returns the fields read at their offsets.
- `decode_refuses`: every refusal of `decode` is `InvalidAccountData`; `decode` never panics.
- `encode_refuses`: `encode` refuses exactly the records whose beneficiary, market, collateral
  descriptor or descriptor hash is 32 zero bytes, with `InvalidAccountData`.

## Cross bucket record
[`Headline/CrossBucketCodec.lean`](Headline/CrossBucketCodec.lean), namespace
`Headline.CrossBucketCodec`; source commit d8a4d29f; Rust `state::cross`; 256 bytes.
- `decode_encode`, `encode_decode`, `decode_refuses`: as for the close reward record.
- `decode_accepts`: `decode` accepts exactly the bytes that pass its checks (256 bytes, the magic
  `xcrsbv10`, the version 1, bytes 12..16 and 208..256 zero) and whose fields pass the check of
  `encode`; it then returns the fields read at their offsets.
- `encode_refuses`: `encode` refuses exactly the records whose collateral decimals are outside
  6..=9, whose mint shape is outside 1..=3, or whose trader root, owner, collateral mint, token
  program or vault is 32 zero bytes, with `InvalidAccountData`.

## Cross allocation record
[`Headline/CrossAllocationCodec.lean`](Headline/CrossAllocationCodec.lean), namespace
`Headline.CrossAllocationCodec`; source commit d8a4d29f; Rust `state::cross`; 320 bytes; the status
is read as its discriminant.
- `decode_encode`, `encode_decode`, `decode_refuses`: as for the close reward record.
- `decode_accepts`: `decode` accepts exactly the bytes that pass its checks (320 bytes, the magic
  `xcrsav10`, the version 1, bytes 11..16 and 248..320 zero, a status byte below 5) and whose fields
  pass the check of `encode`; it then returns the fields read at their offsets.
- `encode_refuses`: `encode` refuses exactly the records whose cross bucket, position, cross
  sub-bucket, market, collateral descriptor or descriptor hash is 32 zero bytes, or whose status
  refuses its amounts, with `InvalidAccountData`: Ready with any of funded, required margin or
  returnable atoms not zero; Active with funded or required margin zero or returnable not zero;
  Reserved with funded or required margin zero, required margin above funded, or returnable not
  zero; PendingReturn with funded zero; Swept with any of the three not zero.

## Order intent record
[`Headline/OrderIntentCodec.lean`](Headline/OrderIntentCodec.lean), namespace
`Headline.OrderIntentCodec`; source commit d8a4d29f; Rust `state::orders`; 640 bytes; an `i64` field
is written as its 64 bits.
- `decode_encode`, `encode_decode`, `decode_refuses`: as for the close reward record.
- `decode_accepts`: `decode` accepts exactly the bytes that pass its checks (640 bytes, the magic
  `orderv1_`, the version 1, byte 15 and bytes 534..536 and 608..640 zero) and whose fields pass the
  check of `encode`; it then returns the fields read at their offsets.
- `encode_refuses`: `encode` refuses exactly the records that fail one of its four checks, with
  `InvalidAccountData`: the field check (kind 1 to 3, side 1 or 2, status 1 to 8, the six keys not
  32 zero bytes, nonce, expiry slot and revision not 0, expiry time above 0, flags below 2, flags 0
  exactly when the extension is 32 zero bytes); the nonce domain (a limit open order, kind 1,
  refuses a nonce from 2^63, a close order a nonce below 2^63); the reservation (a limit open order
  refuses when "status 1" differs from "reserved atoms, limit price and signed size not 0 and the
  signed size not `i64::MIN`"); the trigger (a close order refuses a trigger basis other than 1, a
  zero trigger price, maximum close size or minimum execution price, or a maximum execution price
  below the minimum).

## Stored oracle evidence
[`Headline/OracleStored.lean`](Headline/OracleStored.lean), namespace `Headline.OracleStored`;
source commit d8a4d29f; Rust `oracle::stored`.
- `age_ok_accepts`: `age_ok` never panics, and answers `true` exactly when `oldest ≠ 0`,
  `oldest ≤ published ≤ slot`, `slot ≤ oldest + policy_age` and `slot ≤ oldest + cap`, with a cap of
  2 slots in Live mode and 8 in voluntary stored mode.
- `age_ok_live_two`, `age_ok_stored_eight`: an accepted observation is at most 2 slots old in Live
  mode, at most 8 in voluntary stored mode.
- `age_ok_live_then_stored`: what Live accepts, voluntary stored accepts.
- `age_bounds`: `age_bound` is the policy age capped at 8, `live_age_bound` capped at 2; neither
  panics.
- `flag_values`, `flag_round_trip`, `from_flag_bit7`: the flag byte is 0 or 128; it reads back as
  its mode; a byte reads as voluntary stored exactly when it is at least 128 (bit 7), whatever its
  other bits.
- `persisted_cells_refuses`: never panics; refused, with `InvalidInstructionData`, exactly when no
  cell is present, more than 3 are, the mask names a cell outside the present ones, the topology
  bit (0x40) is set with a nonzero mask, or the mask names every present cell.
- `persisted_cells_stored`, `persisted_cells_live`, `persisted_cells_masked`: what an accepted
  answer persists, by topology bit and mask.
- `persisted_cells_canonical`: one encoding for each answer.
- `raw_slot_reads`, `raw_slot_long`: `raw_slot` never panics, reads the little-endian u64 at
  `Spec.OracleStored.rawSlotAt` (byte 112 of a snapshot that starts with `MIMIRCSP`, else byte 140
  when byte 107 is 1, 5, 6 or 7, else byte 116), is refused with `InvalidInstructionData` exactly
  when the snapshot ends before those 8 bytes, and never at 148 bytes or more.
- `u16a_reads`, `u32a_reads`, `u64a_reads`, `i64a_reads`, `u128a_reads`: the little-endian value of
  the 2, 4, 8, 8 (as the 64 bits of the `i64`) or 16 bytes at the offset when they are inside the
  data, `InvalidInstructionData` when they are not; never a panic.
- `evidence_flags`, `age_caps`, `layout_consts`: the constants of `stored.rs` (flag bits, age caps,
  the evidence mask at payload byte 147, version 2, seed `feed_evidence_v2`, magic `CLDFEV02`) and
  the constant assertion.

## Composite oracle accounts
[`Headline/OracleComposite.lean`](Headline/OracleComposite.lean), namespace
`Headline.OracleComposite`; source commit d8a4d29f; Rust `oracle::composite`.
- `layout_accepts`, `layout_accepted`, `layout_refuses`, `layout_refusal_code`: `layout` never
  panics; what it accepts, with the layout it gives; every account outside those conditions is
  refused, and every refusal is `InvalidAccountData`.
- `component_rows`, `converter_rows`: where component row `r` and its ring lie in an accepted layout
  (`670 + 160n + stride·r`, ring `ring` bytes later), the converter region after the component rows,
  converter row `k` at `converter + 1,797 + 944k`, its ring 400 bytes later; `Layout::row` and
  `Layout::ring_at` return these offsets.
- `classify_degraded_short_panics`, `classify_degraded_answer`, `classify_degraded_refuses`,
  `classify_degraded_refusal_code`: the panic case; an answer is 0, 1 or 2 with its conditions; the
  refusals with their conditions, each `InvalidAccountData`.
- `component_span_ok_true`, `component_span_ok_refuses`, `component_span_ok_refusal_code`: the
  component span as a test on every component slot, and its refusals.
- `snapshot_age_ok_short`, `snapshot_age_ok_refusal_code`, `snapshot_age_ok_fresh`,
  `snapshot_age_ok_degraded`, `snapshot_age_ok_carried`: the snapshot age in its three branches,
  each as an exact condition on the publication slot, the oldest component slot, the current slot,
  the CFC ages and every component slot.
- `conversion_feed_id_none`, `conversion_feed_id_some`, `notice_kind_value`, `facts_copied`: the
  converter feed id (none without a converter, else the 32 bytes at `converter + 16`), the notice
  byte, and the 11 facts copied byte for byte.

## Evidence layout and live depth
[`Headline/OracleEvidenceLayout.lean`](Headline/OracleEvidenceLayout.lean), namespace
`Headline.OracleEvidenceLayout`; source commit d8a4d29f; Rust `oracle::evidence`.
- `layout_returns`, `layout_refusal_code`, `layout_accepted`: on at most 10 rows in all and an
  account of at most 10 MiB, `layout` never panics; every refusal is `InvalidAccountData`; an
  accepted geometry has its records from the end of the rows inside the account, `n + s` rows, row
  `r` at its offset (`1558 + 944r` for the feed's rows, the converter's rows after its 1,797-byte
  block), the converter at `1558 + 944n`, and empty slots from `n + s` to 9.
- `classic_live_depth_returns`, `classic_live_depth_refusal_code`, `classic_live_depth_accepted`: on
  an account of 651 bytes to 10 MiB whose bytes 649 and 650 add up to at most 10,
  `classic_live_depth` never panics; every refusal is `InvalidAccountData`; an accepted depth comes
  with an accepted layout and a non-zero mask (u64 at 294), and is from 1 to `2^128 − 1`.

## Oracle byte readers and caps
[`Headline/OracleCaps.lean`](Headline/OracleCaps.lean), namespace `Headline.OracleCaps`; source
commit d8a4d29f; Rust `oracle::caps`.
- `u16a_reads`, `u64a_reads`, `i64a_reads`, `u128a_reads`: each reader returns the little-endian
  value of its 2, 8, 8 (bit pattern) or 16 bytes when they are inside the data, and
  `InvalidInstructionData` otherwise, never panicking.
- `bad_code`: `bad` is `InvalidAccountData`.
- `live_cap_mode_iff`: the live caps apply exactly to the point mode 3 and the dual mode 5.
- `live_point_market_cap_bound`: the live market cap is `10 × depth`, saturating at `u128::MAX`,
  exact when it fits, never below the position cap `3 × depth`.
- `secure_caps_bound`: the secure caps are `25 ×` and `35 ×` the floor (saturating), the position
  cap at most the shared cap, exact when `35 × floor` fits.
- `point_caps_choice`: `point_caps` gives the secure caps exactly with the secure lift, and the
  sampled caps (at most a tenth and a quarter of the floor) otherwise; the position cap is at most
  the shared cap.
- `span_fits`, `span_refuses`: `span` returns both clocks as `u32` exactly when both are in
  `0 ..= u32::MAX`, and refuses with `InvalidAccountData` otherwise.
- `meet_intervals`, `meet_none`: `meet` of two intervals is `(max start, min end)`; `None` leaves
  the other support.

## Sampled floor and leg overlap
[`Headline/OracleCapsSampled.lean`](Headline/OracleCapsSampled.lean), namespace
`Headline.OracleCapsSampled`; source commit d8a4d29f; Rust `oracle::caps`.
- `sampled_floor_usdc_converts`, `sampled_floor_usdc_refuses`: `sampled_floor_usdc` returns
  `⌊F · L · 10^6 / (10^d · 2^64)⌋` when `d ≤ 18`, `L ≠ 0`, `F · L · 10^6 < 2^256` and
  `⌊F · L · 10^6 / 10^d⌋ < 2^192`, and `InvalidAccountData` when one of them fails, never panicking.
- `sampled_floor_usdc_unit`: at six quote decimals and the unit price `L = 2^64`, an accepted
  conversion is the floor itself.
- `overlap_point`: a non-empty leg list whose legs are all `POINT` gives `POINT`.
- `overlap_refuses`, `overlap_refusal`: `overlap` refuses, always with `InvalidAccountData`, exactly
  on a sampled leg set (more than one real leg or a `POINT` leg, and a sampled real leg) with a real
  leg without support or a common support missing, inverted or shorter than 120 s.
- `overlap_unsampled_accepts`: an unsampled leg set that is not all `POINT` is never refused; it
  gives `None` when a real leg has no support, else the common support of the real legs.
- `overlap_sampled_inside`: an accepted sampled leg set gives a common support `(s, e)` with
  `s ≤ e`, at least 120 s long, inside the interval of every leg that is not `POINT`.
- `divLimbs_fold_div`, `divLimbsAt_div` (from `divLimbs_fold_five`): on the specification
  `divLimbsAt` of `div_limbs` at 5b65de6c, for a divisor in `(0, 2^64]` and a starting remainder
  below it, the five limbs returned are the base-`2^64` digits of
  `⌊(rem · 2^320 + Σ wᵢ · 2^(64i)) / divisor⌋` (limbs least significant first, as the Rust array)
  and the remainder after the last step is the remainder of that division.
- `divLimbsAt_above_two_pow_64`: by evaluation, above `2^64` the limbs are not the quotient:
  `[0, 0, 0, 0, 1]` by `2^64 + 1` gives five zero limbs, the quotient being
  `2^192 − 2^128 + 2^64 − 1`.
- `divLimbsAt_pow_ten`, `divLimbsAt_pow_ten_witness`: at the divisors `sampled_floor_usdc` passes,
  `10^d` with `d ≤ 18` and the remainder 0, the limbs are the digits of `⌊Σ wᵢ · 2^(64i) / 10^d⌋`.

## Feed depth and live cap
[`Headline/OracleFeedDepth.lean`](Headline/OracleFeedDepth.lean),
[`Headline/OracleFeedDepthDomain.lean`](Headline/OracleFeedDepthDomain.lean), namespaces
`Headline.OracleFeedDepth`, `Headline.OracleFeedDepthDomain`; source commit 88c321dd; Rust
`oracle::admission`, on the program's own text at 88c321dd, for every answer of
`classic_live_depth`, which is extracted with them. The same theorems on the account domain, with
no premise on that answer, are in the group "Feed depth and live cap on the account domain".
- `feed_depth_live_error`: an error of the live depth is the answer of `feed_depth_usd`.
- `feed_depth_short`: under an answer `Ok` of `classic_live_depth` on data of at most 650 bytes,
  `feed_depth_usd` refuses with `InvalidAccountData`. The program's `classic_live_depth` fails on
  such data, so for the program the premise never holds and the theorem states nothing; the
  program's three functions fail there (`FailsOutside` below).
- `feed_depth_six`: an accepted 6-decimal feed depth is at most the live depth and at most the
  completed depth of every counted row; every row below the row count was accepted, and the count is
  at most the row count.
- `feed_depth_not_ready`: a counted row whose completed window is not ready (version not 1, end slot
  0 or before the minimum end slot, completed depth 0) makes `feed_depth_usd` refuse.
- `feed_depth_nine`: an accepted 9-decimal (SOL-quoted) depth is the conversion
  `sampledFloorUsdc d L 9` of the rows' depth `d` through the snapshot's lower bound `L`.
- `row_refusal_iff`: a row refuses exactly when its ring is not inside the data
  (`InvalidAccountData`) or when it counts and its completed window is not ready
  (`WINDOW_NOT_READY`); `rows_first_refusal`, `rows_refusal_first`: the rows refuse exactly with the
  refusal of the first refusing row, every row before it accepted.
- `feed_depth_first_row`: the first refusing row below the row count gives the refusal of
  `feed_depth_usd`, with its code.
- `feed_depth_decimals`, `feed_depth_conversion`: after accepted rows, a quotation in neither 6
  decimals nor 9 decimals with the snapshot flag, and a refused conversion, each give
  `InvalidAccountData`.
- `feed_depth_config_missing`, `feed_depth_lower_missing`: under an answer `Ok` of
  `classic_live_depth`, a configuration not inside the data gives `InvalidAccountData` and a missing
  lower bound `InvalidInstructionData`. For the program an answer `Ok` puts the configuration and,
  with the snapshot flag, the lower bound inside the data (`config_inside_of_answer`,
  `lower_inside_of_answer` below): the premises never hold together and the two theorems state
  nothing about the program.
- `feed_depth_refusal`: every refusal of `feed_depth_usd` after a live depth is one of those, with
  its code, or data of at most 650 bytes (`InvalidAccountData`, under the premise of
  `feed_depth_short`); for the program, short data, a missing configuration and a missing lower
  bound do not occur after an answer `Ok`.
- `live_cap_le_cap`, `live_cap_budget`: an accepted live cap is
  `min(d · multiple / 10^4, 5 · 10^10)` for the accepted feed depth at minimum end slot 0 (2,500 bps
  for one counted row, else 10,000), so never above `5 · 10^10`.
- `live_cap_depth_error`, `live_cap_overflow`, `live_cap_refusal`: `live_cap` refuses exactly in two
  cases: a refusal of `feed_depth_usd` at minimum end slot 0 (same code), or `InvalidAccountData`
  after an accepted feed depth `(d, k)` whose product `d · multiple(k)` leaves 128 bits.

## Feed depth and live cap on the account domain
[`Headline/OracleFeedDepthDomain.lean`](Headline/OracleFeedDepthDomain.lean), namespace
`Headline.OracleFeedDepthDomain`; source commit 5b65de6c; from
`Interface/OracleFeedDepthDomain.lean`; no premise on an answer of `classic_live_depth`; the domain
`Interface.OracleFeedDepthDomain.Domain`: an account of 651 to 10,485,760 bytes whose row counts
add up to at most 10.
- `Interface.OracleFeedDepthDomain.Refines` (an interface structure,
  `Interface/OracleFeedDepthDomain.lean`): on the domain, `classic_live_depth`, `feed_depth_usd`
  and `live_cap` return `classicLiveDepth` of the account, `feedDepthUsd` of it and `liveCap` of
  it, with their codes; `Interface.OracleFeedDepthDomain.Refines.of_callee` composes it from the
  statements of `Interface/OracleFeedDepth.lean` (for every answer of the callee) and the live
  depth's own statement on the domain.
- `Interface.OracleFeedDepthDomain.FailsOutside` (an interface structure, same file): on at most
  650 bytes, and on more than 650 bytes with row counts adding up to more than 10, the three
  functions fail; it is proven for the program's extraction, as `Refines` is.
  `Interface.OracleFeedDepthDomain.domain_zeros651`: an account of 651 zero bytes is in the domain;
  `Interface.OracleFeedDepthDomain.not_domain_rows11`: an account of 651 bytes whose byte 649 is 11
  is not.
- `live_returns`, `live_ok`, `live_err`: on the domain `classic_live_depth` returns, and its answer
  is read from `classicLiveDepth` of the bytes.
- `live_cap_le_cap_on`, `live_cap_budget_on`, `live_cap_depth_error_on`, `live_cap_overflow_on`,
  `live_cap_refusal_on`: the five theorems on `live_cap` above, on the domain, with no premise on
  the live depth.
- `feed_depth_not_ready_on`: a counted row whose completed window is not ready makes
  `feed_depth_usd` refuse, whatever the live depth.
- `feed_depth_live_error_on`, `feed_depth_six_on`, `feed_depth_nine_on`, `feed_depth_first_row_on`,
  `feed_depth_decimals_on`, `feed_depth_conversion_on`: the theorems on `feed_depth_usd` above, with
  a condition on `classicLiveDepth` of the bytes in place of the answer of `classic_live_depth`.
- `feed_depth_refusal_on`: every refusal of `feed_depth_usd` on the domain is a refusal of the live
  depth (same code) or one of the refusals after an accepted live depth, with its code; the missing
  configuration and the missing lower bound listed there never occur.
- `config_inside`, `lower_inside`: after an accepted live depth of the specification the
  configuration and, with the snapshot flag, the lower bound are inside the data (the accepted
  layout ends at the end of the data, after them). `config_inside_of_answer`,
  `lower_inside_of_answer`: the same for an answer `Ok` of `classic_live_depth` of a model stated on
  the domain and failing outside it, as the program is, at any length.
- `classicLiveDepth_zeros651`, `feed_depth_zeros651`: on 651 zero bytes the live depth of the
  specification refuses with `InvalidAccountData` (no row: the layout ends at byte 1,558), and
  `feed_depth_usd` refuses with it.
- `liveOne`, `domain_liveOne`, `classicLiveDepth_liveOne`, `feedDepthUsd_liveOne`,
  `liveCap_liveOne`, `live_liveOne`, `feed_depth_liveOne`, `live_cap_liveOne`: on an account of
  2,506 bytes with one row, the live depth is accepted (2^16), `feed_depth_usd` at minimum end slot
  0 accepts `(2^16, 1)` quoted in 6 decimals and `live_cap` accepts 16,384: the hypotheses of
  `live_ok`, `feed_depth_six_on`, `live_cap_le_cap_on` and `live_cap_budget_on` hold together.
- `notReady`, `decimals7`, `big` (that account with ring version 0, with a configuration in 7
  decimals, with a value and completed depth of 2^127), `not_ready_witness`, `first_row_witness`,
  `decimals_witness`, `overflow_witness`, `live_cap_zeros651`: the hypotheses of
  `feed_depth_not_ready_on`, `feed_depth_first_row_on`, `feed_depth_decimals_on`,
  `live_cap_overflow_on`, `live_cap_depth_error_on` and `live_cap_refusal_on` hold on a concrete
  account, closed by evaluation.

## Feed depth in 9 decimals with a converter row
[`Headline/OracleFeedDepthSnapshot.lean`](Headline/OracleFeedDepthSnapshot.lean),
[`Headline/OracleFeedDepthSnapshotZero.lean`](Headline/OracleFeedDepthSnapshotZero.lean), namespaces
`Headline.OracleFeedDepthSnapshot`, `Headline.OracleFeedDepthSnapshotZero`; source commit 5b65de6c.
On an account of 5,251 bytes with one feed row and one converter row, quoted in 9 decimals, with a
lower bound of 1 in Q64 (`withSnapshot 1`), `feed_depth_usd` at minimum end slot 0 accepts `(65, 1)`
(`nine_witness`) and the lower bound is inside the data (`lower_inside_witness`,
`lower_inside_of_answer_witness`); with a lower bound of 0 the conversion refuses and so does
`feed_depth_usd`, with `InvalidAccountData` (`conversion_witness`).
## Generation bytes
[`Headline/RouteGeneration.lean`](Headline/RouteGeneration.lean), namespace
`Headline.RouteGeneration`; source commit d8a4d29f; Rust `oracle::route`.
- `generation_bytes`: `generation` returns the 8 bytes at 512..520 when the account has 520 bytes or
  more, and `InvalidAccountData` otherwise.

## Activation depth
[`Headline/RouteActivation.lean`](Headline/RouteActivation.lean), namespace
`Headline.RouteActivation`; source commit d8a4d29f; Rust `oracle::route`.
- `activation_refuses`, `activation_refusal`: `activation_depth_quote_e6` refuses with
  `OutOfEnvelope` exactly when the seed, the low price or the normalized cap is zero or the
  collateral decimals are outside 6..9, and with no other error.
- `activation_value`, `activation_spec`: otherwise it returns
  `min(⌊⌊seed · price · 10^6 / (10^d · 2^64)⌋ · 5000 / 10000⌋, cap)`; it never panics and no `U256`
  step overflows.
- `activation_le_cap`, `activation_le_half_value`: an accepted depth is at most the cap and at most
  half the seed's quote value at the low price.
- `activation_mono_seed`, `activation_mono_price`: a larger seed, or a larger low price, all else
  equal, never gives a smaller accepted depth.

## Snapshot liveness
[`Headline/OracleLiveness.lean`](Headline/OracleLiveness.lean), namespace `Headline.OracleLiveness`;
source commit d8a4d29f; Rust `oracle::liveness`.
- `classify_never_fails`, `classify_live`: `classify` never panics or fails, on any slice, and its
  answer reads as the specification's classification of the byte values.
- `classify_bad_header`: without a valid header (512 bytes, magic `MIMIRSNP`, version 0, length
  field 512), `classify` answers `Malformed(Header)`.
- `classify_fresh_iff`: `classify` answers `Fresh` exactly on a valid header, status byte 104 zero
  and zero liveness bytes 156..188.
- `classify_malformed`, `classify_validated`: every `Malformed(r)` answer is a bad header
  (`Header`), status 0 with nonzero liveness bytes (`LivenessVersion`), or status nonzero and the
  refusal `r` of `validate_degraded`, whose 16 rules are checked in the Rust order; with a valid
  header and a nonzero status, `classify` answers what `validate_degraded` answers.
- `classify_degraded`: a `Degraded` answer has a valid header, status 1, price state 1 or 2 (byte
  185), a nonzero condition (180), `0 < since ≤` the published slot, a nonzero carried slot not
  after the published slot, a carried shape and the carried interval `0 < lower ≤ price ≤ upper`
  (216, 200, 232); its fields are those bytes.
- `classify_cold`: a `Cold` answer has a valid header, status 1, a zero carried slot, no price
  (state 2), a zero freshness byte 108, a nonzero condition, `0 < since ≤` the published slot and a
  nonzero plan hash (262..294).
- `t2_never_fails`, `t2_iff`: `t2` never panics or fails, and holds exactly when `classify` answers
  `Degraded` with price state 2, the published slot (156) is the current slot and the published unix
  time (164, signed) is not after the current one.
- `t2_degraded`: when `t2` holds, the snapshot has a valid header, a carried shape and the carried
  interval `0 < lower ≤ price ≤ upper`.
- `carried_shape_interval`: on 512 bytes or more, an accepted carried shape has its interval
  `0 < lower ≤ price ≤ upper`.
- `classify_refusal_first`: with a valid header and status byte 104 nonzero, `classify` answers
  `Malformed(r)` exactly when `r` is the rule of the first check of `validate_degraded` that fails,
  in the Rust order (`Spec.OracleLiveness.checks`: the nine common checks, then those of the cold or
  of the degraded branch, each with its condition).
- `validate_degraded_accepts`, `validate_degraded_refusal`: on 512 bytes or more,
  `validate_degraded` never panics, an accepted answer is `Degraded` or `Cold`, and a refusal is the
  specification's refusal with the same rule.

## Margin account codec
[`Headline/MarginCodec.lean`](Headline/MarginCodec.lean), namespace `Headline.MarginCodec`; source
commit edba36ea; Rust `state::accounts`.
- `decode_encode`, `encode_decode`: when `encode` returns bytes, `decode` of a slice holding them
  returns the same margin; when `decode` returns a margin, `encode` of it returns the bytes that
  were decoded (every byte of the account is read or checked).
- `decode_accepts_iff`, `decode_fields`, `decode_refusal`: `decode` returns a margin exactly on
  bytes that pass `LayoutOk` and whose fields pass `validate`; that margin reads as the fields at
  the offsets of `layout`; every refusal is `InvalidAccountData`, or on bytes that pass `LayoutOk`
  the refusal of `validate` (`InvalidAccountData` or `ArithmeticOverflow`).
- `encode_returns_iff`, `encode_bytes`, `encode_refusal`: `encode` returns bytes exactly on the
  margins that `validate_intrinsic` accepts, those bytes are the layout of the margin, and a refusal
  of `encode` is a refusal of `validate_intrinsic` with the same code.
- `validate_accepts`, `validate_refusal`: what a margin that `validate_intrinsic` accepts satisfies
  (creator fee share at most 2,500 bps, pending settler reward at most the claims payable, a
  `Closed` margin holds nothing, the first-seeded and incident pairs set or unset together, the
  seed, allocated user atoms, backing and claims payable below `2^64` together and at most the
  recognized raw atoms); its refusals are `InvalidAccountData` or `ArithmeticOverflow`.
- `free_user_atoms`: when `free_user_atoms_total` returns `f`, the vault holds at least the
  recognized raw atoms and `f` plus the seed, allocated user atoms, backing and claims payable is
  exactly the recognized raw atoms.
- `encode_write_recognized`, `encode_write_revision`, `encode_write_status`: writing a value in
  place at bytes 176..184, 184..192 or 9 of the encoded bytes gives the layout of the same margin
  with that recognized raw atoms, revision or status, every other byte unchanged.

## Owner bucket codec
[`Headline/BucketCodec.lean`](Headline/BucketCodec.lean), namespace `Headline.BucketCodec`; source
commit edba36ea; Rust `state::accounts`.
- `decode_encode`, `encode_decode`, `decode_encode_trader`, `decode_encode_cross`: with the same
  role, `decode_with_role` reads back what `encode_with_role` writes, and `encode_with_role` of what
  `decode_with_role` returns gives back the bytes that were decoded; the same for `encode` with
  `decode` and `encode_cross` with `decode_cross`.
- `decode_other_role`, `decode_cross_refuses_trader`, `decode_refuses_cross`: the bytes written for
  one role are refused with `InvalidAccountData` by the decoder of any other role (byte 9 holds the
  role); a trader bucket is never read as a cross bucket, nor the other way.
- `decode_accepts_iff`, `decode_trader_accepts_iff`, `decode_cross_accepts_iff`, `decode_fields`,
  `decode_valid`, `decode_refusal`: `decode_with_role` returns a bucket exactly on a role 1 or 2 and
  bytes that pass `LayoutOk` for its magic (`decode`: the trader magic and role 1; `decode_cross`:
  the cross magic and role 2); the bucket reads as the fields at the offsets of `layout` and passes
  `Valid`; every refusal is `InvalidAccountData`.
- `encode_returns_iff`, `encode_bytes`, `encode_refusal`: `encode_with_role` returns bytes exactly
  on a bucket that passes `Valid` and a role 1 or 2, those bytes are the layout with the magic of
  the role, and every refusal is `InvalidAccountData`.
- `encode_write_revision`, `encode_write_free`, `encode_write_allocated`, `decode_of_layout`,
  `decode_written_revision`, `decode_written_free`, `decode_written_allocated`: writing the 8
  little-endian bytes of a value in place at bytes 1048..1056 (bucket revision), 184..192 (free
  atoms) or 192..200 (allocated atoms) of the encoded bytes gives the layout of the same bucket with
  that value, every other byte unchanged; for a value below `2^64`, `decode_with_role` with the same
  role reads those bytes as the same bucket with that value.
- `ring_read_write`: where the 400 bytes fit, `read_u64_array` at the offset where `write_u64_array`
  wrote a ring returns that ring.
- `read_u64_array_ok_iff`, `write_u64_array_ok_iff`, `read_u64_array_refusal`,
  `write_u64_array_refusal`: on every slice and offset, the reader returns a ring, and the writer
  `Ok`, exactly when the 400 bytes fit inside the slice; every refusal of either is
  `InvalidAccountData`, and the slice that the writer then returns holds the bytes of its
  `(length - offset) / 8` first cells at the offset, every other byte unchanged.

## Account bytes
[`Headline/AccountsWrite.lean`](Headline/AccountsWrite.lean), namespace `Headline.AccountsWrite`;
source commit d8a4d29f; Rust `state::accounts`.
- `write_u64_puts` (and `write_u16_puts`, `write_u32_puts`, `write_u128_puts`): `write_u64` never
  panics; it returns `Ok` when `off + 8` is at most the length of the output, and the little-endian
  value of the 8 bytes at `off` is then the value written, every other byte unchanged; otherwise it
  returns `InvalidAccountData` and the bytes are unchanged.
- `write_i64_puts` (and `write_i16_puts`, `write_i128_puts`): the same, the bytes read as a two's
  complement number; `write_bytes_puts`, `write_array32_puts`, `write_u8_puts`: the bytes at `off`
  are those written.
- `read_i16_write_i16`, `read_i64_write_i64`, `read_i128_write_i128`: a number written at an offset
  whose bytes are inside the output is read back at that offset; `read_u16_write_u16`,
  `read_u32_write_u32`, `read_u64_write_u64`, `read_u128_write_u128`, `read_array32_write_array32`,
  `read_bytes_write_bytes`: the same with the readers of `Interface/AccountsRead.lean`.
- `read_u192_write_u192`: the limbs of a `U192VNext` written by `write_u192` are those `read_u192`
  reads back; `write_u192_ok_iff`: `write_u192` returns `Ok` exactly when `off + 24` is at most the
  length of the output.
- `decode_header_encode_header`: on an output of at least 11 bytes, `encode_header` writes the
  magic, the layout version 1, the domain and the bump in bytes 0..11, keeps the others, and
  `decode_header` accepts the output with its length and the same magic; `encode_header_ok_iff`:
  `encode_header` returns `Ok` exactly when the output has at least 11 bytes.
- `encode_prefix_puts`: on an output of at least 120 bytes, `encode_prefix` writes the market, the
  incarnation (8 bytes, little-endian), the descriptor and its hash in bytes 16..120 and keeps the
  others; `encode_prefix_ok_iff`: it returns `Ok` exactly when the output has at least 120 bytes.
- `read_i16_checked`, `read_i64_checked`, `read_i128_checked`, `read_u192_checked`: each reader
  returns the value of its bytes when they are inside the input, and `InvalidAccountData` otherwise.
- `decode_header_iff`: `decode_header` returns `Ok` exactly when the input has the given length, its
  first 8 bytes are the magic and its byte 8 is 1; `require_zero_iff`: `require_zero` returns `Ok`
  exactly when `start ≤ end ≤ len` and the bytes from `start` to `end` are all zero;
  `u192_is_zero_iff`: `U192VNext::is_zero` answers `true` exactly when its three limbs are zero.
  Each refusal is `InvalidAccountData`.

## Oracle frontier
[`Headline/OracleFrontier.lean`](Headline/OracleFrontier.lean), namespace `Headline.OracleFrontier`;
source commit d8a4d29f; Rust `oracle::frontier`.
- `validate_f1_rules`, `validate_o1_rules`, `validate_witness_rules`: never panic (on 253, 430, 302
  bytes or more); answer the first failing rule of the code's order, else `Ok(())`.
- `validate_f1_accepts`, `validate_o1_accepts`, `validate_witness_accepts`: accepted exactly on
  their rules.
- `validate_f1_refuses`, `validate_o1_refuses`, `validate_witness_refuses`,
  `validate_frontier_refuses`: refused with a rule exactly when it is the first failing rule;
  `ruleStr_inj`: the 25 rule names are distinct.
- `validate_frontier_not_fresh_iff`: `not-fresh` exactly when the snapshot is not 512 bytes or byte
  104 is not 0.
- `validate_frontier_rules`, `validate_frontier_not_fresh`, `validate_frontier_accepts`: the rule
  chain of `validate_frontier` (freshness, then by source), the freshness refusal, and acceptance by
  source.
- `decode_f1_none`, `decode_o1_none`: when the decoders return no record.
- `f1_valid_decodes`, `reader_f1_decodes`: a validated F1 block (or one the reader dispatch accepts)
  decodes, with every guarantee above.
- `o1_valid_decodes`, `witness_index_lt_five`: a validated O1 block decodes, its mask is one of five
  bits, a witness index is below 5.
- `reader_block_ok_iff`, `deep_slots_ok_iff`, `has_f1_iff`, `kind_of_none`, `kind_of_some`: the
  dispatch tests and the kinds of a code, never panicking.
- `toR_ok_iff`, `ok_toR_iff`, `toR_err_iff`, `ok_toR_err_iff`: reading the answers.

## Oracle evidence records
[`Headline/OracleEvidence.lean`](Headline/OracleEvidence.lean), namespace `Headline.OracleEvidence`;
source commit d8a4d29f; Rust `oracle::evidence`.
- `evidence_refuses`, `evidence_stale_band`: on records of 80 bytes or more and snapshots of 472
  bytes or more, `evidence` never panics; each of its sixteen refusal conditions, stated plainly,
  gives `InvalidAccountData`, and a stale band after them gives `OrderStalePrice` (111).
- `evidence_accepted`, `evidence_accepts`: what an accepted record satisfies, condition by condition
  (counts, ages, the sampled, point and quiet windows and bands, the support), and that a record
  which passes the sixteen conditions and the stale band is accepted with its floor and its support.
- `snapshot_matches_cases`: `snapshot_matches` never panics on its domain and accepts exactly when
  none of its fourteen conditions holds; otherwise it refuses with `InvalidAccountData`.
- `dual_decision_accepted`, `membership_len_value`, `classic_converter_at_value`: the dual
  decision's answer (the record's point flag) and what it requires; the membership record length (4
  for a derived binding, otherwise 4 plus 65 per member); the converter block's start
  `1558 + 944 · n`, or its refusal.
- `classic_converter_leg_account`, `classic_converter_leg_price`, `classic_converter_leg_accepted`:
  the converter leg never panics; its `Account` and `Price` refusals with their conditions, and the
  fields of an accepted leg.
- `degraded_converter_no_snapshot`, `degraded_converter_refuses`, `degraded_converter_accepted`: the
  degraded converter never panics; its refusals (no snapshot, then the seventeen conditions) and the
  converter it returns.
- `contributor_ring_slot_short`, `contributor_ring_slot_row_refuses`,
  `contributor_ring_slot_mask_refuses`, `contributor_ring_slot_accepted`: on at most 10 rows whose
  rings lie inside the account, the ring slot never panics; the short snapshot, a contributing row's
  refusals, the mask refusals, and the bounds of an accepted answer.

## Maintenance check, binding, liability store and error codes
[`Headline/AccountingMod.lean`](Headline/AccountingMod.lean), namespace `Headline.AccountingMod`;
source commit d8a4d29f; Rust `accounting/mod.rs`.
- `maintenance_admitted`: `validate_maintenance_liquidation_vnext` answers `Ok` exactly when the
  decimals have a scale, the low price is not 0, the collateral value fits in `u64`, the equity fits
  in `i128`, the requirement fits in `u64`, and the equity is at most the requirement.
- `maintenance_answer`: an admitted check answers the equity (the collateral value rounded down plus
  the owner delta) and the requirement (the maintenance rate of the notional rounded up), with the
  equity at most the requirement and both roundings characterized.
- `maintenance_mono`: the rule never protects a weaker position: a liquidation admitted on a
  position stays admitted when its allocated atoms, its low price (not 0) or its owner delta are
  lower, or its notional or maintenance rate higher with a requirement that still fits in `u64`.
- `maintenance_invalid_decimals` (72), `maintenance_zero_price` (29), `maintenance_value_overflow`
  (12), `maintenance_equity_overflow` (12), `maintenance_requirement_overflow` (12),
  `maintenance_above` (108): each refusal with its condition.
- `binding_ok_iff`, `binding_refused`: the binding check accepts exactly the margin that names the
  four given fields; any other is refused with code 73.
- `store_writes`, `store_again`: the store writes the six live liability fields and keeps every
  other field; storing again changes nothing.
- `error_codes`: the codes of the eight error constructors.
- `ledger_admitted`: `validate_vault_ledger` answers `Ok` exactly when the vault holds at least the
  recognized raw atoms and the seed, allocated user, backing and payable claim atoms sum to at most
  `u64::MAX` and to at most the recognized raw atoms.
- `ledger_answer`: it then answers the market's free atoms; with those four they make up the
  recognized raw atoms.
- `ledger_vault_short` (74), `ledger_overflow` (12), `ledger_mismatch` (74): each refusal with its
  condition.

## Feed account reserved tail
[`Headline/FeedOiTail.lean`](Headline/FeedOiTail.lean), namespace `Headline.FeedOiTail`; source
commit d8a4d29f; Rust `state::feed_oi`.
- `ok_iff`: `reserved_tail_is_zero` never fails, and returns `true` exactly when bytes 24 to 39 of
  the reserved field are zero.
- `nonzero_false`: a nonzero byte at an index from 24 to 39 makes it return `false`.

## Episode record
[`Headline/EpisodeCodec.lean`](Headline/EpisodeCodec.lean), namespace `Headline.EpisodeCodec`;
source commit d8a4d29f; Rust `state::episode`.
- `decode_encode`: when `encode` accepts a record, `decode` of its bytes gives the record back.
- `encode_decode`: when `decode` accepts bytes, `encode` of the record gives the same bytes back.
- `encode_refuses`: `encode` refuses with `InvalidAccountData` exactly when the status is not 1, 2
  or 3, a flag bit outside the three flags is set, or an armed episode has a nonzero sealed slot,
  sealed timestamp or final nonce.
- `decode_refuses`: `decode` refuses with `InvalidAccountData` exactly when the bytes fail its
  checks (256 bytes, magic `vnepis01`, version 1, bytes 12..16 and 232..256 zero) or the fields fail
  the checks of `encode`; it never panics.
- `net_pnl_exact`: `net_pnl_quote_e6` never fails and returns the gross credit minus the loss minus
  the fee, exactly.

## Matcher prestate
[`Headline/MatcherCapture.lean`](Headline/MatcherCapture.lean), namespace `Headline.MatcherCapture`;
source commit d8a4d29f; Rust `state::matcher`.
- `capture_fields`: `capture` never fails and returns the market's position obligation count and the
  runtime's inventory skew, oracle premium, volatility EMA and represented funding revision,
  unchanged.
- `capture_depends_only`: two calls on accounts that agree on these five fields return the same
  prestate.

## Matcher market record
[`Headline/MarketCodec.lean`](Headline/MarketCodec.lean), namespace `Headline.MarketCodec`; source
commit d8a4d29f; Rust `state::matcher`.
- `encode_fields`: `encode` never fails, whatever the array it writes into, and returns the 576
  bytes of the record, each field at the offset `decode` reads it from.
- `encode_ignores_out`: `encode` does not depend on the previous content of the array.
- `decode_encode`: when the record passes `valid`, `decode` of the bytes `encode` writes gives the
  record back.
- `encode_decode`: when `decode` accepts bytes, `encode` of the record writes the same bytes.
- `decode_accepts`, `decode_fields`: what `decode` accepts, and the record it returns reads as the
  fields at their offsets.
- `decode_refuses_length` (40), `decode_refuses_discriminator` (41), `decode_refuses_version` (42),
  `decode_refuses_reserved` (43), `decode_refuses_close_phase` (43), `decode_refuses_consts` (42):
  each refusal of `decode`, its code and its condition, in the order of the Rust checks.

## Matcher runtime record
[`Headline/RuntimeCodec.lean`](Headline/RuntimeCodec.lean), namespace `Headline.RuntimeCodec`;
source commit d8a4d29f; Rust `state::matcher`.
- `encode_fields`, `encode_ignores_out`, `decode_encode`, `encode_decode`: as for the market record,
  with 512 bytes.
- `decode_accepts`, `decode_fields`, `decode_ranges`: what `decode` accepts; the record it returns
  reads as the fields at their offsets and passes the range checks.
- `decode_in_recovery`: a record returned with oracle status 4 has guard level 4 and a canonical
  recovery candidate.
- `decode_not_recovery`: a record returned with another oracle status has its recovery fields zero.
- `decode_refuses_length` (40), `decode_refuses_discriminator` (41), `decode_refuses_version` (42),
  `decode_refuses_reserved` (43), `decode_refuses_gap` (43), `decode_refuses_ranges` (43),
  `decode_refuses_recovery` (43): each refusal of `decode`, its code and its condition.

## Matcher position readers
[`Headline/MatcherPositionCodec.lean`](Headline/MatcherPositionCodec.lean), namespace
`Headline.MatcherPositionCodec`; source commit d8a4d29f; Rust `state::matcher`.
- `locator_accepts`, `locator_fields`: when the locator reader accepts, and that the locator it
  returns reads as the bytes at 304, 336, 368 and 376.
- `locator_refuses_length` (40), `locator_refuses_lifecycle` (43), `locator_refuses_shape` (43):
  each refusal and its condition.
- `locator_open`, `locator_closed`: with status 2 the locator returned has two nonzero, different
  keys; with another status it is zero.
- `locator_basic`: accepted data has a pending byte 0 or 1, at least 416 bytes, bytes 414..416 zero
  and byte 413 equal to the flags (pending, forced-close kind).
- `locator_not_pending`: not pending, the closed slot and closed timestamp are zero.
- `locator_pending`: pending, the status is 2 to 5, the open nonce is nonzero, a zero closed slot
  forces a zero closed timestamp, and a zero terminal nonce forces a zero closed slot.
- `locator_pending_open`, `locator_pending_closing`, `locator_pending_final`: pending with status 2,
  the final and terminal nonces, the closed slot and timestamp are zero; with status 3, the terminal
  nonce and the closed slot are nonzero and the final nonce is zero; with status 4 or 5, the final
  nonce is nonzero and a nonzero terminal nonce forces a nonzero closed slot.
- `decode_accepts`, `decode_fields`, `decode_checks`: what the position reader accepts, that the
  position it returns reads as the fields at their offsets, and the checks it passes.
- `decode_locator_accepts`: when the position reader accepts, the locator reader accepts the same
  data with the status returned.
- `decode_forced_kind`: the forced-close kind of an accepted position is 0, 1 or 2.
- `decode_refuses_length` (40), `decode_refuses_discriminator` (41), `decode_refuses_version` (42),
  `decode_refuses_reserved` (43), `decode_refuses_gap` (43), `decode_refuses_accrued` (43),
  `decode_refuses_status` (43), `decode_refuses_locator` (the locator reader's code),
  `decode_refuses_forced` (43): each refusal and its condition, in the order of the Rust checks.

## Live close
[`Headline/LiveClose.lean`](Headline/LiveClose.lean), namespace `Headline.LiveClose`; source commit
f1d121a7; Rust `accounting::close`.
- `close_returns`, `close_full_returns`: `plan_live_close` and `plan_live_close_full` return on
  every input: no panic, no failed arithmetic check.
- `close_accepted`, `close_full_accepted`: in an accepted close, the owner's claim plus the fee
  claim is the gross claim, the gross credit paid in atoms at the high price (rounded down), at most
  the backing after the debit; the claims payable rise by the gross claim; the sum of the margin's
  backing, the claims payable and the bucket's free atoms after the plan is that sum before plus the
  position's allocation; the allocated total drops by the allocation; the debit is at most the
  bucket's free atoms plus the allocation; the position is finalized at its next nonce, with no
  beneficiary reward.
- `close_profile`: a close whose solvency account, bucket or position names another market,
  incarnation, collateral descriptor or descriptor hash is refused with `CollateralProfileMismatch`
  (73).
- `close_sequence`: with the bindings in order, a close on a market not `Active`, `CloseOnly` or
  `SafetyOnly`, a solvency account not live or not `Inactive`, a bucket without exactly one open
  unsettled position or a position not at the expected final nonce is refused with
  `OperationSequenceMismatch` (75).

## Live decrease
[`Headline/LiveDecrease.lean`](Headline/LiveDecrease.lean), namespace `Headline.LiveDecrease`;
source commit f1d121a7; Rust `accounting::close`. On every input on which the position encoder
returns (`NOTES.md`, section 5, item 96):
- `decrease_returns`: `plan_live_decrease` returns: no panic, no failed arithmetic check.
- `decrease_accepted`: the slice takes `⌊allocated · reduce / |size|⌋` of the allocation, at most
  the allocation, and the position keeps the rest; the plan is that of `close_accepted` on the slice
  (owner's claim plus fee claim = gross claim; the sum of the backing, the claims payable and the
  free atoms gains exactly the slice's share).
- `decrease_invalid_argument`: once the position's shape passes, a reduction of 0 or of at least the
  whole size is refused with `InvalidArgument` (2^32).
- `decrease_encoder_refused`: a refusal of the encoder is the decrease's refusal, with its code.

## Terminal collect
[`Headline/TerminalCollect.lean`](Headline/TerminalCollect.lean), namespace
`Headline.TerminalCollect`; source commit f1d121a7; Rust `accounting::terminal`.
- `collect_returns`: `plan_terminal_collect_vnext` returns on every input.
- `collect_accepted`: an accepted collect pays nothing (claims payable unchanged, no reward); the
  gross credit is added to the terminal positive total; the backing gains the debited atoms and the
  bad debt the uncovered loss; the sum of the backing and the bucket's free atoms gains exactly the
  position's allocation; the allocated total drops by it; the debit is at most the bucket's free
  atoms plus the allocation; the position moves to its next terminal nonce.
- `collect_profile`: refused with `CollateralProfileMismatch` (73) on a binding that differs.
- `collect_sequence`: with the bindings in order, refused with `OperationSequenceMismatch` (75) on a
  market not `Settled`, a solvency account not `Terminal` and `Collecting` or with a terminal value
  already recorded, or a bucket without exactly one open unsettled position.

## Terminal finalize
[`Headline/TerminalFinalizePlan.lean`](Headline/TerminalFinalizePlan.lean), namespace
`Headline.TerminalFinalizePlan`; source commit f1d121a7; Rust `accounting::terminal`.
- `finalize_returns`: `plan_terminal_finalize_vnext` returns on every input (the `u128` product of
  the gross credit by `h` fits, `h` being at most 2^64).
- `finalize_accepted`: in an accepted finalize, `h ≤ 2^64`; the payable credit is
  `⌊gross · h / 2^64⌋`, at most the gross credit and equal to it without haircut; the claim and the
  fee claim are the payable credit and the fee in atoms at the terminal high price, rounded down;
  the owner's claim plus the fee claim is the claim, each credited to its ring; under a haircut the
  fee claim is 0; the claim is at most the margin's backing, leaves it for the claims payable, and
  the sum of the two is unchanged; the impairment plus the claim's counted quote value is the gross
  credit; the gross credit leaves the terminal positive total; no beneficiary reward; the position
  moves to its next final nonce.
- `finalize_profile`: a solvency account naming another market is refused with
  `CollateralProfileMismatch` (73).
- `finalize_sequence`: with the binding in order, each of the 24 conditions of its premise `hq` (the
  margin not settled, the solvency account not terminal or not ready, a terminal field out of
  range, the bucket or the position not empty) refuses with `OperationSequenceMismatch` (75).

## Live book test
[`Headline/EmptyLiveBook.lean`](Headline/EmptyLiveBook.lean), namespace `Headline.EmptyLiveBook`;
source commit 5b65de6c; Rust `accounting::solvency`, `empty_live_book`.
- `returns`: `empty_live_book` answers on every account.
- `true_iff`: it answers `true` exactly when the account has no funded loss allowance, no position
  obligation and the status Live.

## Comparison in limbs
[`Headline/PointValueCmp.lean`](Headline/PointValueCmp.lean), namespace `Headline.PointValueCmp`;
source commit 5b65de6c; Rust `accounting::solvency`, `point_value_cmp`.
- `exact`: `point_value_cmp` answers (no panic, no failed check), on every 128-bit base and 64-bit
  point, quote and bps, the comparison of `base · point · 10000` with `quote · bps · 2^64`, the two
  products taken as integers. The theorem states the returned value; it states nothing about the
  intermediate limbs or carries.
- `gt_iff`, `lt_iff`: it answers `Greater` exactly when `quote · bps · 2^64 < base · point · 10000`,
  `Less` exactly when `base · point · 10000 < quote · bps · 2^64`.

## Mimir price normalisation
[`Headline/RouteMimir.lean`](Headline/RouteMimir.lean), namespace `Headline.RouteMimir`; source
commit 5b65de6c; Rust `oracle::route`. With `num = price · 10^|e|` and `den = 2^64` for a negative
exponent `e`, `num = price` and `den = 2^64 · 10^e` otherwise:
- `extracted_exponent_refused`: `normalize_mimir_price_x64` refuses an exponent other than the
  expected one, or outside `[-18, 18]`, with `InvalidOraclePrice` (code 8), whatever the price.
- `extracted_floor_bounds`: an accepted mantissa `f` is the floor of the exact quotient:
  `f · den ≤ num < (f + 1) · den`.
- `extracted_ceil_bounds`: an accepted value `c` of `normalize_mimir_price_x64_ceil` is its ceiling:
  `num ≤ c · den < num + den`.
- `extracted_ceil_floor`: an accepted ceil is the accepted floor on the same inputs, or that floor
  plus one.
- `extracted_pow10_ok`, `extracted_pow10_overflow`: `pow10_u128 n` returns `10^n` for `n ≤ 38`, and
  is refused with `Overflow` (code 2) from `n = 39` on.
- Witnesses on concrete inputs, closed by evaluation (`extracted_floor_witness`: the price
  `5 · 2^64` at exponent 0 gives 5; `extracted_ceil_witness`: `5 · 2^64 + 1` gives the ceil 6;
  `extracted_exponent_witness`, `extracted_pow10_witness`), and negative controls on the
  specifications (`exponent_negative_control`: the exponents -18 and 18 are accepted;
  `floor_negative_control`, `ceil_negative_control`, `pow10_negative_control`).

## The helpers of `state/`
[`Headline/SolvencyHelpers.lean`](Headline/SolvencyHelpers.lean),
[`Headline/SolvencyDecoders.lean`](Headline/SolvencyDecoders.lean),
[`Headline/PositionHelpers.lean`](Headline/PositionHelpers.lean),
[`Headline/CrossHelpers.lean`](Headline/CrossHelpers.lean),
[`Headline/MatcherHelpers.lean`](Headline/MatcherHelpers.lean),
[`Headline/OrderHelpers.lean`](Headline/OrderHelpers.lean), namespaces `Headline.CrossHelpers`,
`Headline.MatcherHelpers`, `Headline.OrderHelpers`, `Headline.PositionHelpers`,
`Headline.SolvencyDecoders`, `Headline.SolvencyHelpers`; source commit 5b65de6c. Every helper
returns on every input (`helpers_return`, `decoders_return`); the seven solvency checks all answer
`true` exactly when the account passes `SolvencyOk` (`helpers_true_iff_solvencyOk`), the four
position checks exactly when it passes `PositionOk` (`helpers_true_iff_positionOk`), the five cross
checks all answer `false` exactly when the status check passes
(`helpers_false_iff_not_statusRefused`); the decoders refuse a short input (`secure_short`,
`capacity_short`, `loss_or_side_short`) and an unmarked `long_entry_max`
(`loss_or_side_unmarked_max`); `pending_invalid` in its four cases (`pending_invalid_no_pending`,
`pending_invalid_other_status`, `pending_invalid_short`, `pending_invalid_long`); the order checks
at the kind test are `encode`'s three checks (`helpers_at_kind`). Each hypothesis on an input has a
witness theorem (`*_witness`), and each specification a concrete input it refuses.

## The crowd premium
[`Headline/CrowdPremium.lean`](Headline/CrowdPremium.lean), namespace
`Headline.CrowdPremium`; source commit 5b65de6c; Rust `accounting::solvency`.

With `A` a lead (the own side's base less what the other side counts),
`value(A) = floor(A × point / 2^64)`, `H` the free lead, `z = max(0, value(A) − H)`,
`F = floor(B × field / 10,000)` and `D = divisor × max(F, 1)`. Every theorem on `AtIn`, `after` and
`premiumAt`, and every `extracted_at_*` theorem, holds for every shift below 128 and every nonzero
divisor; the entry point's use the shipped shift 0 (the other side counts in full:
`credit_shift_zero`) and divisor 2 (`D = 2 × max(F, 1)`: `width_divisor_two`, `topAt_shipped`). Each
property is stated on the specification and carried to the extraction (`extracted_*` on any model
that refines the specification, and a theorem on the extraction,
proven with it).

- **No premium.** On the exempt paths (`premium_exempt`; `extracted_exempt`, whatever the closure);
  on an early return, without calling the closure (`premiumAt_early`, `early_zero`;
  `extracted_at_early`); when the lead does not grow (`after_no_growth`; `extracted_at_no_growth`);
  when the lead after is worth at most `H` (`after_within_free`; `extracted_at_within_free`); on a
  plateau of `floor(z² / D)` (`after_plateau`).
- **The formula.** Every premium charged is `floor(z1² / D) − floor(z0² / D)` and the base returned
  is the closure's (`after_ok`, `cost_eq`, `premiumAt_ok`; `extracted_at_formula`); the extraction's
  answer reads as `after` of the closure's answer.
- **The closure, with no hypothesis.** A closure call that fails makes the premium fail with the
  same error; one that does not return makes it not return (`extracted_at_closure_fails`,
  `extracted_closure_fails`).
- **The early returns are sound.** When the trade adds at most `notional` of value to its side
  (`value(own after − own) ≤ notional`, the certificate `certified` stands for), each early return
  (the zero certificate and the second certificate) answers what the full computation would: premium
  0 (`early_sound`, from `early_bound`: `V0 + notional < H`, one atom of rounding included).
- **Monotone.** The premium grows with the base after on the leading side (`cost_mono`,
  `after_mono`, `premiumAt_mono`); a larger base after is refused whenever a smaller one is
  (`after_error_mono`); on the extraction, both (`extracted_at_mono`).
- **Refusal, exactly.** `after` refuses with 36 (`ExecutionBoundsExceeded`) exactly when the lead
  and its excess grow and `z1 ≥ 2^55` or the premium is `2^64` or more, and never otherwise
  (`after_error`; `extracted_at_refused`); `premiumAt` refuses exactly with the closure's error or a
  refusal of `after` (`premiumAt_error`).
- **Telescoping.** A chained sequence of fills at a fixed `D` (each starts at the excess the
  previous one ended at) pays the sum of `floor(z_k² / D) − floor(z_(k−1)² / D)` (`payAll_chain`);
  when the excess only grows it is `floor(z_end² / D) − floor(z_start² / D)`, the premium of one
  fill from `z_start` to `z_end`, and in any order it is at least that (`chainCost_rising`,
  `chainCost_ge`, `fills_telescope`); one fill's premium differs from the exact area
  `(z_end² − z_start²) / D` by less than one atom, in either direction:
  `D × C < z_end² − z_start² + D` and `z_end² − z_start² < D × (C + 1)` (`stepCost_area`). So a
  split never pays less than the single fill, and pays exactly the same when the lead only grows. On
  the extraction: landed calls of `crowd_premium_quote_e6_at` (`Landed`: arguments, closure, its
  answer, the function's `Ok (p, b)`) chained at `D`; a landed call of the entry point is one at 0
  and 2.

## The crowd premium with the program's closure
[`Headline/CrowdPremiumClosure.lean`](Headline/CrowdPremiumClosure.lean),
[`Headline/CrowdPremiumBooked.lean`](Headline/CrowdPremiumBooked.lean),
[`Headline/CrowdPremiumBound.lean`](Headline/CrowdPremiumBound.lean),
[`Headline/CrowdPremiumChain.lean`](Headline/CrowdPremiumChain.lean),
[`Headline/CrowdPremiumConservation.lean`](Headline/CrowdPremiumConservation.lean),
[`Headline/CrowdPremiumPosition.lean`](Headline/CrowdPremiumPosition.lean),
[`Headline/CrowdPremiumRounding.lean`](Headline/CrowdPremiumRounding.lean), and the witnesses
and negative controls of [`Headline/CrowdPremiumExamples.lean`](Headline/CrowdPremiumExamples.lean);
each namespace is `Headline.` and the file's name; source commit 5b65de6c; Rust
`accounting::solvency` and the wrapper's closure `own_after`, on its hand model (`NOTES.md`,
section "The crowd premium with the program's closure").

With the notation of the group "The crowd premium". The theorems are on the specifications
unless an entry names a model of the extraction.

- **The booked base.** An Open books `own + floor(notional × 2^64 / point)`, an Increase
  `own − floor(|sz| × 2^64 / entry) + floor((|sz| + notional) × 2^64 / merged)` (`ownAfter_open_ok`,
  `ownAfter_increase_ok`); the premium is the specification's at that base (on a hand-written model
  of the closure).
- **Any closure.** The premium is the bind over the closure's call (`premium_bind`,
  `premium_at_bind`).
- **Early returns.** When the call's `certified` is the wrapper's `!increase || buy` for the
  closure's captures, the notional and the point are the captures', the point is below `2^64`, the
  field is below 10,000 bps and the closure answers `oa` at the own side's base, an early return
  answers `(0, 0)` and the full computation at `oa` charges 0 too (`early_sound_certified`).
- **The live liability.** The own side's base of the candidate after the trade is the premium's base
  (`premium_open_chain`, `premium_increase_chain`; on any model of the live liability
  `premium_open_chain_answer`, `premium_increase_chain_answer`; hypothesis: long floor base at most
  the gross floor base).
- **One debit, conservation.** `Moves` between the fee calls with `S + C` and with `S`
  (`poolFee_premium`, `openWithFee_premium`, `increaseWithFee_premium`, and the same on the
  extraction); conservation of free atoms, backing and claims.
- **The position.** Called with the merged entry price that `increase_entry_price` returns on the
  position's size and entry price, the added size, their sum, the price and the side, as the
  wrapper's closure calls it, `candidate_increase_position_at` answers the specification at 0, as
  the call at 0 does (`increase_at_merged_answer`, on any model of `Interface.IncreaseAt` with the
  three `U256` operations exact; witness `increaseAt_merged_witness`).
- **Rounding.** Less than one atom from the exact area (`cost_area`); free while `z1² < D`
  (`first_atoms_free`); an Open within the previous rule's free part pays 0.

## colada-shared
[`Shared/Headline/Hashes.lean`](Shared/Headline/Hashes.lean),
[`Shared/Headline/HashesPreimage.lean`](Shared/Headline/HashesPreimage.lean),
[`Shared/Headline/TerminalProof.lean`](Shared/Headline/TerminalProof.lean),
[`Shared/Headline/RetirementProof.lean`](Shared/Headline/RetirementProof.lean); each namespace is
`Shared.Headline.` and the file's name; source commit edba36ea, whose `programs/shared/src` is the
same git tree as at 5b65de6c; Rust crate `colada-shared`, `hashes`, `terminal_proof`,
`retirement_proof`. `NOTES.md`, section 6, gives what these statements rest on.
- `inputs_eq_of_preimage_eq` (`HashesPreimage`): `feed_policy_hash`'s parts with the same
  concatenated bytes, computed with generations of the same length, come from the same five inputs;
  `preimage_eq_of_generation_split`: without the length premise, a generation byte moved into the
  configuration gives the same preimage.
- `inputs_eq_or_collision` (`HashesPreimage`): two equal results come from the same five inputs, or
  the digest gives the same 32 bytes for two different concatenated parts; no hypothesis on the
  digest.
- `binds` (`Hashes`): on a digest that gives different bytes for different concatenated parts, two
  equal results come from the same parts. `not_injective_of_total` (`HashesPreimage`): no digest
  of 32 bytes that returns on every input has that property, so `binds` states nothing about the
  program.
- `ok_bytes` (`TerminalProof`): when `validate_lifecycle` accepts, the market's byte 9 is 4; the
  runtime's bytes 9, 360, 361, 362 and 363 are 2, 6, 3, 0 or 2, and 3; the view's bytes 9 and 226
  are 4 and 3; the obligations are zero. `ok_iff`: it accepts exactly when its specification holds.
  `err_code`: a refusal has code 75 for the wrapper and 60 for the matcher.
- `flat_total` (`RetirementProof`): on any data, `flat` returns a value; `flat_iff`: `true` exactly
  when its specification holds (`flat_true_iff` of `Shared/Props/RetirementProof.lean` lists its 30
  tests); `flat_lengths`: the accounts then have 256, 768, 656, 240, 176, 96 and 96 bytes;
  `flat_pool_slots`: the pool bytes `392 + 24 k` to `399 + 24 k`, `k < 8`, are 0; `flat_marker`:
  with the marker `D2Q6S001` at solvency bytes 600 to 607, the solvency bytes 608 to 631 are 0.
- `zero_iff` (`RetirementProof`): `zero(data, start, end)` is `true` exactly when
  `start ≤ end ≤ data.len()` and the bytes `data[start..end]` are 0.
