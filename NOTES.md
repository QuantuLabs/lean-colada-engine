# Notes

Statements and limits that the census of `COVERAGE.md` does not carry: the limits not stated in a
census row, the crowd premium with the wrapper's closure, the statements outside a length or
no-overflow premise, the rounding properties of the specifications, and the details behind
`TRUST.md`: the tools, the shared models of Rust `core`, the hand models and copies of the source,
the choices in the `Interface/` statements, and the crate `colada-shared`. Each section names the
source commit its statements were proven at (commits of the Colada program repository). Numbered
items keep the numbers that other files cite, so a list skips numbers.

## What is not covered

The limits that hold for every statement are those of `TRUST.md` (what the proofs rely on, and
what is out of scope), and a census row's own limit is stated in its row of `COVERAGE.md`. The
list below gives every other limit, once.

### Answers of other functions taken as hypotheses, and opaque encoders

- `Interface/CloseExit.lean`, `Interface/CloseoutCap.lean` and `Interface/PoolFee.lean` take the
  answers of the fill and of the conversions as hypotheses; `Interface/ConvertCallers.lean`
  restates them without (section 5, item 48).
- `Interface/ExpireRewards.lean`, `Interface/SettlerExpiry.lean`, `Interface/Incident.lean` and
  `Interface/BucketApply.lean` assume that the margin encoder returns on every margin (the first
  also that `atoms_debit_ceil_wide` returns), and `Interface/BucketApply.lean` takes the ring
  applier's answers as hypotheses; `Interface/ExpireExact.lean`, `Interface/MarginEncoder.lean`
  and `Interface/BucketRing.lean` restate them without (section 5, items 53 to 55).
- `Interface/RouteRest.lean` takes the answers of `caps::overlap` and `caps::sampled_floor_usdc` as
  hypotheses, and four theorems of `Headline/RouteRest.lean` assume that they return;
  `Interface/RouteRestCaps.lean` composes them with the two callees' statements (section 5, items
  85 to 91).
- The solvency encoder `MarketSolvencyVNext::encode` is kept opaque in six functions of section 5,
  item 49: the accrual and the entry assume that it returns on the account, the acceptance on the
  account and on the candidate; the refresh and the freezes hold whatever it returns. Items 57 to 59
  restate the first three with the encoder translated; `Headline/SolvencyCodec.lean` states on the
  codec's own extraction, not composed with the six, that it returns on every account.
- The position encoder `PositionVNext::encode` is kept opaque in the extractions of
  `terminal_finalize_economic_position`, `candidate_decrease_position`,
  `apply_live_decrease_position_plan` and `candidate_increase_position`: their statements read its
  answer. Section 5, item 56, restates the first with the encoder translated, and
  `Headline/PositionCodec.lean` states on the codec's own extraction that it returns on every
  position.
- The position encoder in `plan_live_decrease` at f1d121a7: kept opaque and assumed to return on
  the resized position (section 5, item 96); a second extraction with the encoder translated
  states the decrease with no hypothesis on it (section 5, item 101).
- The other account encoders kept opaque in the functions of section 5, item 49, and the bytes the
  two `cross` account encoders return in the extraction of `cross` at d8a4d29f.
- When the calls of `Interface/Codec.lean`, `Interface/Cross.lean` and `Interface/PoolFee.lean`
  fail, and the bytes of the accounts they return: those files leave the account types abstract and
  describe a call that succeeds (section 5, item 5).
- The ring plans that the bucket appliers receive come from the five planners, and
  `Interface/BucketRing.lean` takes them as given; a plan whose issue index is outside the ring
  makes the applier stop at the write of the issue cell (section 5, item 162). At f1d121a7 the five
  planners are proven (section 5, item 93); a planner and the appliers are not stated together.
- The wrapper's arguments of the five planners (vault atoms, prices, funding index, decimals, issue
  slot, expected nonce, closed pool, the candidate of `plan_live_close`): the statements hold for
  every value of them. In `plan_terminal_finalize_vnext` the planner checks the binding of the
  solvency account only; the wrapper checks those of the bucket and of the position before the call
  (`terminal_finalize_plan_from_accounts`, `validate_bucket_account`,
  `PositionVNext::validate_account`).

### Forms of the source and hand models

- The four `num::u256` limb loops and the two loops of `accounting::ring` as the program writes
  them at d8a4d29f: the statements are about the index forms of section 4, items 6 and 7, which the
  program holds at f1d121a7 (section 5, item 93).
- The forms of section 4, item 9, of `MarketSolvencyVNext::validate_intrinsic`,
  `PositionVNext::validate_intrinsic` and `MarketSolvencyVNext::decode` at d8a4d29f: their agreement
  with the bodies of that commit is read and tested side by side by a Rust test. At 5b65de6c the two
  validators are translated and their hand models are proven equal to them (section 4, item 8).
- `route::activation_depth_quote_e6` as the program writes it: `Interface/RouteActivation.lean` is
  proven on a form of the source (section 4).
- The five planners of `accounting::{close, terminal}` are proven at the program source f1d121a7,
  on the forms the program holds there; their bodies at d8a4d29f are compared with those forms by
  the program repository's tests (section 5, item 93).
- The form of `plan_live_close` with the override `match` inline: proven equal to the program's
  form at f1d121a7 on a copy of the source with that one edit (section 5, item 100); the program
  does not hold it there.
- The program's closure `own_after` (the wrapper's `open_crowd_premium`): the engine's statements
  hold for every closure and every flag; the program's closure is stated on a hand-written model
  (section 4, item 28; section 5, items 105, 145 to 151). Its translation at 5b65de6c answers the
  closure's specification and is proven equal to the model on every input, but is not passed to
  the premium's extraction: its `FnOnce` instance and `open_crowd_premium` do not typecheck, since
  the translated closure returns its captured `&mut` state, which the instance and the premium's
  declared type do not carry. The flag `certified = !increase || buy` is read from the wrapper's
  source, and what the wrapper passes as the merged entry price is not stated.

### Inputs and results not stated

- `Headline.OracleFeedDepth.feed_depth_short`, `feed_depth_config_missing` and
  `feed_depth_lower_missing` assume answers `Ok` of `classic_live_depth` that the program never
  gives (`Headline.OracleFeedDepthDomain.config_inside_of_answer`, `lower_inside_of_answer`): they
  state nothing about it; the census row of `feed_depth_usd` cites its statement on every account.
- That the callers of `t1` pass at least 140 bytes; on shorter data `t1` panics, as its census
  row states.
- What the callers pass: `div_limbs` is stated for every divisor; for a divisor up to `2^64` and
  a starting remainder below it, its limbs are the quotient and its last remainder the remainder
  (`Headline.OracleCapsSampled.divLimbs_fold_div`), in particular at the divisors `10^d`, `d ≤ 18`,
  and the remainder 0 that `sampled_floor_usdc` passes (`divLimbsAt_pow_ten`); the caller's own
  result is the statement its census row cites, not derived from these. The callers of the 30
  helpers of `state/`
  at 5b65de6c are not proven again from the helpers' statements; their own statements are those
  the census lists for them.

### Outside the engine's statements

- The wrapper code around the two net functions (`open_finalize`, `collateral_vnext.rs`:3326-3352
  at d8a4d29f): `Spec/WrapperNetGate.lean` is a hand specification of it (a floor of 10,000 bps or
  more skips the test, a floor of 0 reads as 500 bps, an open is refused when both functions answer
  false), composed with the extracted functions in `Headline/WrapperNetGate.lean`; no theorem says
  that the wrapper follows it. It takes the aggregates before the trade as inputs and reads the
  backing of both calls as one value; `gate65` keeps the test of 65ad1449.
- Read from the wrapper's source, not stated: that it passes `S + C` as the pool cost and refuses
  past `u64` (:3601-3603), refuses an order fill with a premium (:3598-3600), passes the premium to
  the session authorization (:2585), checks the backing without the premium (:3337-3345), passes
  the flag `!increase || buy` (:3408), uses the point price as the execution price when no secure
  step applies (:3253-3278, :4152-4160), and reads the position at bytes 160 and 168. That no
  instruction pays the premium out is a statement on the whole program, not made here (section 5,
  item 149).
- The chaining of the premium with the live liability assumes that the account's long floor base
  is at most its gross floor base, and that the premium and the candidates read the account alike;
  that the program keeps the first is not proven here. On the extraction of the candidates the
  premium is its specification: the premium's extraction and the live liability's are not loaded
  together (section 5, item 150).
- The previous rule's acceptance of an Open is taken as the inequality
  `A1 × p × 10,000 ≤ B × h × 2^64`, read from that rule's text (`premium_accepted_free`).
- Telescoping is stated over landed calls chained at a fixed width `D` (each starts at the excess
  the previous one ended at): the chaining is its premise; that the program's successive Opens meet
  it is not stated.
- The fee statements of the crowd premium hold on the extraction from f1d121a7; the text at
  5b65de6c is the same byte for byte, and the translator was not run on it.
- That no function other than `step_side` changes the side aggregates of a market, and that they
  start at zero, so that the bound of `Headline/SolvStep.lean` holds for the market's actual open
  longs.
- Any statement about the solvency of the whole system or about the value of funds.
- The envelope decoder of the matcher and the field check of the wrapper's collateral descriptor:
  extracted at 14ee7551 and elaborated (seven and two functions declared `opaque` without a model,
  and one `: Bool` annotation on a local of the field check), with no statement proven about them.
- The specifications of `effective_total_spread_bps`, `inventory_widening_bps` and
  `concentration_caps_admissible` (`Spec/Quote.lean`, `Spec/Policy.lean`) and their properties:
  these functions exist at 8f7606dd and not at c28dc4d3 and after.
- In `colada-shared` (section 6): every function other than `hashes::feed_policy_hash`,
  `terminal_proof::validate_lifecycle`, `retirement_proof::flat` and its helper
  `retirement_proof::zero`.

### Readings and library definitions taken as given

- The readings through which the helper and decoder statements of the 30 helpers of `state/` at
  5b65de6c see the extracted records (fields of the solvency and position accounts, the cross
  allocation and order records, the four decoded parts; section 5, items 119 and 120) are
  definitions of this repository: that they read each field at its place is checked by inspection
  and, for the decoders, by injectivity, not against a second independent reading.
- The library functions that the chains reach are modelled by hand (section 5, item 113), and the
  Aeneas library's own definitions of the Rust `core` items they reach (slice indexing,
  `from_le_bytes`, array equality, `?` on `Result`, `Default` and `PartialEq` for scalars) are part
  of the translator's library (section 2).

## The crowd premium with the program's closure, at 5b65de6c

The wrapper's `open_crowd_premium` (`programs/colada-wrapper/src/instructions/collateral_vnext.rs`
:3385) prices an Open or an Increase with `crowd_premium_quote_e6` and passes it a closure
`own_after` (:3408-3426) that books the trade into the own side's base and sets the merged entry
price of an Increase. The closure is a hand model written from that text (section 4, item 28). The
model reads `increase_entry_price` through `RealSpec.IncreaseAt.entryPrice`; the extraction of
`increase_entry_price` answers that specification on every input in another Lean environment, since
the two extractions declare the same root instance and are not loaded together. Section 5, items
145 to 151, says what each theorem of the group "The crowd premium with the program's closure" of
`THEOREMS.md` is stated on; the limits are in "What is not covered".

Rounding (`cost_area`, `first_atoms_free`) is stated on the specifications. An Open within the
previous rule's free part pays 0 on every path of the premium, with the extraction and the hand
model of the closure; an Open of 10 USDC on the witness's market fails that rule and pays a premium
that is not 0 (`premium_refused_today_pays`): its evaluation succeeds with the premium 940,900,000
(`premium_refused_today_pays_ok`).

## Functions on a length or no-overflow premise, stated on every input, at 5b65de6c

The functions of the table below, whose statement holds on a length or no-overflow premise, are also
stated outside it, with one theorem for every input: outside the premise the translated function
stops, with the failure named. A total specification (`Spec/Stop.lean`) answers a value or the way
the Rust function stops (an overflow of a checked arithmetic operation, an index at or past the end
of a slice or an array, a range index outside a slice), and agrees with the existing specification
inside the premise; `Interface/Stop.lean` reads an extracted function against it (a value as the
answer's value, the translation's failure for a stop). That the translation fails this way at these
operations is proven from the bodies of the translator's library. The total specifications take the
largest `usize` as a parameter; the statements on the extractions take the translation's
`Usize.max`, whose width (`System.Platform.numBits`, 32 or 64) the translation leaves to the
platform; a point that fixes the width says so. Each `Stops` structure states the outside of the
premise, each `…_total` theorem joins it to the existing `Refines`, and each total specification
comes with inputs, closed by evaluation, on which it stops where the existing one answers a value.
The release profile checks integer overflow (`overflow-checks = true`), so the translation's
overflow stop is the Rust panic. In the table, "= release" marks an extraction whose text of the
functions is that of 5b65de6c.

| Functions | Statement on every input | Extraction | Outside the premise |
|---|---|---|---|
| `secure_reference_step`, `secure_breaker_allows_open` | `Interface/SecureStepTotal.lean` | 006d4f53 | `THEOREMS.md`, group "Secure reference"; a reference that the solvency decoder accepts or its encoder writes is inside the four premises, and the step keeps it so at the wrapper's rate 200 (`Interface/SecureReferenceBound.lean`, `decoded_in_domain`) |
| `pnl::funded_signed_floor` | `Interface/FundedSignedFloorTotal.lean` | 006d4f53 | with a negative sign, stops when `quotient + remainder` passes `u128::MAX` or equals `2^127`; otherwise the quotient (with the remainder added and negated for a negative sign) read as an `i128` by an `as` cast; its caller `funded_net_and_capped` passes quotients with `quotient + 1 < 2^127` (`callers_in_domain`) |
| `exposure::read_beta_limit_raw`, `beta_limit_quote_e6` | `Interface/ExposureReadTotal.lean` | d8a4d29f | stop at the first byte read past the end of a slice that ends at or before `offset + 2` |
| `state::episode::read_array` | `Interface/EpisodeReadTotal.lean` | d8a4d29f | overflow when `offset + 32` passes `usize::MAX` |
| `state::matcher::put`, `put_u16` to `put_u128` | `Interface/MatcherPutTotal.lean` | 8f7606dd | `put`: overflow when `offset + value.len()` passes `usize::MAX`, range index past the output; otherwise the value's bytes at the offset, every other byte kept; the writers write their little-endian bytes through `put`, with the same stops |
| `terminal_proof::validate_lifecycle` (`colada-shared`) | `Shared/Interface/TerminalProofTotal.lean` | edba36ea | section 6, item 2 |
| `oracle::evidence`: `membership_len`, `dual_decision`, `evidence`, `snapshot_matches`, `layout`, `contributor_ring_slot`, `classic_live_depth` | `Interface/OracleEvidenceTotal.lean` | 88c321dd (= release) | `arrayOutOfBounds` for a byte read past the end of a record, a snapshot or an account, and for a row index of 10 or more; `panic` for a ring past the end of the account; `integerOverflow` when a row start or end passes `usize::MAX`; a record or snapshot too short for a `u64` field is refused with `InvalidInstructionData`; an account that `layout` accepts with at most 10 rows has at most 30,835 bytes (`layout_ok_length_le`); the instance reads `usize::MAX` as `2^64 − 1` |
| `oracle::liveness`: `u16_at`, `u64_at`, `i64_at`, `u128_at`, `zero` | `Interface/LivenessTotal.lean` | 8f7606dd (= release) | inside the slice as `Interface/Liveness.lean`; outside it `u16_at` stops with `arrayOutOfBounds`, the other three readers with `integerOverflow` when the end of the range passes `usize::MAX` and `panic` past the end of the slice, `zero` with `panic` when `a..b` is not a range inside the slice |
| `oracle::composite`: `Layout::row`, `Layout::ring_at`, `a32`, `u16a`, `u64a`, `u128a`, `membership_len`, `facts` | `Interface/OracleCompositeTotal.lean` | 88c321dd (= release) | `row` and `ring_at`: overflow when the offset is above `usize::MAX`; the readers: overflow at `at + n`, before the read; `membership_len` stops at byte 15 on fewer than 16 bytes, and `facts` on an account shorter than the bytes it reads |
| `oracle::frontier`: `u16a`, `u32a`, `u64a`, `validate_f1`, `validate_o1`, `validate_witness` | `Interface/OracleFrontierTotal.lean`, `Interface/OracleFrontierWitnessTotal.lean` | 88c321dd (= release) | `u16a`, `u32a`: the first index past the end; `u64a`: overflow when `at + 8` is above `usize::MAX`, then `d[at..at + 8]` past the end; `validate_f1` below 253 bytes, `validate_o1` below 430 and `validate_witness` below 302 follow their rules in order, each read past the end stopping |
| `oracle::admission::zero`, `canonical_ticker` | `Interface/OracleAdmitTotal.lean` | 8f7606dd (= release) | `zero`: overflow at `offset + len`; `canonical_ticker` on fewer than 325 bytes stops at `data[12..16]` under 16 bytes, answers `false` for kinds 0 and 2 and above, and for kind 1 stops at byte 313 up to 313 bytes, then at the first range past the end, or answers `false` |
| the ring plan writer and the three bucket appliers | `Interface/RingPlanTotal.lean`, `Interface/RingDecreaseTotal.lean` | 5b65de6c | stop at the write of the issue cell when a plan is enabled with an issue index of 50 or more; the decrease applier first refuses with `InvalidArgument` a reduction of 0 or one that covers the size (section 5, item 162) |
| `U256::bit` | `Interface/U256Total.lean` | 8f7606dd (= release) | stops from index 256, at the read of the limb `i / 64` |
| `crowd_premium_quote_e6_at` | `Interface/CrowdPremiumTotal.lean` | 5b65de6c | overflow at `other >> shift` from a credit shift of 128, where the shift is read; division by zero at `u64::MAX / divisor` for a width divisor of 0, where the width is computed; elsewhere as at shift 0 and as `premiumAt`; `crowd_premium_quote_e6` passes the shift 0 and the divisor 2 (section 5, item 163) |

`validate_degraded` and `carried_shape` (`oracle/liveness.rs:128`, `:87`) are stated in
`Interface/` on slices of 512 bytes or more; their census rows cite the statement on every slice:
on a shorter one, each stops at the first read past its end. Both are private functions, each
called once: `classify` (`:167`) calls `validate_degraded` only on a slice that `header_valid`
accepted, which has 512 bytes, and `validate_degraded` calls `carried_shape` on its own slice.

## Rounding properties of the specifications

Proven on the specifications, in `Props/`, `ColadaEngine/Proofs/` and, for the secure step at
006d4f53, `Spec/SecureCandidateM.lean`. The equality of a specification to its extracted function
is stated in `Interface/` for the secure step, the 38 `quote` functions and six `pnl` functions at
006d4f53 (`SecureStep`, `Quote`, `Policy`, `QuoteExecution`, `Pnl`) and for the `funding` and
`margin` functions (`Funding`, `Margin`), and not for the others.

- `spreadAmount_exact` (`Props/QuoteProps.lean`): for a `u64` price and up to 100 %
  (`bps ≤ 10^4`), the spread amount is `⌊price · bps / 10^4⌋`.
- `quoteExecution_bounds` (`Props/QuoteExecProps.lean`): the mark is in `[1, u64::MAX]`, the total
  spread is in `[base, max(base, maxTotal)]`, a buyer's execution price is at least the mark and a
  seller's at most the mark.
- The two above are properties of the specifications of 8f7606dd (`Spec/Quote.lean`):
  `apply_spread` and `quote_execution_parent_v1` changed at c28dc4d3. At d8a4d29f their properties
  are the theorems of `Headline/Quote.lean` (`apply_spread_buyer`, `apply_spread_seller`,
  `total_spread_bounds`).
- `marginRequirementCeil_ceiling` (`ColadaEngine/Proofs/Margin.lean`): a returned margin
  requirement `r` covers the margin owed, `r · 10,000 ≥ notional · rate`, and one atom less would
  not cover it.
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
- `checkpoint_path_vs_one` (`Headline/Pool.lean`): over `k ≥ 1` LP fee checkpoints of fixed
  shares, one checkpoint over the whole advance credits the sum of the successive credits plus
  `⌊Σ ((s · dᵢ) mod 2^64) / 2^64⌋`, between 0 and `k − 1` atoms, with the condition of success of
  each (the one checkpoint can refuse where the successive ones succeed, never the reverse).
- `divLimbs_fold_div` (`Headline/OracleCapsSampled.lean`): for a divisor in `(0, 2^64]` and a
  starting remainder `rem` below it, `div_limbs` returns the base-`2^64` digits of the quotient of
  `rem · 2^320` plus the value of its five limbs, and carries out the remainder; above `2^64` its
  limbs are not the quotient (`divLimbsAt_above_two_pow_64`).

# Details of the trust statement

The sections below give, item by item, the points that `TRUST.md` summarises. A statement of
sections 3 to 5 holds for `colada-engine` at the program candidate d8a4d29f unless its item names
another commit: section 5, items 93 to 101 hold at the program source f1d121a7 (engine tree
7da52968), and items 102 to 163 at the release commit 5b65de6c or at the commit they name. Section
4, item 23, gives how the census rows rest on extractions of earlier texts.

### 1. Two layers

`TRUST.md`, sections 1 and 2, gives what is public, what is kept with the extraction and what each
check covers. Files of extractions in which Aeneas left a `sorry` are kept as records; no module
that a counted function relies on imports them.

### 2. Tools

Lean, Mathlib, the Aeneas library, Charon and Aeneas and the semantics they render are listed in
`TRUST.md`, sections 3 and 4. The points below are those `TRUST.md` refers to.

- **The Aeneas library models of Rust primitives**: checked arithmetic, casts, `clamp`,
  `Option::ok_or`, `?`, `map_err`, `to_le_bytes` and `from_le_bytes`, `copy_from_slice` (the
  source when the lengths agree, a panic otherwise), range indexing and its write-back. One known
  difference: the library's `checked_rem` returns `Some` for `MIN % -1`, where Rust returns
  `None`; its one use, in `div_i128_floor`, comes after `checked_div` on the same operands, which
  returns `None` for `MIN / -1`.

- **The post-processing** of the generated Lean: it qualifies `read_discriminant`; renames the
  parameters that shadow a declared name (`error` to `error1`, `secure` to `secure1`); gives the
  Rust type `Bool` to a `let b ← if …` whose value is later negated, which Lean would elaborate as
  a `Prop`; when two `FnOnce` implementations of function items get the same Lean name (Aeneas
  prints "Name clash detected"), renames each after its function, read from its doc comment, at
  its definition and at each use site (three extractions at 65ad1449); removes from two generated
  `Iterator` instances a field that the library structure lacks (section 4, item 15); and sends
  the calls of `Option::ok_or` and `?` on a mutable borrow, and the generated names of the
  iteration over `IterMut`, to the shared models of section 3.

- **Re-indented decoders.** The extracted decoders of the matcher market and runtime records of
  `state::matcher` at d8a4d29f (`Interface/MarketCodec.lean`, `Interface/RuntimeCodec.lean`) are
  re-indented before Lean reads them: past column 68 Aeneas puts every token on its own line at
  column 68, which Lean's layout-sensitive parser reads with the wrong nesting, and a script prints
  the same tokens again with 2 columns per nesting level. The text with all white space removed is
  the same before and after, and every line-start token that the original has below column 60
  keeps its column. Trusted: that the re-indented text is read with the nesting Aeneas printed.
- **One Charon option for one extraction.** The extraction of `normalize_mimir_price_x64`,
  `normalize_mimir_price_x64_ceil` and `pow10_u128` at 5b65de6c adds `--inline-anon-consts`, which
  places the constant Rust promotes for the exponent range of route.rs:39 at its use, as a local
  value. Charon's documentation states that this is unsound for a promoted constant used with a
  `'static` lifetime; the constant's only use is the `&self` of `RangeInclusive::contains` within
  the function, read from the Rust. The option removes exactly that constant and its initializer;
  every other global and function of the LLBC is unchanged. `RangeInclusive::new` is the Aeneas
  library's definition, and its model of `panic_const_neg_overflow` is not used.

- **One Cargo feature for one extraction.** The four conversions to `ProgramError` are compiled
  only with the feature `solana`; their extraction is of the engine with that feature (section 5,
  item 83).

### 3. Hand models of library functions

Aeneas does not translate Rust's `core` library. A call to a `core` function that its Lean library
does not define is extracted without a body, and each extraction supplied one, written by hand from
the Rust standard library documentation. The extractions call 77 distinct such functions: 75 that
the Aeneas library does not define, and 2 that it defines but that the extractions call on a
mutable borrow, where a backward function is needed (`Option<&mut T>::ok_or`, and `?` on
`Result<&mut T, E>`). `Shared/RustCore` holds one model for 75 of them; each model has:

- a theorem that characterises it for every input: the result in terms of integers for the integer
  functions, one equation per constructor or a closed form for the others;
- a comparison with the Rust standard library (`TRUST.md`, section 5): `tests/rustcore/vectors.tsv`
  for the integer functions, `tests/rustcore/vectors_adt.tsv` for the models that take closures or
  instances (fixed closures, `u64` elements); each function is called on edge inputs (0, 1, the
  extremes, powers of two, the failure boundaries, every constructor) and on 200 inputs of a fixed
  linear congruential generator (every input when they are finite and few); no call differs;
- next to the extractions, one theorem per extraction stating that its own copy of the function
  equals the shared model: 573 copies, the sum of the last column of the table below.

`TRUST.md`, section 5, says what the proofs rely on for these models. A row of the census whose
chain reaches a hand-written body only through these copies carries the mark "core models". The
two models with a backward function answer as the library function, and give back through the
borrow the value the option or the result holds, otherwise the option or the result unchanged.

#### Shared models of Rust `core`

Each model is in `Shared/RustCore/`, named in the namespace `RustCore` after the path Aeneas gives
the function (for example `RustCore.core.option.Option.and_then`); its characterisation theorems
are the model's name followed by the suffix shown (`search_val`, `search_answers`,
`search_fail`, `search_div`, `scanUntil_answers`, `scanUntil_fail`, `scanUntil_div`,
`scanUntil_pred`, `items_slice` and `back_slice` are theorems on their own). "Vector
lines" counts the lines of the function's scenario in the vector files; functions that share a
scenario share the count (of the 218 lines of `?` on `Option`, the `none` lines call
`from_residual`).

| Rust function | Characterisation | Vector lines | Copies proven equal |
|---|---|---:|---:|
| `Ord for [T; N]`, `cmp` | `_val` | 929 | 1 of 1 |
| `IntoIterator for [T; N]`, `into_iter` | `_eq` | 792 | 3 of 3 |
| `From<u64> for i128` | `_val` | 391 | 18 of 18 |
| `TryFrom<i128> for i16` | `_val` | 959 | 4 of 4 |
| `From<u16> for i64` | `_val` | 247 | 2 of 2 |
| `TryFrom<i128> for i64` | `_val` | 959 | 6 of 6 |
| `TryFrom<u128> for i64` | `_val`, `_eq_match` | 583 | 2 of 2 |
| `TryFrom<u64> for i64` | `_val`, `_eq_match` | 391 | 6 of 6 |
| `Into::into` as a closure, `call_once` | `_eq` | 207 | 3 of 3 |
| `PartialEq for (U, T)`, `eq` | `_val` | 281 | 7 of 7 |
| `PartialEq for (U, T)`, `ne` | `_val` | 281 | 7 of 7 |
| `Default for (U, T)` | `_val` | 1 | no copy with a body |
| `PartialEq<[U; N]> for &[T]`, `eq` | `_eq` | 448 | 3 of 3 |
| `PartialEq<[U; N]> for [T]`, `eq` | `_val` | 448 | 18 of 18 |
| `PartialEq<[U; N]> for [T]`, `ne` | `_val` | 448 | 11 of 11 |
| `PartialEq for (V, U, T)`, `ne` | `_val` | 264 | no copy with a body |
| `Ord for (W, V, U, T)`, `cmp` | `_val`, `_eq_alt` | 456 | 2 of 2 |
| `TryFrom<i128> for u128` | `_val` | 959 | 1 of 1 |
| `TryFrom<u128> for u16` | `_val` | 583 | 1 of 1 |
| `TryFrom<u64> for u16` | `_val` | 391 | 1 of 1 |
| `TryFrom<i64> for u32` | `_val`, `_eq_dite` | 575 | 5 of 5 |
| `TryFrom<i128> for u64` | `_val`, `_eq_dite` | 959 | 17 of 17 |
| `TryFrom<u128> for u64` | `_val` | 583 | 18 of 18 |
| `array::IntoIter::next` | `_nil`, `_cons` | 264 | 3 of 3 |
| `bool::then_some` | `_true`, `_false` | 216 | 3 of 3 |
| `PartialEq for Ordering`, `eq` | `_val` | 9 | 6 of 6 |
| `Iterator::all` (default method) | `_none`, `_some_true`, `_some_false` | 264 | 4 of 4 |
| `Iterator::any` (default method) | `_none`, `_some_true`, `_some_false` | 264 | 5 of 5 |
| `i128::abs_diff` | `_val` | 321 | 3 of 3 |
| `i128::checked_div_euclid` | `_val` | 321 | 6 of 6 |
| `i128::checked_neg` | `_val` | 959 | 6 of 6 |
| `i128::checked_rem_euclid` | `_val` | 321 | 6 of 6 |
| `i128::checked_shl` | `_val` | 387 | 9 of 9 |
| `i128::unsigned_abs` | `_val` | 959 | 4 of 4 |
| `i32::unsigned_abs` | `_val` | 383 | 1 of 1 |
| `i64::saturating_abs` | `_val` | 575 | 7 of 7 |
| `i64::signum` | `_val` | 575 | 4 of 4 |
| `i64::unsigned_abs` | `_val` | 575 | 22 of 22 |
| `u128::abs_diff` | `_val` | 300 | 2 of 2 |
| `u128::checked_shl` | `_val` | 370 | 2 of 2 |
| `u128::pow` | `_val` | 330 | 5 of 5 |
| `u128::saturating_mul` | `_val`, `_eq_min` | 300 | 9 of 9 |
| `u16::saturating_mul` | `_val` | 300 | 2 of 2 |
| `u64::abs_diff` | `_val` | 300 | 6 of 6 |
| `u64::checked_pow` | `_val` | 356 | 1 of 1 |
| `u64::checked_shl` | `_val`, `_eq_shift` | 370 | 5 of 5 |
| `u64::count_ones` | `_val` | 391 | 3 of 3 |
| `u8::is_ascii_digit` | `_val` | 256 | 1 of 1 |
| `u8::is_ascii_uppercase` | `_val` | 256 | 1 of 1 |
| `RangeInclusive::contains` | `_val` | 488 | 45 of 45 |
| `Clone for Option<T>` | `_none`, `_some` | 218 | 11 of 11 |
| `PartialEq for Option<T>`, `eq` | `_none_none` … `_none_some` (4), `_eq_alt` | 281 | 30 of 30 |
| `?` on `Option`, `from_residual` | `_eq` | 218 | 4 of 4 |
| `?` on `Option`, `branch` | `_some`, `_none` | 218 | 4 of 4 |
| `Option::and_then` | `_none`, `_some` | 218 | 30 of 30 |
| `Option::as_mut` | `_eq` | 436 | 4 of 4 |
| `Option::filter` | `_none`, `_some`, `_some_ok` | 218 | 2 of 2 |
| `Option::is_none_or` | `_none`, `_some` | 218 | 7 of 7 |
| `Option::map_or` | `_none`, `_some` | 436 | 5 of 5 |
| `Option::ok_or_else` | `_some`, `_none` | 218 | 54 of 54 |
| `Option::or_else` | `_some`, `_none` | 218 | 3 of 3 |
| `Option::transpose` | `_none`, `_ok`, `_err` | 235 | 3 of 3 |
| `Option::copied` | `_eq` | 218 | 13 of 13 |
| `Result::and_then` | `_ok`, `_err` | 234 | 2 of 2 |
| `Result::is_err` | `_ok`, `_err` | 234 | 5 of 5 |
| `Result::is_ok_and` | `_ok`, `_err` | 234 | 2 of 2 |
| `Result::map_or` | `_ok`, `_err` | 468 | 3 of 3 |
| `Result::ok` | `_ok`, `_err` | 234 | 18 of 18 |
| `Result::or` | `_ok`, `_err` | 456 | 3 of 3 |
| `Result::unwrap_or_else` | `_ok`, `_err` | 234 | 1 of 1 |
| `slice::Iter::all` | `_answers`, `_fail`, `_div`, `_pred`, `_val` | 541 | 22 of 22 |
| `slice::Iter::any` | `_answers`, `_fail`, `_div`, `_pred`, `_val` | 541 | 4 of 4 |
| `slice::Iter::rposition` | `_answers`, `_fail`, `_div`, `_pred`, `_val`, `search_val` | 541 | 4 of 4 |
| `Option<&mut T>::ok_or` (`okOrBack`) | `_some`, `_none` | 218 | 16 of 16 |
| `?` on `Result<&mut T, E>`, `branch` (`branchBack`) | `_ok`, `_err` | 234 | 16 of 16 |

The `TryFrom` models between integer types (the rows `TryFrom<…>` above) give the value on success
and that the conversion fails; the error value of the standard library of `rustc` 1.98.0, which
says which bound was passed (`PosOverflow` or `NegOverflow`), is not rendered, in the models or in
the vectors, and the engine at 5b65de6c does not use it: each of its 49 integer `try_from` calls
outside test code discards it, 40 through `map_err(|_| …)`, 5 through `unwrap_or`, 2 through
`matches!` on `Ok`, one through `.ok()` and one through `is_ok_and`.

For `all`, `any` and `rposition` of the slice iterator and `all` of `IterMut`, the `_answers`,
`_fail` and `_div` statements give the result for every closure, the answer and the iterator
returned, from the closure's answers along the elements it is called on; `_pred` is the case of a
closure that keeps no state. The `rposition` statements take the slice iterator's own `next` and
`next_back` as the instances, as every extraction passes them. The vectors compare the answer (the
Boolean, or the index for `rposition`) and, for `IterMut::all`, the number of elements left
(`tests/rustcore/CompareAdt.lean`, `tests/rustcore/CompareIterMut.lean`).

What stays opaque:

- 2 `core` functions have no model: `Debug for (U, T)`, `fmt`, and `Iterator::rposition` (default
  method). Every copy of them in the extractions is opaque; no statement uses them. Some extractions
  also declare the default method `Iterator::all` with no body, and never call it.
- The other declarations of `core` functions in the extraction files are `opaque` copies of
  functions that have a model here or of the two above, and are not changed; one extraction file
  outside the compiled libraries declares an `Iterator::rposition` of a slice iterator as an
  `axiom`, and no module that a counted function relies on imports it.

`Shared/RustCore/IterMut.lean` holds four more models, for iteration over mutable borrows, that the
Aeneas library lacks: it models `<IterMut<'a, T> as Iterator>::next` with a backward function, but
its record of the `Iterator` trait, its `Iterator::enumerate` and its `<Enumerate<I> as
Iterator>::next` have none, so the loop `for (index, value) in out.iter_mut().enumerate()` of
`read_u64_array` does not typecheck against it. The extraction of 5b65de6c calls these models by
name (the generated names are renamed to them; there is no copy to prove equal):

- `IteratorMut` (record): the `Iterator` trait for an iterator of mutable borrows (`next`,
  `enumerate`, `all`); 4,394 vectors.
- `IteratorMut.enumerate.trait_default`: `Iterator::enumerate` (provided method), `_eq`; 2,197
  vectors.
- `IteratorEnumerateMut.next`: `<Enumerate<I> as Iterator>::next` with its backward function,
  `next_none`, `next_some`, `next_fail`, `next_inner_fail`, `next_inner_div` (`back_apply` is the
  record-update identity of the backward function these return); 2,197 vectors.
- `core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all`:
  `<IterMut<'a, T> as Iterator>::all`, `all_answers`, `all_fail`, `all_div`, `all_pred`, `all_val`
  (with `allScan_answers`, `allScan_fail`, `allScan_div`, `allScan_pred`, `allScan_val`); 2,197
  vectors.

The vectors of `tests/rustcore/gen_itermut.rs` are `k` calls of `next` on `iter_mut().enumerate()`
with a write through each yielded borrow, and `k` calls of `next` then `all`, on every slice over
`{0, 1, 2, u64::MAX}` up to length 3, edge values and 200 generated slices. The limit of the model
of `all` is in `TRUST.md`, section 5; the loop of `read_u64_array` uses `next` and `enumerate`
only.

### 4. Hand models of Rust code that Aeneas did not translate faithfully

A "form" is a copy of the source with one construct written another way, which Aeneas translates.
Unless an item says that the form is the program's own text or is proven equal to it, its
agreement with the program's text is read from the two texts and, where said, tested.

**1.** The promoted constant `-18..=18` of `normalize_mimir_price_x64` (`oracle/route.rs:39`):
Aeneas stops on `wrap.-` on `i32`. At 5b65de6c the three functions of that extraction are proven
on an extraction taken with `--inline-anon-consts` (section 2), which Aeneas translates; no
counted row uses a hand model of the range.

**2.** `caps::overlap` (`oracle/caps.rs:89`): Aeneas stops with an internal error on its closure;
kept opaque at 8f7606dd and modelled from the Rust body (section 5, item 47).

**3.** `caps::sampled_floor_usdc` (`oracle/caps.rs:55`): Aeneas translates the loop over
`wide.iter_mut().rev()` without the write `*limb = (v / divisor) as u64`; kept opaque at 8f7606dd
and modelled from the Rust body.

**4.**, **5.** At c28dc4d3, `convert::atoms_debit_ceil_wide` (`convert.rs:142`) and
`convert::atoms_payout_floor_wide` (`convert.rs:151`) call the `U256` division, which Aeneas
refuses; kept opaque and modelled from the Rust body. No theorem unfolds the models 2 to 5: the
theorems that use these functions hold whatever they return. Later extractions translate them
(item 17; section 5, item 48).

**6.** The four limb loops of `num::u256` over `iter_mut().enumerate()` (`checked_add`,
`checked_sub`, `checked_mul_u64`, `num/u256.rs:35`, `:49`, `:69`, and the one-bit shift of the
remainder in `div_rem_bounded`, `:100`): at d8a4d29f the Lean that Aeneas generates for them does
not typecheck against the Aeneas library. The extractions that reach them (the `U256` operations,
the live liability, the conversions of section 5, item 48, the two callers of the Open fee and the
11 functions of `accounting/mod.rs`) are taken from a copy on which each loop is written
`for index in 0..4` over the same array, with the same body on `out[index]`. The `Interface/` files
`U256Ops`, `LiveLiability`, `ConvertWide`, `ConvertCallers`, `OpenFee` and `AccountingMod` are
proven on this form, which the program holds at f1d121a7 (section 5, item 93).

Eleven engine functions are Lean `opaque` constants, with no body and no model, in extractions at
65ad1449 and d8a4d29f; the statements that call them hold whatever they return, or on every input on
which they return ("What is not covered"). Later extractions translate them:
`secure::checked_secure_fill` (in `degraded_close_price`, 65ad1449), `convert::quote_e6_floor_wide`,
`atoms_debit_ceil_wide` and `atoms_payout_floor_wide` (in five `liquidation` functions): section 5,
item 48; `ring::checked_bucket_claim_total` and `ring::apply_trader_ring_plan` (in
`accounting::ring` taken whole, 65ad1449, and the bucket appliers): item 7; the two `cross`
encoders: `Interface/CrossMEnc.lean`; `MarketMarginVNext::encode` (five `liquidation` functions, the
appliers): section 5, items 53 to 55; `PositionVNext::encode`
(`terminal_finalize_economic_position`): item 56; `MarketSolvencyVNext::encode`
(`solvency_encodes_to`, the live check): items 57 to 59.

**7.** The two loops of `accounting::ring` that Aeneas does not translate at d8a4d29f: in
`checked_bucket_claim_total` (`ring.rs:4`) the `iter.chain(..).try_fold(..)` over the owner ring
then the fee ring, and in `apply_trader_ring_plan` (`ring.rs:179`) the `iter_mut.enumerate` loop.
The extraction of section 5, item 52, is taken from a copy in which the first is two index loops
that add the owner cells, then the fee cells, with `checked_add` and leave through an overflow
flag (the form of `plan_trader_ring` and `advance_trader_ring` since 3131d3ec), and the second an
index loop that clears the cells whose bit of the clear mask is set. `Interface/RingClaim.lean` is
proven on this form; at f1d121a7 the program holds these loops in that form (section 5, item 93).

**8.** `PositionVNext::validate_intrinsic` (`state/accounts.rs:948`) and
`MarketSolvencyVNext::validate_intrinsic` (`:721`): with their bodies, Aeneas passes its 2.5 GB
memory cap at d8a4d29f. Both are kept opaque in the extractions of the encoders and decoders and
modelled from the Rust bodies: `Ok` exactly when the checks of the body pass,
`Err(InvalidAccountData)` otherwise; none of their checks can panic. The statements of section 5,
items 56 to 59, read `validate_intrinsic` through these models. Both models are proven equal, on
every input, to the extracted validators (of the forms of item 9 at d8a4d29f, of the program's text
at 5b65de6c: section 5, item 125), and the census rows that use them rest on that equality.

**9.** `MarketSolvencyVNext::validate_intrinsic`, `PositionVNext::validate_intrinsic` and
`MarketSolvencyVNext::decode` at d8a4d29f: the translators do not take their bodies under the
2.5 GB cap (Aeneas on each validation; Charon on the decoder, whose code duplication copies the
rest of the function after each byte test of its three matches on 8-byte markers). They are taken
from a copy on which consecutive checks of each validation are grouped into Boolean functions
called in the order of the Rust, and each match on an 8-byte marker of the decoder becomes
`if marker == CONST` tests in the order of the arms. Each of the three is proven to return what its
model returns on every input, and `Interface/SolvencyCodec.lean`, `Interface/PositionCodec.lean`
and `Interface/AccountChecks.lean` are instantiated with that extraction (section 5, item 62). A
Rust test runs the forms next to the original bodies.

**10.** `CrossAllocationVNext::encode` (`state/cross.rs:129`) and `OrderIntentVNext::encode`
(`state/orders.rs:209`), with their decoders: extracted from the program commit 14ee7551, whose
source moves the five status checks of the first and the three late checks of the second, word for
word, into private `#[inline]` functions returning `bool`, called at the same place of the same
chain. These functions read fields of `self` only, so each condition keeps its value; the
branch's differential tests run each original body as a test-only reference.

**11.** `OrderIntentVNext::decode` (`state/orders.rs:314`): Aeneas prints its 37 nested reads past
column 68, one token per line, which Lean does not parse. The printed definition is re-indented,
whitespace only; the proof shows the definition Lean reads equal, by `rfl`, to a copy written read
by read in the order of the Rust.

**12.** `PositionAuthorizationLocatorVNext::decode` (`state/matcher.rs:547`) and
`PositionVNext::decode` (`:588`), which calls it: extracted from 14ee7551, whose source writes the
two last groups of the lifecycle condition (matcher.rs:553-561) as free `#[inline]` functions on the
values already read (`closed_without_pending`, `pending_invalid`). Each check is evaluated on the
same values in the same order, and `||` and `&&` stop at the same operand; a differential test of
the program repository runs the original body as a reference.

**13.** `oracle::stored::raw_slot` (`oracle/stored.rs:99`): on `u64a(snapshot, if
matches!(snapshot.get(107), Some(1 | 5 | 6 | 7)) { 140 } else { 116 })` Aeneas stops with an
internal error. The extraction is taken from a copy that first computes
`let spot = snapshot.len > 107 && matches!(snapshot[107], 1 | 5 | 6 | 7);`, which returns the same
value on every snapshot. `Interface/OracleStored.lean` is proven on this form for `raw_slot`; at
88c321dd it is the program's text (item 25).

**14.** `oracle::composite::layout`, `identity` and `classify_degraded` (`oracle/composite.rs:43`,
`:173`, `:98`): Aeneas refuses the three bodies ("Arrow types are not supported yet" on
`ok_or_else(bad)`; "Could not match the contexts" at `matches!(data[319], 0 | 2)` inside a match
guard). The extraction is taken from a copy on which the four `ok_or_else(bad)` are written
`ok_or_else(|| bad)` and the `matches!` is `(data[319] == 0 || data[319] == 2)`.
`Interface/OracleComposite.lean` is proven on this form for these functions and
`conversion_feed_id`; at 88c321dd it is the program's text (item 25).

**15.** The generated `Iterator` instance of `core::array::iter::IntoIter` has a field `any` that
the library structure `core.iter.traits.iterator.Iterator` lacks, and Lean refuses it; that one
field is removed, as for `all` on `IterMut`. `classify_degraded` calls the default method
`Iterator::any` with the instance explicitly, and its model uses `next` only.

**17.** Forms of `oracle::caps`, `oracle::admission` and `oracle::route` at d8a4d29f. Aeneas does
not translate the program's text of `caps::sampled_floor_usdc` (`oracle/caps.rs:55`),
`caps::overlap` (`:89`), `admission::feed_depth_usd` (`oracle/admission.rs:60`, an early return
inside a loop) and `route::generation` (`oracle/route.rs:243`, `ok_or_else(invalid)`). Their
extractions are taken from a copy on which the limb loops of `sampled_floor_usdc` run over index
ranges and its division loop is a new function `div_limbs`; the closure `real` of `overlap` is four
index loops over the legs that skip the `POINT` legs, in the same order; the row loop of
`feed_depth_usd` moves into `feed_depth_rows` and `feed_depth_row`; and `ok_or_else(bad)`,
`ok_or_else(invalid)` are written with closures. Each form evaluates the same expressions in the
same order. `Interface/OracleCapsSampled.lean`, `Interface/OracleFeedDepth.lean` and
`Interface/RouteGeneration.lean` are proven on these forms. At 88c321dd they are the program's text
(item 25), and at 5b65de6c `div_limbs`, `feed_depth_rows` and `feed_depth_row` are functions of the
program with their own census rows.

**18.** The ring reader `read_u64_array` (`state/accounts.rs:1329` at 5b65de6c; `:1268` at
d8a4d29f). At d8a4d29f the Lean that Aeneas generates for its loop over
`out.iter_mut().enumerate()` does not typecheck against the Aeneas library, and its body was a
hand model of the loop, written from the Rust body: one step per index from 0 to 49; at each step
`InvalidAccountData` when `index * 8` or `offset + index * 8` overflows `usize`, the refusal of
`read_u64` returned at once, otherwise the value read stored at the index; after the 50 steps, `Ok`
of the array. At 5b65de6c the loop is translated against the models of
`Shared/RustCore/IterMut.lean` (section 3), and the translated `read_u64_array` is proven to return
what the hand model returns on every slice and offset; `Interface/BucketCodec.lean` holds on the
translated functions through that equality.

**19.** `oracle::frontier::validate_f1` (`oracle/frontier.rs:83`): Aeneas refuses the body (the
loop over the kind codes returns early). The copy sets a flag in the loop and runs
`need(kind_ok, "kind-code")?;` right after it; nothing in the loop body can fail, so both return
`Err("kind-code")` on the same snapshots and the same answer otherwise.

**20.** `oracle::frontier::decode_f1` (`oracle/frontier.rs:65`): the Lean generated for the loop
over `kinds.iter_mut.zip(nib).take(s[185] as usize)` does not typecheck against the Aeneas library.
The copy writes an index loop over `0..min(s[185], 5)`: `kinds` and `nib` have 5 entries, so both
write the same entries in the same order and return `None` at the same first code without a kind.
`Interface/OracleFrontier.lean` is proven on this copy for `validate_f1` and `decode_f1`.

**21.** `oracle::evidence` (program candidate edba36ea, engine tree d8a4d29f): on the unchanged
source Charon's output for the 12 functions passes the 2.5 GB cap, and Aeneas refuses the bodies
of `dual_descriptor`, `layout`, `contributor_ring_slot` and `classic_live_depth`. The extraction is
taken from a copy with seven forms: the `matches!` of `dual_descriptor` moved, text unchanged, into
a function `dual_shape`; the refusal conditions of `evidence`, `snapshot_matches` and
`degraded_converter` written as one `if <term> { return Err(..); }` per top-level `||` term, in
order; the bodies of the loops of `layout`, `contributor_ring_slot` and `classic_live_depth` moved,
text unchanged, into functions (`layout_row`, `layout_module`, `classic_live_depth_row`, …), each
loop stopping at the first `Err` of a row; and `ok_or_else(bad)` written `ok_or_else(|| bad)`.
`Interface/OracleEvidence.lean`, with `RefinesLayout` and `RefinesLiveDepth`, is proven on this
form; at 88c321dd it is the program's text (item 25).

**23.** The census rows at 5b65de6c whose proofs were written on extractions of earlier texts
(f1d121a7, 14ee7551, edba36ea) rest on the release text as follows. Charon and Aeneas translate the
program's source at the release with the commands of the extraction the row was proven on, and the
same post-processing (section 2). Where the generated Lean equals the proven one, the theorems hold
on the release text by that comparison. Where the text differs, each function of the release's
extraction is proven equal by the kernel to the one proven (`rfl` with all definitions unfolded),
and the theorems are rewritten onto it. In both cases the type declarations, and in some layers the
library models, are compared as text. The hand models these chains reach are those of section 3
and items 8 and 9, and the opaque encoders of "What is not covered".

**25.** The program candidate 88c321dd (engine tree ffea2dba) is edba36ea with the forms of items
13, 14, 17, 19, 20 and 21 written into `programs/engine/src/oracle/`, each earlier body kept as a
test-only reference. The seven extractions are taken again from its source with the same commands,
and the proofs run again on them, with one new lemma, `flag_eq`, for `layout_row`, which tests the
member flags with the loop `flag_above_one` (evidence.rs:349). For these functions the forms are the
program's own text at 88c321dd.

**28.** The closure `own_after` of the wrapper's `open_crowd_premium`
(`programs/colada-wrapper/src/instructions/collateral_vnext.rs:3408-3426`, release commit 5b65de6c)
is written by hand, from the Rust text, in the types of the premium's extraction. It calls the
extracted `q64_ratio_floor` and the extracted conversion of `ColadaError` into `EngineError`;
`increase_entry_price` is read through its specification `RealSpec.IncreaseAt.entryPrice`, and
`i64::unsigned_abs` is the model of section 3. Taken as given: the account borrow and the two
reads at bytes 160 and 168 are an input `read` (`none` when the borrow fails or the account holds
fewer than 176 bytes), and `map.position.unwrap` succeeds; the assignment `merged_entry = merged` is
the separate function `merged`. The closure translated from the release source, with the eight
declarations it calls outside it given definitions, answers the closure's specification on every
input and gives the hand model's answer (section 5, item 146); its `FnOnce` instance and
`open_crowd_premium` do not typecheck ("What is not covered").

### 5. Choices in the `Interface/` statements

The module description of each `Interface/` file states how it reads the extracted types and
errors. The items below give the conventions common to the files and the choices a statement
carries: a premise, a domain, a reading taken as given. "The instance" is the proof, kept with the
extraction (`TRUST.md`, section 1), that sets the fields of a `Model` to the extracted functions
and proves its `Refines`.

**1.** `Model` lists the extracted functions with the signatures Aeneas gives them; `Refines (m :
Model)` is a `Prop` structure of statements about them. A headline theorem about an extracted call
holds for every `m` with `Refines m`.

**2.** `Interface.Refines code x f s` says that the extracted call `x` returns (no panic, no failed
arithmetic check, termination) and that its Rust `Result`, with `Ok v` read as `f v` and `Err e`
read as `code e`, equals the specification's answer `s`.

**3.** Errors: a `Model` whose functions return errors carries an abstract error type `E` and a
map `code : E → Nat`. With the extraction, `E` is the engine's `error::EngineError`, and `code`
sends `Custom c` to `c` and the five other variants to `2^32 + k`: `InvalidArgument` (k = 0),
`InvalidInstructionData` (1), `InvalidAccountData` (2), `ArithmeticOverflow` (3),
`UninitializedAccount` (4). This encoding belongs to this repository and gives distinct errors
distinct codes; it is not the Solana runtime's encoding. The instances check on the extraction
each `ColadaError` code a statement uses.

**4.** Copied reading definitions: `bytes`, `lane`, `laneCond`, `lanesFrom`, `market`, `inc`,
`marketCond` and `marketsFrom` (`Interface/Session.lean`), `leValue` and `leNum`
(`Interface/Bytes.lean`), `tickerChar` and `tickerOk` (`Interface/OracleAdmit.lean`), `magic`,
`headerOk` and `t1Rule` (`Interface/Liveness.lean`), `isOpen`, `isCloseFull` and `tri`
(`Interface/QuoteExecution.lean`), and the exit-timeout `rule` (`Spec/ExitTimeout.lean`) are copies
of definitions the proofs with the extraction use; the instance proves each copy equal to its
original, so a statement here means what is proven there.

**5.** Abstract account types: `Interface/Codec.lean`, `Interface/Cross.lean` and
`Interface/PoolFee.lean` leave the account structures abstract, read through field projections
that the instance sets to the Rust struct fields. Their statements describe a call that succeeds:
they say nothing about when it fails, nor about the encoded bytes.

**6.** Panics stated as such: on data shorter than 140 bytes, `t1` is stated to return
`fail .panic` (`Interface/Liveness.lean`, `Headline/Readers.lean`), as the extraction does.

**12.** At 006d4f53: `Headline/SolvStep.lean` states the bound of `long_entry_max` for a list of
open longs given as an argument, not for the positions a market holds. `Interface/SecureStep.lean`
states the steps from a reference price at most `P_MAX_Q32` (for `secure_reference_step_at`, at a
rate below `2^55`) and the breakers for a reference price below `2^114`; the section "Functions on a
length or no-overflow premise" gives the other inputs.

**14.** `Interface/Pnl.lean` (006d4f53) states `funded_signed_floor` when its quotient plus one is
below `2^127`; both calls from `funded_net_and_capped` have a quotient below `2^109`.

**44.**, **45.**, **46.** The state, matcher and account byte helpers at 8f7606dd
(`Interface/StateBytes.lean`, `Interface/MatcherBytes.lean`, `Interface/AccountsBytes.lean`) are
stated inside their bounds: a writer with its bytes inside the output, a reader with the end of
its bytes inside the input or a `usize`, `header` and `zero` on the inputs they accept, `header`
of the matcher for a length of at least 9; an enum decoder by the bytes it accepts.

**47.** Route functions at 8f7606dd: `Interface/RouteCap.lean`, `Interface/RouteMimir.lean` and
`Interface/RouteRest.lean` are separate, since their extractions each define an instance of the
same name. In the last, `caps::overlap` and `caps::sampled_floor_usdc` are opaque: the model carries
them as functions (the instance gives their hand models, section 4, items 2 and 3), and the
statements take their answers as hypotheses; item 88 composes them.

**48.** The nine `convert` functions through `U256`, `secure::secure_fill` and
`secure::checked_secure_fill` at d8a4d29f are proven on one extraction from the copy of section 4,
item 6, against `Spec/ConvertWideM.lean` and `Spec/SecureFillM.lean`. In it, four callers call the
conversions and the fill: `Interface/ConvertCallers.lean` restates the statements of
`Interface/CloseExit.lean`, `Interface/CloseoutCap.lean` and `Interface/PoolFee.lean` without the
hypotheses on their answers.

**49.** The nine accounting functions at d8a4d29f (`candidate_decrease_position`,
`apply_live_decrease_position_plan`, `candidate_increase_position`,
`candidate_funding_accrual_vnext`, `candidate_enter_terminal_observation_only_vnext`,
`candidate_refresh_closeout_capacity_vnext`, the two freezes and
`candidate_accept_joint_observation_secure_vnext`). Opaque in their extractions:
`PositionVNext::encode` in the decrease, the plan and the increase (the statements hold whatever it
returns); `MarketSolvencyVNext::encode` in the others (as in "What is not covered");
`quote_e6_floor_wide` in the refresh and the freezes (the statements hold for each of its
answers); and `checked_mul_u64`, `div_rem_bounded` and `div_ceil_bounded` in the increase, whose
statements assume `U256Exact`, what `Interface/U256Ops.lean` proves of them.

**52.** `accounting::ring` at d8a4d29f, from the copy of section 4, item 7
(`Interface/RingClaim.lean`): the claim total returns `claimTotal` on every bucket; the plan writer
returns, on a disabled plan or one whose issue index is below 50, the side `applyPlan` gives, and
fails (the Rust panics) on an enabled plan whose issue index is 50 or more; the claim returns
`claim` on every input. On an `Err` of `advance_trader_ring`, the claim returns that error and no
candidate.

**53.**, **54.** With `atoms_debit_ceil_wide` and `MarketMarginVNext::encode` translated (from the
copy of section 4, item 6), `Interface/ExpireExact.lean` and `Interface/MarginEncoder.lean`
restate the settler reward expiry, the reclassification and the non-oracle incident with the debit
and the encoder proven to return; `Headline/ExpireExact.lean` and `Headline/MarginEncoder.lean`
state them with no hypothesis.

**55.** `Interface/BucketRing.lean` (d8a4d29f) states the bucket appliers and the terminal entry
with the ring applier and the margin encoder translated: a plan fits when it is disabled or its
issue index is below 50 (`Fits`); a decrease that `RealSpec.CloseExit.remaining` refuses is refused
with `InvalidArgument` before any ring call. The ring plans are taken as given ("What is not
covered"); item 162 states the plans that do not fit.

**56.**, **57.**, **58.**, **59.** With `validate_intrinsic` the only opaque name (d8a4d29f),
`Interface/TerminalFinalizeEnc.lean`, `Interface/FundingAccrualEnc.lean`,
`Interface/TerminalEntryEnc.lean` and `Interface/AcceptEnc.lean` state the terminal finalize of a
position, the funding accrual, the observation-only terminal entry and the joint-observation
acceptance with the encoders translated, on every input: an account or position is `valid` when
`validate_intrinsic` (read through the model of section 4, item 8) and, for a solvency account,
`validate_common` on its last joint observation accept it, and the encoder returns bytes on a valid
value and `InvalidAccountData` on the others.

**60.**, **61.**, **62.** The solvency account, joint observation and position codecs at d8a4d29f
(`Interface/SolvencyCodec.lean`, `Interface/PositionCodec.lean`, `Interface/AccountChecks.lean`)
are stated on every value and every input, with the models of section 4, items 8 and 9 proven equal
to the extraction of the forms. `encode_returns` says that each encoder returns on every value: the
hypothesis made of it where it is opaque holds for the Rust function on this extraction; the
extractions are not composed in Lean.

**83.** The four conversions to `ProgramError` at d8a4d29f (`Interface/ProgramError.lean`) are
compiled only with the feature `solana`: their extraction is of the engine source with that
feature, with a manifest whose lock file pins `solana-program-error` 3.0.1, and has no refused
body, no hand model and no opaque function.

**85.** to **91.** `Interface/CrossMEnc.lean` (the eight cross moves with their two encoders) and
`Interface/RouteRestCaps.lean` (the sampled collateral path with its `caps` callees) at d8a4d29f
rest on: the forms of `state::cross` (the five status checks of `CrossAllocationVNext::encode` in
`#[inline]` helpers, item 87) and of `oracle::caps` (section 4, item 17; item 89), and the hand
models of `RangeInclusive::contains` (item 86), `u128::pow` (item 90) and `Option::is_none_or`
(item 91), whose copies are proven equal to the shared models of section 3.

**93.** The program source f1d121a7 (engine tree 7da52968). The five planners `plan_live_close`,
`plan_live_close_full`, `plan_live_decrease` (`accounting/close.rs`), `plan_terminal_collect_vnext`
and `plan_terminal_finalize_vnext` (`accounting/terminal.rs`) are proven at this source, where the
program holds them in forms with one continuing path per branching; the previous bodies are kept
as test-only references, against which the program repository tests the new forms. `num/u256.rs`
and `accounting/ring.rs` hold the loop forms of section 4, items 6 and 7. The decrease is taken
with the account encoders opaque as in item 49.

**96.** Hypothesis of `Interface/LiveDecrease.lean` (f1d121a7): `PositionVNext::encode` is an
`opaque` constant in this extraction; the statements of the decrease hold for each answer it gives
and assume that it returns (no panic) on the resized position. Its source is the same git blob
(a81086ba) at f1d121a7, edba36ea and d8a4d29f, and item 60's `encode_returns` proves on that
encoder's own extraction that it returns on every position. Item 101 states the decrease with the
encoder translated, without this hypothesis.

**100.** `plan_live_close` with the override `match` inline, on a copy of the source of item 93
with one edit of `accounting/close.rs`: the program does not hold this form at f1d121a7. The two
`plan_live_close` are proven equal on every input, and so are the two full closes and the two
decreases.

**101.** `plan_live_decrease` extracted a second time from the source of item 93, with
`validate_intrinsic` the only opaque name: on a position whose locked fee passes
`validate_locked_fee_bps` and which `validate_intrinsic` accepts, the encoder answers bytes, on the
others `InvalidAccountData`; the decrease is stated on every input with no hypothesis on the encoder
(`decrease_returns`, `decrease_encoder_refused`), on the model of `validate_intrinsic` of section 4,
item 8.

**104.**, **105.** `crowd_premium_quote_e6_at` is stated for every shift below 128 and every
nonzero divisor (item 163 states the others). The Rust takes `own_after: impl FnOnce(u128) ->
Result<u128, EngineError>`; the extraction takes a type, an instance of `FnOnce` on it and a value,
and every statement quantifies over the three. `premium_at_any` and `premium_any` carry no
hypothesis on the closure: a call that fails makes the function fail with the same error, a call
that does not return makes it not return, and a call that answers gives `premiumAt` with that
answer. What the program's closures answer is stated on the hand model of section 4, item 28.

**113.** Every engine function that the chains of the release rows of `oracle/evidence.rs`,
`oracle/caps.rs`, `oracle/admission.rs`, `accounting/terminal.rs` and `accounting/close.rs` reach
is its extraction; the library functions they reach are the copies of section 3.

**115.** The width of `usize`: Aeneas models `usize` with `System.Platform.numBits` bits (32 or
64). The overflow cases of `feed_depth_row(s)`, the ring rows, `layout_module` and `layout_row` are
stated against `Usize.max` without fixing the width (`Interface/FeedDepthRows.lean`,
`Interface/RingRows.lean`, `Interface/ModuleRow.lean`, `Interface/LayoutRow.lean`). An instance
that fixes the width says so: the instance of `oracle::evidence` reads `usize::MAX` as `2^64 − 1`.

**116.** A panic of the specification reads as Aeneas's failure (`Interface.RingRows.RefinesX`: an
index panic as `arrayOutOfBounds`, an integer overflow as `integerOverflow`, a slice range outside
its slice as `panic`; `Interface.EvidenceHelpers.RefinesB` and `RefinesP`: `none` as
`arrayOutOfBounds`; `div_limbs` fails with `divisionByZero`).

**119.**, **120.**, **121.**, **122.** The 30 helpers of `state/` at 5b65de6c: a helper statement
says, for every input, that the helper returns and that its Boolean is the specification's; a
decoder statement (`Interface.SolvencyDecoders`) says, for every byte string, that the decoder
returns and reads as the specification's answer, through readings required to be injective. Every
decoder error is `InvalidAccountData`. `pending_invalid` reads the `u64` at byte 272 only for a
pending close with a status from 2 to 5, and its statement covers accounts shorter than 280 bytes
(`Custom(40)`). Seven chains reach copies of Rust `core` functions, each proven equal to its
shared model; these seven rows carry the mark "core models".

**125.**, **126.** Hand-written bodies at 5b65de6c, each with its proven equality: the hand models
of the two `validate_intrinsic` (section 4, item 8) equal the program's extraction, and the copied
solvency encoder equals the program's extraction. Specifications written by hand inside the
statements define the encoder's acceptance of a position (with `feeOk`) and of a solvency account.

**131.** `Interface/OracleFeedDepthDomain.lean` states `classic_live_depth`, `feed_depth_usd` and
`live_cap` on `Domain` (651 to 10,485,760 bytes, row counts adding up to at most 10) with no
premise on an answer of `classic_live_depth`, and `FailsOutside` that the three functions fail
outside it, on the extraction from 88c321dd, whose files these functions read have the git blobs
of 5b65de6c. On every account, `feed_depth_usd` and `live_cap` fail with an index out of bounds
where `classic_live_depth` does and otherwise return `feedDepthUsd` and `liveCap` of
`classicLiveDepth` (`RefinesTotal` of `Interface/OracleEvidenceTotal.lean`).

**145.** to **151.** The crowd premium with the program's closure
(`Interface/CrowdPremiumClosure.lean`, `Spec/CrowdPremiumClosure.lean`, the `Headline` files of
`THEOREMS.md`, group "The crowd premium with the program's closure"). `ownAfter` follows the Rust:
for an Open, `own + floor(notional × 2^64 / point)`, refused with 29 at a point of 0 and 12 at
`2^128` or more; for an Increase, `InvalidAccountData` when the read fails, then the refusals of
`increase_entry_price` and of the merged base (146). The translated closure answers `ownAfter` and
carries back `mergedAfter` on every capture and base (146). The early returns hold with the
wrapper's flag (148). `Moves` is stated on the specifications and on the fee extraction from
f1d121a7, whose text of these functions is byte-identical at 5b65de6c (149). The chaining with the
live liability is item 150 ("What is not covered"). The position is stated on the extraction of
`increase_entry_price` and `candidate_increase_position_at` at 5b65de6c (151).

**162.** The ring plan writer and the bucket appliers on every plan (`Interface/RingPlanTotal.lean`,
`Interface/RingDecreaseTotal.lean`): `RingStops` and `BucketStops` state them on the plans outside
`Fits` (`arrayOutOfBounds` at the write of the issue cell); `decrease_total` adds the refusal of
`InvalidArgument` when `RealSpec.CloseExit.remaining` refuses the decrease, whatever the plans.

**163.** `crowd_premium_quote_e6_at` on every credit shift and width divisor
(`Spec/CrowdPremiumTotal.lean`, `Interface/CrowdPremiumTotal.lean`): `Spec.CrowdPremiumTotal.Stop`
has the two ways it stops, `integerOverflow` and `divisionByZero`; `premiumAtTotal` agrees with
`premiumAt` elsewhere, and without the two evaluations the answer does not depend on the shift
(`premiumAtTotal_shift`). The closure's answer at the own side's base is required only when the
call is reached. The one caller, `crowd_premium_quote_e6`, makes the call with the shipped shift 0
and divisor 2. `div_wide_digit` is stated on every input: a zero divisor stops with
`divisionByZero`, and for `high < divisor` the result is the exact quotient of
`high · 2^64 + low` by the divisor. Its one caller, `div_wide`, does not call it when `high` is 0,
stops with `divisionByZero` before the call when the divisor is 0, and otherwise calls it on
`high % divisor` (proven with the extraction).

### 6. colada-shared

Three functions of the crate `colada-shared` (`programs/shared`), with one helper, are proven:
`hashes::feed_policy_hash` (`hashes.rs:4`), `terminal_proof::validate_lifecycle`
(`terminal_proof.rs:130`) and `retirement_proof::flat` (`retirement_proof.rs:10`) with its helper
`retirement_proof::zero` (`:4`). Each is extracted alone (`--start-from`) by Charon and Aeneas at
the program candidate edba36ea, whose `programs/shared/src` is the same git tree (1bcdeee3) as at
the release commit 5b65de6c. `THEOREMS.md`, group "colada-shared", lists the headline theorems.
Library functions without an Aeneas model are modelled by hand from the Rust documentation:
`<[T] as PartialEq<[U; N]>>::eq` and `ne`, called by `validate_lifecycle` and `flat`, and
`Iterator::all` on `slice::Iter`, called by `zero`, with the models of the engine's state codec
word for word; the default method `Iterator::all`, called by `flat` on `(392..584).step_by(24)`,
from its documentation. `step_by` on a `usize` range is the Aeneas library's model.
`solana_sha256_hasher::hashv`, `solana_hash::Hash::to_bytes` and the type `solana_hash::Hash` are
opaque: the theorems hold whatever they return, except `binds` (item 1).

1. `Shared/Interface/Hashes.lean`: `feed_policy_hash` returns `to_bytes` of `hashv` on six parts
   whose bytes are stated, in order, whatever the opaque `hashv` and `to_bytes` return: the 27
   bytes `COLADA_MIMIR_V1_FEED_POLICY`, the Mimir program, the registry, the feed, the generation
   and the configuration. `binds` holds on an injective model of the digest only (`THEOREMS.md`,
   group "colada-shared").
2. `Shared/Interface/TerminalProof.lean`, `Shared/Interface/TerminalProofTotal.lean`: with at least
   10 market bytes, 364 runtime bytes and 227 view bytes, `validate_lifecycle` returns its
   specification `validateLifecycle` (`validateLifecycleTotal_of_le`); on any data an `Ok` means the
   test passed. On every input it reads, in the order of its `||` chain and each only when every
   earlier test passed, the market's byte 9, the runtime's byte 9, `runtime[360..362]`, the
   runtime's bytes 362 and 363, and the view's bytes 9 and 226: a short slice stops the call when
   the call reaches the missing byte or range, and a market whose byte 9 is present and is not 4 is
   refused before the runtime or the view is read (`TerminalProofTotal.LifecycleOutcome`). Its
   caller `validate` requires exactly 576, 512 and 416 bytes. A `ProgramError` is read as the `u64`
   code of `From<ProgramError> for u64` (solana-program-error 3.0.1): `Custom(n)` as `n`.
3. `Shared/Interface/RetirementProof.lean`: `flat` and `zero` equal their specifications on any
   data, with no domain: `zero` reads with `get`, and `flat` reads by index after its length tests.
   `Shared/Props/RetirementProof.lean` says what the specifications state about the bytes.
