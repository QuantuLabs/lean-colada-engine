# Notes

Statements and limits that the per-function census of `COVERAGE.md` does not carry: properties
proven on the specifications, the crate `colada-shared`, the closure the wrapper passes to the
crowd premium, the statements outside a length premise, and the full list of what is not
covered. Each section names the source commit its statements were proven at.

## What is not covered

- The wrapper and matcher programs, account decoding by the programs, signer checks and CPI.
- The SBF compilation (rustc, LLVM) and the Solana runtime.
- The one function of the census outside the two proven columns at 5b65de6c (section "At the release
  commit 5b65de6c (engine tree 35112c97): the engine census" names, for each, its domain, hypothesis
  or model): `accounting::close`: `degraded_close_price` (for a stated domain).
- The statements of `Interface/CloseExit.lean`, `Interface/CloseoutCap.lean` and
  `Interface/PoolFee.lean` as written there still take the answers of the fill and of the
  conversions as hypotheses; `Interface/ConvertCallers.lean` restates them without.
- The answer of the solvency encoder `MarketSolvencyVNext::encode`, kept opaque in the extractions
  of `candidate_funding_accrual_vnext`, `candidate_enter_terminal_observation_only_vnext`,
  `candidate_refresh_closeout_capacity_vnext`, the two freezes and
  `candidate_accept_joint_observation_secure_vnext`: the statements of the accrual and of the entry
  assume that it returns on the account, those of the acceptance that it returns on the account and
  on the candidate, and those of the refresh and the freezes hold whatever it returns.
  `Interface/FundingAccrualEnc.lean`, `Interface/TerminalEntryEnc.lean` and
  `Interface/AcceptEnc.lean` restate those of the accrual, of the entry and of the acceptance with
  the encoder translated (the proof of `Interface/SolvencyCodec.lean`, on the hand model of
  `validate_intrinsic` of `TRUST.md`, section 4, item 8): they hold on every account, and the
  entry's candidate and the acceptance's commit are returned exactly when the encoder accepts them.
  `Headline/SolvencyCodec.lean` states, and the extraction of the solvency codec proves, that this
  encoder returns on every account, `Ok` exactly on the accounts that `validate_intrinsic` and
  `validate_common` accept and `InvalidAccountData` on the others; the encoder of those extractions
  is a separate Lean constant, and the two are not composed.
- The answer of the position encoder `PositionVNext::encode`, kept opaque in the extractions of
  `terminal_finalize_economic_position`, `candidate_decrease_position`,
  `apply_live_decrease_position_plan` and `candidate_increase_position`: their statements read the
  encoder's answer (accepted, or refused with an error that the function returns) and say nothing of
  which positions it refuses. `Interface/TerminalFinalizeEnc.lean` restates those of
  `terminal_finalize_economic_position` with the encoder translated (the proof of
  `Interface/PositionCodec.lean`, on the hand model of `validate_intrinsic` of `TRUST.md`, section
  4, item 8). `Headline/PositionCodec.lean` states, and the extraction of the position codec proves,
  that this encoder returns on every position, `Ok` exactly when the locked fee is 0 or in
  100..=5000 and `validate_intrinsic` accepts the position, `InvalidAccountData` otherwise; not
  composed with those extractions.
- The four `num::u256` limb loops over `iter_mut().enumerate()` as the program writes them (in
  `checked_add`, `checked_sub`, `checked_mul_u64` and the division): the Lean that Aeneas generates
  for them does not typecheck against the Aeneas library of the same release, and the statements
  of `Interface/U256Ops.lean`, `Interface/LiveLiability.lean`, `Interface/ConvertWide.lean` and
  `Interface/ConvertCallers.lean` are proven on the same loops written over `0..4` (`TRUST.md`,
  section 4, item 6).
- Whether a specification is the right rule. The specifications were written from the Rust and its
  documentation comments; a specification that copies a mistake of the code is still proven equal
  to it.
- The statements of `Interface/RouteRest.lean` take the answers of `caps::overlap` and
  `caps::sampled_floor_usdc` as hypotheses, and four headline theorems of `Headline/RouteRest.lean`
  assume that they return. `Interface/RouteRestCaps.lean` composes them with the two callees'
  statements, on the program's own text, and `Headline/RouteRestCaps.lean` states the path with no
  hypothesis on the callees; the five functions of the path are stated by those statements, on the
  extraction's supplied bodies of the Rust core functions they call.
- When the cross moves and the pool fee fail, and the bytes of the accounts they return:
  `Interface/Cross.lean` and `Interface/PoolFee.lean` leave the account types abstract and describe
  a call that succeeds.
- The specifications of `effective_total_spread_bps`, `inventory_widening_bps` and
  `concentration_caps_admissible` (`Spec/Quote.lean`, `Spec/Policy.lean`) and their properties:
  these functions exist at 8f7606dd and no longer at d8a4d29f.
- The bytes the two `cross` account encoders return: they are opaque constants in the extraction
  of `cross` at d8a4d29f.
- The wrapper code around the two net functions (a floor of 10,000 bps or more skips the test, a
  floor of 0 is read as `NET_FLOOR_DEFAULT_BPS`, and an open is refused when both functions answer
  false): `Spec/WrapperNetGate.lean` is a hand specification of it, and no theorem says that the
  wrapper follows it. The specification takes the aggregates before the trade that the wrapper
  passes as inputs, and reads the backing of both calls as one value.
- The two loops of `checked_bucket_claim_total` and `apply_trader_ring_plan` as the program writes
  them: their theorems are about the index form of `TRUST.md`, section 4, item 7.
- The bucket that `advance_trader_ring` returns with an `Err`: the Rust function has then written
  the cells and the mature amount it matured before the overflow, and `Interface/Ring.lean` says
  nothing about them. A claim whose `advance_trader_ring` returns an `Err` returns that error and no
  candidate.
- That no function other than `step_side` changes the side aggregates of a market, and that they
  start at zero, so that the bound of `Headline/SolvStep.lean` holds for the market's actual open
  longs.
- The episode readers for an offset within 8 of `usize::MAX`, where `offset + 8` overflows.
- That the callers of `t1` pass at least 140 bytes (`t1_short_panics` shows what happens otherwise).
- Any statement about the solvency of the whole system or about the value of funds.
- The ring plans that the bucket appliers receive: they come from the five planners that Aeneas
  refuses, and the statements of `Interface/BucketRing.lean` take them as given (a plan whose issue index is outside the ring makes the applier stop at the issue cell, as
  `Interface/RingPlanTotal.lean` and `Interface/RingDecreaseTotal.lean` state). The statements of `Interface/BucketApply.lean`
  as written there still take the ring applier's answers as hypotheses; `Interface/BucketRing.lean`
  restates them with its answer.
- The statements of `Interface/SettlerExpiry.lean`, `Interface/Incident.lean`,
  `Interface/BucketApply.lean` and `Interface/ExpireRewards.lean` as written there still assume that
  the margin encoder returns on every margin (and the last, that `atoms_debit_ceil_wide` returns);
  `Interface/MarginEncoder.lean`, `Interface/BucketRing.lean` and `Interface/ExpireExact.lean`
  restate them without.
- That the forms of `MarketSolvencyVNext::validate_intrinsic`, `PositionVNext::validate_intrinsic`
  and `MarketSolvencyVNext::decode` (`state/accounts.rs:721`, `:948`, `:615`) answer what the Rust
  bodies answer: read, and tested on 10 million inputs per body, not proven (`TRUST.md`, section
  4). The extraction of the program does not translate these three bodies (Aeneas or Charon passes
  the 2.5 GB cap); the program is unchanged.
- `oracle::evidence::layout` on more than 10 rows in all, and `classic_live_depth` on an account
  whose bytes 649 and 650 add up to more than 10: `Interface/OracleEvidence.lean` states nothing
  there.
- `route::activation_depth_quote_e6` as the program writes it: it is proven on a form of the source
  whose equality with the program's text is argued, not proven (the program candidate 88c321dd
  carries the forms of `caps::sampled_floor_usdc`, `caps::overlap`, `route::generation`,
  `admission::feed_depth_usd` and `admission::live_cap`, which are proven on its text).
- The statements of `Interface/OracleFeedDepth.lean` hold for every answer of
  `classic_live_depth` and say nothing where it does not return; `admission::feed_depth_usd`,
  `admission::live_cap` and `evidence::classic_live_depth` are stated on every account with the
  live depth composed (section 1 above). They use the extraction's supplied bodies of the Rust core
  functions they call (equality of arrays and slices, `checked_shl`, `pow`, `contains`,
  `and_then`, `ok_or_else`, `is_err`, `ok`) as they are.
- The loop of the ring reader `read_u64_array` over `iter_mut().enumerate()` at d8a4d29f only:
  at 5b65de6c the loop is translated and the hand model of section 4 (item 18) is proven equal
  to it on every input.
- The five planners of
  `accounting::{close, terminal}` are proven at the program source f1d121a7 instead, on the forms
  with the same outcome that the program holds there; their bodies at d8a4d29f are not.
- The answer of the position encoder `PositionVNext::encode` in `plan_live_decrease`
  at f1d121a7: kept opaque; the decrease is stated for each of its answers, on the inputs where it
  returns. Its source is unchanged since edba36ea, and the position codec's `encode_returns` says,
  on its own extraction, that it returns on every position; the two extractions are not composed
  in Lean. A second extraction with the encoder translated states the decrease with no hypothesis
  on it, `validate_intrinsic` being the model of `TRUST.md` section 4, item 8.
- The forms of the five planners at f1d121a7 against their bodies at d8a4d29f: the
  program repository's test (boundary sets and random inputs), not a proof.
- In `plan_terminal_finalize_vnext`, the bindings of the bucket and of the position:
  the planner checks the solvency account's only; the wrapper checks the others before calling it
  (`terminal_finalize_plan_from_accounts`, `validate_bucket_account`,
  `PositionVNext::validate_account`).
- The form of `plan_live_close` with the override `match` inline: proven equal to the
  program's form at f1d121a7 on a copy of the source with that one edit; the program does not hold
  it there, and another writing of it needs the translations again.
- The closure `own_after` of `crowd_premium_quote_e6_at` and `crowd_premium_quote_e6` is a parameter
  of the engine's statements, which hold for every closure. The program's closure is stated on a
  hand-written model (`TRUST.md`, section 5, item 146): the wrapper is not translated into a
  statement. Its translation by Charon and Aeneas at 5b65de6c has a body and calls eight
  declarations outside it (the engine's `increase_entry_price`, `q64_ratio_floor` and
  `crowd_premium_quote_e6`, the account borrow and its dereference, `i64::unsigned_abs`, two error
  conversions). With those given definitions (`q64_ratio_floor` the engine's extraction, the others
  written by hand) the closure's body typechecks and answers the closure's specification on every
  input, but its `FnOnce` instance and `open_crowd_premium` do not typecheck: the translated closure
  returns its captured `&mut` state, which the instance and the premium's declared type do not
  carry. The premium is therefore stated with the hand model, which is proven equal to the
  translated closure on every input.
- The answer of `div_wide_digit` when `high` is at least the divisor (a nonzero divisor): its only
  caller, `div_wide`, calls it on `high % divisor`, which is below the divisor.
- Telescoping is a theorem about a chained sequence of fills at a fixed `D` (the chaining is its
  hypothesis); that the program's successive Opens meet it is not stated.
- Read from the wrapper's source, not stated: that it passes `S + C` as the pool cost and refuses
  past `u64` (:3601-3603), refuses an order fill with a premium (:3598-3600), passes the premium
  to the session authorization (:2585), checks the backing without the premium (:3337-3345),
  passes the flag `!increase || buy` (:3408), uses the point price as the execution price when no
  secure step applies (:3253-3278, :4152-4160), and reads the position at bytes 160 and 168. That
  no instruction pays the premium out is a statement on the whole program, not made here.
- The chaining with the live liability assumes the account's long floor base at most its gross
  floor base, and that the premium and the candidates read the account alike; that the program
  keeps the first is not proven here. On the extraction of the candidates, the premium is its
  specification: the premium's extraction and the live liability's are not loaded together.
- The previous rule's acceptance of an Open is taken as the inequality
  `A1 × p × 10,000 ≤ B × h × 2^64`, read from that rule's text.
- The fee statements hold on the extraction from f1d121a7; the text at 5b65de6c is the same byte
  for byte, the translator was not run on it.

- For the four row readers `contributor_ring_slot_row`, `classic_live_depth_row`, `layout_module`
  and `layout_row`, the values their `&mut` arguments hold after a refusal are not stated (the
  statements give the refusal's code; `layout` and the evidence loops stop on a refusal).
- The statements do not establish what the callers pass; in particular `div_limbs` is stated for
  every divisor, and which divisors `sampled_floor_usdc` passes is outside its statement.
- The library functions that the chains reach are modelled by hand (`TRUST.md`, section 5, item
  113).
- For the 30 helpers of `state/` at 5b65de6c: the readings through which the specifications see
  the extracted records (fields of the solvency and position accounts, the cross allocation and
  order records, the four decoded parts) are definitions of this repository, stated, not proven
  against a second reading. The seven rows marked "core models" rest on the shared models of
  `Shared/RustCore` as far as those models go (what they leave open is stated with them).
- The callers of these helpers are not proven again from the helpers' statements here; their own
  statements are those listed for them in the census.

## At the release commit 5b65de6c: the crowd premium with the program's closure, and where it goes

The wrapper's `open_crowd_premium` (`programs/colada-wrapper/src/instructions/collateral_vnext.rs`
:3385) prices an Open or an Increase with `crowd_premium_quote_e6` and passes it a closure
`own_after` (:3408-3426) that books the trade into the own side's base and assigns the merged entry
price of an Increase to `merged_entry`. The wrapper is not proven here: the closure is a
hand-written model, written from its text in the types of the premium's extraction (`TRUST.md`,
section 5, item 146). It calls the extracted `q64_ratio_floor`, and `increase_entry_price` through
its specification `RealSpec.IncreaseAt.entryPrice`: the extraction of `increase_entry_price` answers
that specification on every input, in another Lean environment, since the two extractions declare
the same root instance and cannot be loaded together. Statements with the program's closure are
therefore on a hand-written model; the others are on the specifications or on the extracted engine
functions, as said for each. The closure as Charon and Aeneas translate it from the release source,
with the eight declarations it calls outside it given definitions, answers the same specification
and equals the hand model on every input; that translation cannot be passed to the premium's
extraction (section (4)).

- **The closure.** `Spec/CrowdPremiumClosure.lean` states what the closure answers (`ownAfter`) and
  what it assigns (`mergedAfter`); `Interface/CrowdPremiumClosure.lean`, the premium together with a
  model of the closure. For an Open the closure answers `own + floor(notional × 2^64 / point)`; for
  an Increase of a position of signed size `sz` entered at `entry`, `own − floor(|sz| × 2^64 /
  entry) + floor((|sz| + notional) × 2^64 / merged)`, `merged` the answer of `increase_entry_price`,
  the value assigned to `merged_entry`; with the Rust's refusals in the Rust's order
  (`ownAfter_open`, `ownAfter_increase`, `ownAfter_error`). The hand model returns on every capture
  and every base and reads as `ownAfter`. So does the translated closure: a fresh Open returns and
  reads as `ownAfter`; for an Increase whose position account is present, the two translated account
  reads return, and give `none` exactly when the account holds fewer than 176 bytes, and the closure
  reads as `ownAfter` with the pair they read and carries back `mergedAfter`. Loaded together, the
  hand model and the translation return on every capture and every base with answers that read the
  same and leave equal values in `merged_entry`, the hand model given the pair the translated reads
  return.
- **The premium with that closure.** On every input, the extracted `crowd_premium_quote_e6` called
  with the hand model returns, and its answer is the specification's premium with `ownAfter`; off
  the exempt paths and the early returns, a returned `(p, b)` has `b` the booked base and `p =
  floor(z1² / D) − floor(z0² / D)` at that base (on the specification `premium_open_booked`). For
  every closure, with no hypothesis on it, `crowd_premium_quote_e6` and `crowd_premium_quote_e6_at`
  are each `Ok (0, 0)` on their exempt paths and early returns and otherwise the closure's call
  bound to a continuation, so a refusal, a panic or a non-return of the call passes through
  unchanged.
- **The early returns with the program's flag.** The wrapper passes `certified = !increase ||
  buy` (:3408). Below a field of 10,000 an early return happens only with `certified`
  (`early_certified`); on a fresh Open and on the Increase of a buy the closure adds at most
  `notional` of value at the point (`ownAfter_certified_bound`); so the early returns answer what
  the full computation would, with no bound assumed (`early_sound_certified`, on the
  specifications).
- **Where the base goes.** After the trade, the own side's base of the live liability candidate
  (`accounting/solvency.rs` :599 `candidate_open_live_liability` for a fresh Open, :696
  `candidate_resize_live_liability` for an Increase) is the base the premium returned
  (`premium_open_chain`, `premium_increase_chain`, on the specifications), for an account read alike
  by the premium and the candidate (`Agrees`) and whose long floor base is at most its gross floor
  base (an invariant of the account, a hypothesis here). The same holds on any model of
  `Interface.LiveLiability` (`premium_open_chain_answer`, `premium_increase_chain_answer`), and so
  for the candidates the extracted `candidate_open_live_liability` and
  `candidate_resize_live_liability` return at 5b65de6c (through the live liability's instance at
  that commit); the premium there is its specification. The wrapper compares the two (:3298-3307).
- **Where the premium goes.** The wrapper adds the premium `C` to the spread cost `S` (:3601-3603)
  and passes `S + C` as the pool cost of `candidate_open_allocation_with_pool_fee` or
  `candidate_increase_allocation_with_pool_fee` (`accounting/position.rs` :103 and :186), which
  charge it through `candidate_open_pool_fee` (:4). Against the same call with `S`, both accepted:
  the same protocol and creator atoms; the debit grows by `d(T + S + C) − d(T + S)` atoms, at least
  0 and at most the premium's own debit `d(C)` (one debit, rounded up once on the sum); the backing
  receives exactly those atoms and the bucket's free atoms pay them; every other field of the
  margin, the bucket and the charge is the same (`Moves`; `poolFee_premium`, `openWithFee_premium`,
  `increaseWithFee_premium`); the bucket's free atoms, the backing and the payable claims keep their
  total (`poolFee_conserves`). The same on the extracted fee functions, through the instance of
  `Interface.OpenFee` on their extraction from the program source f1d121a7, whose text of the three
  functions, of their engine callees and of the structures they read is that of 5b65de6c byte for
  byte (`TRUST.md`, section 5, item 149).
- **The position.** `candidate_increase_position_at` (`accounting/position.rs:305`) at the merged
  entry price the closure computed is the candidate at 0, on every input, an answer or a refusal
  (`increaseAt_merged`, on the specification). On the extraction at 5b65de6c, the call at the merged
  entry price that the extracted `increase_entry_price` returns answers the specification at 0, as
  the call at 0 does (from `increase_at_merged_answer` and the instance of `Interface.IncreaseAt`).
  So the position an Increase writes, and the live liability candidate built from it, which takes no
  premium, are those of the same Increase without a premium.
- **Rounding, and an Open the previous rule accepted.** A premium `floor(z1² / D) − floor(z0² / D)`
  differs from the exact area `(z1² − z0²) / D` by less than one atom in either direction, and from
  an excess of 0 it stays 0 exactly while `z1² < D` (`cost_area`, `first_atoms_free`). A lead after
  the trade within the free part by the previous rule's inequality `A1 × p × 10,000 ≤ B × h × 2^64`
  pays 0 on every path of the premium (with the extraction and the hand model of the closure); an
  Open of 10 USDC on the witness's market fails that inequality and pays a premium that is not 0
  (`premium_refused_today_pays`).

The specification is `Spec/CrowdPremiumClosure.lean`, the interface
`Interface/CrowdPremiumClosure.lean`, the theorems `Headline/CrowdPremiumBooked.lean`,
`CrowdPremiumBound.lean`, `CrowdPremiumChain.lean`, `CrowdPremiumConservation.lean`,
`CrowdPremiumRounding.lean`, `CrowdPremiumPosition.lean`, `CrowdPremiumClosure.lean`, with the
witnesses and negative controls of `CrowdPremiumExamples.lean` and of each file. In the overlay:
`Clo` (the hand model of the closure), `Inst` (its instance with the premium's extraction, and the
statements on it), `Rows`, `Free`, `Fee`, `Pos`, `Live`, `OCP/Clo` (the translated closure, over the
generated `OCP/Types` and `OCP/Funs` and the written `OCP/TypesExternal` and `OCP/FunsExternal`),
`OCP/Hand` (the hand model equal to the translated closure), and
`R/Headline/CrowdPremiumConservation` (the repository file with one import changed, so that it loads
next to the copies of the fee modules the fee instance is built on). Axioms: `propext`,
`Classical.choice`, `Quot.sound` only, on the 183 theorems of the five audits (`TRUST.md`, section
5, item 152).

## At the release commit 5b65de6c: functions stated on a length or no-overflow premise, on every input

Functions whose statement holds on a length or no-overflow premise are also stated outside it, with
one theorem for every input: outside the premise, the translated function stops, with the failure
named.

A total specification answers, for every input, a value or the way the Rust function stops
(`Spec/Stop.lean`: an overflow of a checked arithmetic operation, an index at or past the end of a
slice or an array, a range index outside a slice); it agrees with the existing specification inside
the premise. `Interface/Stop.lean` reads an extracted function against such an answer: a value read
as the answer's value, or the translation's failure for the stop. Each `Stops` structure states the
outside of the premise; each `…_total` theorem joins it to the existing `Refines` into one statement
for every input.

- `secure` (`Spec/SecureStepTotal.lean`, `Interface/SecureStepTotal.lean`):
  `secure_reference_step_at`, `secure_reference_step`, `secure_breaker_allows_open_sides` and
  `secure_breaker_allows_open` compute on `u128` with overflow checks. Outside their premises (a
  reference price at most `P_MAX_Q32` and a rate below `2^55` for the step, a reference price below
  `2^114` for the breaker) the step stops with an overflow at the first checked multiplication or
  addition that passes `u128::MAX` (`rate * min(du, ds)`, `ref_q32 * num`, `ref_q32 + delta`), or
  at `Ord::clamp` when its lower bound `ref_q32 - delta` is above its upper bound
  `min(ref_q32 + delta, P_MAX_Q32)` (a reference price above `P_MAX_Q32` by more than the allowed
  movement, the oracle price outside both); the breaker stops with an overflow at either of its two
  products, `|pq - ref_q32| * 10_000` and `500 * ref_q32`. `stepAtTotal`, `stepTotal`,
  `breakerSidesTotal` and `breakerTotal` follow the Rust's
  order and agree with `Spec/SecureCandidateM.lean` inside the premises.
- The stored secure reference (`Interface/SecureReferenceBound.lean`): a reference that the
  solvency account decoder accepts, or that its encoder writes, has a price at most `P_MAX_Q32`
  (`decode_secure_le`, `encode_secure_le`); the step from such a reference keeps it at most
  `P_MAX_Q32` (`step_le`, `step_at_le`, the wrapper's rate 200 being below `2^55`); and such a
  price is below `2^114`, the breaker's premise (`breaker_premise`). Every reference stored in a
  solvency account is therefore inside the premises of the four functions (proven on the
  extractions, outside this repository). Their callers are in the wrapper program, which passes
  the stored reference and the stepped one (read in its source); no theorem here is about the
  wrapper.
- `pnl::funded_signed_floor` (`Spec/FundedSignedFloorTotal.lean`,
  `Interface/FundedSignedFloorTotal.lean`): with a negative sign it stops with an overflow when
  `quotient + remainder` passes `u128::MAX` or equals `2^127` (the negation of `i128::MIN`);
  otherwise it returns the quotient, with the remainder added and negated for a negative sign, read
  as an `i128` by an `as` cast (a quotient at or above `2^127` reads as a negative number). Its
  caller `funded_net_and_capped` passes quotients with `quotient + 1 < 2^127`, for every size up to
  the funded cap, positive entry price and `u64` exit price (`callers_in_domain`).
- `exposure` (`Interface/ExposureReadTotal.lean`): `read_beta_limit_raw` and
  `beta_limit_quote_e6` on a slice that ends at or before `offset + 2` stop at the first byte read
  past the end.
- `state::episode` (`Interface/EpisodeReadTotal.lean`): `read_array` stops with an overflow when
  `offset + 32` passes `usize::MAX`.
- `state::matcher` (`Interface/MatcherPutTotal.lean`): `put` stops with an overflow when
  `offset + value.len()` passes `usize::MAX` and at the range index when that end is past the
  output; otherwise it returns the output with the value's bytes at the offset and every other byte
  kept (`putTotal`). `put_u16`, `put_u32`, `put_i32`, `put_u64`, `put_i64` and `put_u128` write
  the 2, 4, 4, 8, 8 and 16 little-endian bytes of their value (its two's complement bits for the
  signed ones) through `put`, with the same two stops (`NumOutcome`, `WritersTotal`).
- `colada-shared`, `terminal_proof::validate_lifecycle` (`Shared/Spec/TerminalProofTotal.lean`,
  `Shared/Interface/TerminalProofTotal.lean`): it reads, in the order of its `||` chain and each
  only when every earlier test passed, the market's byte 9, the runtime's byte 9, the range
  `runtime[360..362]`, the runtime's bytes 362 and 363, and the view's bytes 9 and 226. The first
  read past the end of its slice stops the function (an index stop, or a range stop for
  `runtime[360..362]`); when no read stops, it returns `validateLifecycle`. With at least 10, 364
  and 227 bytes no read stops (`validateLifecycleTotal_of_le`); its caller `validate` requires
  exactly 576, 512 and 416 bytes.

- `membership_len`, `dual_decision`, `evidence`, `snapshot_matches`, `layout`,
  `contributor_ring_slot` and `classic_live_depth` (`oracle/evidence.rs:307`, `:174`, `:189`, `:269`,
  `:310`, `:369`, `:396`) are stated for every input in `Interface/OracleEvidenceTotal.lean`
  (`Total`, against `Spec/OracleEvidenceTotal.lean`), and proven on the extraction of
  `oracle/evidence.rs`. Outside the domains of their earlier statements the extracted function fails as the Rust code
  does: `arrayOutOfBounds` for a byte read past the end of a record, a snapshot or an account, and
  for a row index of 10 or more (`layout` and `classic_live_depth` with more than 10 rows in all,
  `contributor_ring_slot` with more than 10 rows); `panic` for a ring that passes the end of the
  account (`contributor_ring_slot`); `integerOverflow` when a row start or end passes `usize::MAX`
  (`layout`, `contributor_ring_slot`). A record or snapshot too short for a `u64` field is refused
  with `InvalidInstructionData`, as the `?` on the Rust reader does. Each `…Total` specification
  equals the earlier one inside its domain (`…Total_long`), with a witness and a control just
  outside the domain (`Spec/OracleEvidenceTotalWitness.lean`).
- `layout` and `classic_live_depth` hold on accounts of any length: the bound of 10 MiB of
  `RefinesLayout` and `RefinesLiveDepth` is not used (an account that `layout` accepts with at most
  10 rows in all has at most 30,835 bytes, `layout_ok_length_le`).
- The readers `u16_at`, `u64_at`, `i64_at`, `u128_at` and `zero` of `oracle/liveness.rs` (`:48`,
  `:53`, `:60`, `:65`, `:72`; the same text at 8f7606dd and 5b65de6c) are stated for every slice and
  offset in `Interface/LivenessTotal.lean`: inside the slice the value of `Interface/Liveness.lean`;
  outside it `arrayOutOfBounds` for `u16_at`, `integerOverflow` when the end of the range passes
  `usize::MAX` and `panic` when it passes the end of the slice for `u64_at`, `i64_at` and
  `u128_at`, `panic` for `zero` when `a..b` is not a range inside the slice. Inside the slice each
  agrees with `Interface/Liveness.lean` (`Total.*_inside`, `Total.u64_at_short`, `Total.i64_at_short`);
  witnesses, values and negative controls on a slice of sixteen bytes are in
  `Interface/LivenessTotalWitness.lean`.
- `validate_degraded` and `carried_shape` (`oracle/liveness.rs:128`, `:87`) are proven on slices of
  512 bytes or more; their only callers in the engine respect that domain: `classify` (`:167`)
  calls `validate_degraded` (`:174`) only on a slice that `header_valid` accepted, which has 512
  bytes (`classify` is unchanged when `validate_degraded` is replaced by any function equal to it
  on the slices of 512 bytes), and `validate_degraded` calls `carried_shape` (`:154`) on its own
  slice (`classify` is unchanged when `carried_shape` is replaced by any function equal to it on the
  slices of 512 bytes). This is proven outside the repository on the extraction (the statements name
  extracted declarations).

- `oracle::composite` (`Interface/OracleCompositeTotal.lean`): `Layout::row` and `Layout::ring_at`
  stop with an overflow when the offset is above `usize::MAX`; the readers `a32`, `u16a`, `u64a`
  and `u128a` stop with an overflow at the end offset `at + n`, before the read; `membership_len`
  stops at byte 15 on fewer than 16 bytes, and `facts` on an account shorter than the bytes it
  reads (index stops).
- `oracle::frontier` (`Interface/OracleFrontierTotal.lean`,
  `Interface/OracleFrontierWitnessTotal.lean`): `u16a` and `u32a` stop at the first index past the
  end; `u64a` stops with an overflow when `at + 8` is above `usize::MAX` and at the range
  `d[at..at + 8]` past the end; `validate_f1` below 253 bytes and `validate_o1` below 430 bytes
  follow their rules in order, each read past the end stopping; `validate_witness` on a snapshot
  below 302 bytes checks the witness first (`witness-header`, `witness-format`,
  `witness-reserved`), stops at the revision read `s[96..104]` below 104 bytes, then checks the
  revision and the index byte, and stops at the index read `s[294..302]` when both pass.
- `oracle::admission` (`Interface/OracleAdmitTotal.lean`): `zero` stops with an overflow at
  `offset + len`; `canonical_ticker` on an account shorter than 325 bytes stops at `data[12..16]`
  under 16 bytes, answers `false` for kind 0 and for kinds 2 and above, and for kind 1 stops at
  byte 313 up to 313 bytes, then at the first range past the end, or answers `false`.
- `accounting::ring`, `accounting::close`, `accounting::terminal` (`Interface/RingPlanTotal.lean`,
  `Interface/RingDecreaseTotal.lean`): `apply_trader_ring_plan`,
  `apply_live_close_full_bucket_plan`, `apply_live_decrease_bucket_plan` and
  `apply_terminal_finalize_bucket_plan_vnext` stop at the write of the issue cell when a plan is
  enabled with an issue index of 50 or more; the decrease applier first refuses, with
  `InvalidArgument`, a reduction of 0 or one that covers the size.
- `num::u256` (`Interface/U256Total.lean`): `U256::bit` stops from index 256, at the read of the
  limb `i / 64`.
- `accounting::solvency` (`Spec/CrowdPremiumTotal.lean`, `Interface/CrowdPremiumTotal.lean`):
  `crowd_premium_quote_e6_at` from a credit shift of 128 on stops with an overflow at
  `other >> shift` where the shift is read (the zero certificate's test, reached when `certified`
  and the notional is below the floor, and the other side's count of a side in profit); elsewhere
  its answer is its answer at the shift 0. With a width divisor of 0 it stops with a division by
  zero at `u64::MAX / divisor`, where the width is computed (after the closure's answer, a lead and
  an excess that grow, an excess below 2^55); elsewhere its answer is `premiumAt`'s. The shipped
  shift 0 and divisor 2 are inside the domain, and `crowd_premium_quote_e6` passes them (proven
  on the extraction, outside this repository).
- `div_wide_digit` keeps its premise `high < divisor`: its one caller, `div_wide`, does not call it
  when `high` is 0, stops with a division by zero before the call when the divisor is 0, and
  otherwise calls it on `high % divisor`, which is below the divisor (proven on the extraction,
  outside this repository). Its answer from `0 < divisor ≤ high` is not stated.

Each total specification comes with inputs, closed by evaluation, on which it stops where the
existing specification answers a value, and an input inside the premise.

## Rounding properties of the specifications

These are proven on the specifications, in `Props/`, `ColadaEngine/Proofs/` and, for the secure
step at 006d4f53, `Spec/SecureCandidateM.lean`. The equality of each of these specifications to its
extracted function is proven outside this repository; it is stated in `Interface/` for the secure
step, the 38 `quote` functions and six `pnl` functions at 006d4f53 (`Interface/SecureStep.lean`,
`Interface/Quote.lean`, `Interface/Policy.lean`, `Interface/QuoteExecution.lean`,
`Interface/Pnl.lean`) and for the `funding` and `margin` functions
(`Interface/Funding.lean`, `Interface/Margin.lean`), and not yet for the others.
- `spreadAmount_exact` (`Props/QuoteProps.lean`): for a `u64` price and up to 100 %
  (`bps ≤ 10^4`), the spread amount is `⌊price · bps / 10^4⌋`.
- `quoteExecution_bounds` (`Props/QuoteExecProps.lean`): the mark is in `[1, u64::MAX]`, the total
  spread is in `[base, max(base, maxTotal)]`, a buyer's execution price is at least the mark and a
  seller's at most the mark.
- These two are properties of the specifications of 8f7606dd (`Spec/Quote.lean`): `apply_spread` and
  `quote_execution_parent_v1` changed at c28dc4d3. At d8a4d29f, their properties are the theorems of
  `Headline/Quote.lean` (`apply_spread_buyer`, `apply_spread_seller`, `total_spread_bounds`).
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

## colada-shared at the program candidate edba36ea

Three functions of `colada-shared`, each extracted alone, are proven on a model extracted
automatically from the Rust by an unverified translator (`TRUST.md`, section 7):

| Function | Statement (`Shared/Interface/`) | Headline theorems (`Shared/Headline/`) |
|---|---|---|
| `hashes::feed_policy_hash` (hashes.rs:4) | on every input, the result is `to_bytes` of `hashv` on six parts: the 27 bytes `COLADA_MIMIR_V1_FEED_POLICY`, the Mimir program, the registry, the feed, the generation and the configuration, in this order (`Hashes.Refines`) | `inputs_eq_of_preimage_eq`: parts with the same concatenated bytes, the generations of the same length, come from the same five inputs; `inputs_eq_or_collision`: two equal results computed with generations of the same length come from the same five inputs, or the digest gives the same 32 bytes for two different concatenated parts (a collision of SHA-256); `binds` states the same under a hypothesis that the digest is injective, false for any 32-byte digest that returns on every input (`not_injective_of_total`): it is not counted among the theorems that hold with no hypothesis |
| `terminal_proof::validate_lifecycle` (terminal_proof.rs:130) | with at least 10 market bytes, 364 runtime bytes and 227 view bytes, the function returns its specification `validateLifecycle`; on any data, an `Ok` means the test passed (`TerminalProof.Refines`); on every input, the first read past the end of a slice, in the order of the Rust, or else `validateLifecycle` (`TerminalProofTotal.LifecycleOutcome`) | `ok_bytes` (any data: the market's byte 9 is 4; the runtime's bytes 9, 360, 361, 362 and 363 are 2, 6, 3, 0 or 2, and 3; the view's bytes 9 and 226 are 4 and 3; the obligations are zero), `ok_iff`, `err_code` (75 for the wrapper, 60 for the matcher) |
| `retirement_proof::flat` (retirement_proof.rs:10), with its helper `zero` (retirement_proof.rs:4) | on any data, `flat` returns its specification `flat` and `zero` returns `zeroRange` (`RetirementProof.Refines`); `flat_true_iff` (`Shared/Props/`) lists the 30 tests of `flat` in the order of the Rust: the seven account sizes, the bytes at index 9 and the solvency byte 228, 14 zero ranges, the `u16` at margin bytes 241 and 242 at most 2500, the `D2Q6S001` marker and the eight pool ranges of `(392..584).step_by(24)` | `flat_total` (on any data, a value: no panic), `flat_iff`, `flat_lengths`, `flat_pool_slots` (the pool bytes 392 + 24 k to 399 + 24 k, k < 8, are zero), `flat_marker` (with the marker at solvency bytes 600 to 607, the solvency bytes 608 to 631 are zero), `zero_iff` |

`hashv` is opaque: the theorems hold whatever it returns. One statement, `binds`, assumes the digest
injective; that hypothesis is false for any 32-byte digest that returns on every input, so `binds`
states nothing about the program. `inputs_eq_or_collision` is the statement with no hypothesis on
the digest.
