# Notes

Statements and limits that the per-function census of `COVERAGE.md` does not carry: properties
proven on the specifications, the crate `colada-shared`, the closure the wrapper passes to the
crowd premium, the statements outside a length premise, and the full list of what is not
covered. Each section names the source commit its statements were proven at.

## What is not covered

- The wrapper and matcher programs, account decoding by the programs, signer checks and CPI.
- The SBF compilation (rustc, LLVM) and the Solana runtime.
- The one function of the census outside the two proven columns at 5b65de6c (`COVERAGE.md` names,
  for each,
  its domain, hypothesis or model): `accounting::close`: `degraded_close_price` (for a stated
  domain).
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
  `validate_intrinsic` of `NOTES.md`, section 4, item 8): they hold on every account, and the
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
  `Interface/PositionCodec.lean`, on the hand model of `validate_intrinsic` of `NOTES.md`, section
  4, item 8). `Headline/PositionCodec.lean` states, and the extraction of the position codec proves,
  that this encoder returns on every position, `Ok` exactly when the locked fee is 0 or in
  100..=5000 and `validate_intrinsic` accepts the position, `InvalidAccountData` otherwise; not
  composed with those extractions.
- The four `num::u256` limb loops over `iter_mut().enumerate()` as the program writes them (in
  `checked_add`, `checked_sub`, `checked_mul_u64` and the division): the Lean that Aeneas generates
  for them does not typecheck against the Aeneas library of the same release, and the statements
  of `Interface/U256Ops.lean`, `Interface/LiveLiability.lean`, `Interface/ConvertWide.lean` and
  `Interface/ConvertCallers.lean` are proven on the same loops written over `0..4` (`NOTES.md`,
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
  them: their theorems are about the index form of `NOTES.md`, section 4, item 7.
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
  refuses, and the statements of `Interface/BucketRing.lean` take them as given (a plan whose issue
  index is outside the ring makes the applier stop at the issue cell, as
  `Interface/RingPlanTotal.lean` and `Interface/RingDecreaseTotal.lean` state). The statements of
  `Interface/BucketApply.lean`
  as written there still take the ring applier's answers as hypotheses; `Interface/BucketRing.lean`
  restates them with its answer.
- The statements of `Interface/SettlerExpiry.lean`, `Interface/Incident.lean`,
  `Interface/BucketApply.lean` and `Interface/ExpireRewards.lean` as written there still assume that
  the margin encoder returns on every margin (and the last, that `atoms_debit_ceil_wide` returns);
  `Interface/MarginEncoder.lean`, `Interface/BucketRing.lean` and `Interface/ExpireExact.lean`
  restate them without.
- That the forms of `MarketSolvencyVNext::validate_intrinsic`, `PositionVNext::validate_intrinsic`
  and `MarketSolvencyVNext::decode` (`state/accounts.rs:721`, `:948`, `:615`) answer what the Rust
  bodies answer: read, and tested on 10 million inputs per body, not proven (`NOTES.md`, section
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
  on it, `validate_intrinsic` being the model of `NOTES.md`, section 4, item 8.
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
  hand-written model (`NOTES.md`, section 5, item 146): the wrapper is not translated into a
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
- The library functions that the chains reach are modelled by hand (`NOTES.md`, section 5, item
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
hand-written model, written from its text in the types of the premium's extraction (`NOTES.md`,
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
  byte (`NOTES.md`, section 5, item 149).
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
`Classical.choice`, `Quot.sound` only, on the 183 theorems of the five axiom checks (`NOTES.md`,
section
5, item 152).

## At the release commit 5b65de6c: functions stated on a length or no-overflow premise, on every
input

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
  `contributor_ring_slot` and `classic_live_depth` (`oracle/evidence.rs:307`, `:174`, `:189`,
  `:269`,
  `:310`, `:369`, `:396`) are stated for every input in `Interface/OracleEvidenceTotal.lean`
  (`Total`, against `Spec/OracleEvidenceTotal.lean`), and proven on the extraction of
  `oracle/evidence.rs`. Outside the domains of their earlier statements the extracted function fails
  as the Rust code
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
  agrees with `Interface/Liveness.lean` (`Total.*_inside`, `Total.u64_at_short`,
  `Total.i64_at_short`);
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
automatically from the Rust by an unverified translator (`NOTES.md`, section 7):

| Function | Statement (`Shared/Interface/`) | Headline theorems (`Shared/Headline/`) |
|---|---|---|
| `hashes::feed_policy_hash` (hashes.rs:4) | on every input, the result is `to_bytes` of `hashv` on six parts: the 27 bytes `COLADA_MIMIR_V1_FEED_POLICY`, the Mimir program, the registry, the feed, the generation and the configuration, in this order (`Hashes.Refines`) | `inputs_eq_of_preimage_eq`: parts with the same concatenated bytes, the generations of the same length, come from the same five inputs; `inputs_eq_or_collision`: two equal results computed with generations of the same length come from the same five inputs, or the digest gives the same 32 bytes for two different concatenated parts (a collision of SHA-256); `binds` states the same under a hypothesis that the digest is injective, false for any 32-byte digest that returns on every input (`not_injective_of_total`): it is not counted among the theorems that hold with no hypothesis |
| `terminal_proof::validate_lifecycle` (terminal_proof.rs:130) | with at least 10 market bytes, 364 runtime bytes and 227 view bytes, the function returns its specification `validateLifecycle`; on any data, an `Ok` means the test passed (`TerminalProof.Refines`); on every input, the first read past the end of a slice, in the order of the Rust, or else `validateLifecycle` (`TerminalProofTotal.LifecycleOutcome`) | `ok_bytes` (any data: the market's byte 9 is 4; the runtime's bytes 9, 360, 361, 362 and 363 are 2, 6, 3, 0 or 2, and 3; the view's bytes 9 and 226 are 4 and 3; the obligations are zero), `ok_iff`, `err_code` (75 for the wrapper, 60 for the matcher) |
| `retirement_proof::flat` (retirement_proof.rs:10), with its helper `zero` (retirement_proof.rs:4) | on any data, `flat` returns its specification `flat` and `zero` returns `zeroRange` (`RetirementProof.Refines`); `flat_true_iff` (`Shared/Props/`) lists the 30 tests of `flat` in the order of the Rust: the seven account sizes, the bytes at index 9 and the solvency byte 228, 14 zero ranges, the `u16` at margin bytes 241 and 242 at most 2500, the `D2Q6S001` marker and the eight pool ranges of `(392..584).step_by(24)` | `flat_total` (on any data, a value: no panic), `flat_iff`, `flat_lengths`, `flat_pool_slots` (the pool bytes 392 + 24 k to 399 + 24 k, k < 8, are zero), `flat_marker` (with the marker at solvency bytes 600 to 607, the solvency bytes 608 to 631 are zero), `zero_iff` |

`hashv` is opaque: the theorems hold whatever it returns. One statement, `binds`, assumes the digest
injective; that hypothesis is false for any 32-byte digest that returns on every input, so `binds`
states nothing about the program. `inputs_eq_or_collision` is the statement with no hypothesis on
the digest.

# Details of the trust statement

The sections below give, item by item, the hand models, the choices in the `Interface/`
statements and the limits that `TRUST.md` summarises; each item names the source commit it was
checked at.


Every theorem about the Rust is proven on a model extracted automatically from the Rust by an
unverified translator (Charon and Aeneas, nightly 2026-11-25). No theorem here is about the deployed
program as a whole. A theorem holds for the Rust crate `colada-engine` at the program candidate
d8a4d29f, as far as every point below is faithful. The theorems of section 5, items 93 to 99 and
101, hold for the same crate at the program source f1d121a7 (engine tree 7da52968), as far as every
point of those items is faithful. Item 100 holds for a copy of that source with one edit of
`accounting/close.rs`. The theorems of section 5, items 102 to 109, hold for the same crate at the
release commit 5b65de6c (engine tree 35112c97), as far as every point of those items is faithful.
Section 5, item 18, says how each extraction was taken again at 65ad1449, and items 25 to 29 how at
d8a4d29f. Section 7 says the same for the Rust crate `colada-shared` at the program candidate
edba36ea.

The census of `README.md` counts, row by row, what holds for the same crate at the release commit
5b65de6c (engine tree 35112c97): of its 543 functions, 247 proven, 295 proven on shared models of
Rust `core`, 1 for a stated domain, 0 under a stated hypothesis, 0 on a hand-written model, 0 one
direction, 0 on a rewritten form and 0 not proven.

### 1. Two layers

- **This repository**: the specifications (`Spec/`, `ColadaEngine/Spec/`), their properties
  (`Props/`, `ColadaEngine/Proofs/`), the statements about the extracted functions (`Interface/`)
  and the headline theorems derived from them (`Headline/`). Lean checks all of it here, with
  `scripts/check.sh`.
- **The overlay**, kept outside this repository next to the Rust source: the Lean code Aeneas
  generates from the Rust, the hand models of section 3 and 4, the proofs that relate each extracted
  function to its specification, and one `Instances/<Island>.lean` per island of `Interface/`. Each
  Instance sets the fields of `Model` to the extracted functions and proves `Refines` for them; it
  also restates some headline theorems directly on the extracted functions. The overlay's gate
  builds every module one at a time and refuses `sorry`, an `axiom` declaration and `native_decide`
  in every file it uses, the generated files and the hand models included. Run over the whole
  overlay on 2026-11-30: 315 modules, 373 files, exit 0; the counts of theorems that follow are from
  that run. The 1,802 theorems of the 117 `module` equality proof files and the 235 theorems of the
  60 Instances use the three standard axioms (see section 2).
- **The axiom check of the census** (2026-12-01, on the build of this repository with the private
  overlay). For each row of the census, a program loads the module of its cited theorem with the
  modules it imports, private parts included, and collects the axioms of the theorem with its proof,
  as `#print axioms` does; for an instance of a `Refines` statement, the fields the row rests on are
  read one by one. 522 theorems in 217 modules: the only axioms reached are `propext`,
  `Classical.choice` and `Quot.sound`. The same program prints each statement and lists its
  premises, the declarations without a body and the bodies written by hand in the closure of the
  function it is about; the column of each row in the census of `README.md` is computed from that
  list, and the rows where it differs from an earlier reading were decided by reading the printed
  statement. The overlay also keeps 9 files of extractions where Aeneas failed on a body, whose
  generated code has a `sorry`. They are kept as records; no module that a counted function relies
  on imports them.
- **Hand models of engine bodies.** A row whose chain reaches a body written by hand for a function
  of the engine, with no proven equality to the extracted body, is counted apart, in the column "On
  a hand-written model" of the census (0 at 5b65de6c). A body written by hand for a function of
  Rust's `core` library is allowed in the proven columns only when it is proven equal to the one
  shared model of that function (section 3).

A reader of this repository alone checks that the headline theorems follow from the `Refines`
statements and that the properties hold for the specifications. The overlay checks the Lean
translation against the stated contract: that the Lean extracted from the Rust satisfies the
`Refines` statements, as each row of the census qualifies it.

### 2. Tools

- **Lean** v4.36.0 (`lean-toolchain`), **Mathlib** at the revision of `lake-manifest.json`, and the
  **Aeneas Lean library** of the release `nightly-2026.11.25-fb44cb4`. The axioms used are
  `propext`,
  `Classical.choice` and `Quot.sound` (`scripts/axioms.sh` prints them for every theorem).
- **Charon and Aeneas** of the same release, with Rust `nightly-2026-09-17` for Charon. They are not
  verified. The theorems rely on them to render the Rust semantics: integer overflow becomes a
  `fail`, `as` casts wrap, `>>` on a signed value is arithmetic, an index out of range panics, and a
  loop becomes a fixpoint.
- **The Aeneas library models of Rust primitives**: checked arithmetic, casts, `clamp`,
  `Option::ok_or`, `?`, `map_err`, `to_le_bytes` and `from_le_bytes`, `copy_from_slice` (the source
  when the lengths agree, a panic otherwise), range indexing and its write-back. One known
  difference: the library's `checked_rem` returns `Some` for `MIN % -1`, where Rust returns `None`.
  Its one use, in `div_i128_floor`, comes after `checked_div` on the same operands, which returns
  `None` for `MIN / -1`.
- **The post-processing** of the generated Lean: it qualifies `read_discriminant`; it renames the
  parameters that shadow a declared name (`error` to `error1`, `secure` to `secure1`); it gives the
  Rust type `Bool` to a `let b ← if …` whose value is later negated, which Lean would elaborate as
  a `Prop`; and, when two `FnOnce` implementations of function items get the same Lean name (Aeneas
  names them after the trait, and prints "Name clash detected"), it renames each one after its
  function, read from its doc comment, at its definition and at each use site, where the function
  item is the one passed to `ok_or_else`. The last rule renames definitions in three extractions at
  65ad1449: `CandOpen` (7), `Exit1` (4) and `Ring65b` (6). These rules rename or annotate; they
  change no logic.

- `Props/OracleStored.lean` decides finite tables with `decide` (masks below 8 or 256, at most 3
  present cells), with `maxRecDepth 20000` and, on one table, `synthInstance.maxSize 4096` and
  `synthInstance.maxHeartbeats 400000`; the kernel checks each decision (no `native_decide`).

- `Props/OracleComposite.lean` and `Props/OracleEvidenceLayout.lean` import their specification only
  (core Lean, no Mathlib); `Headline/OracleEvidenceLayout.lean` combines
  `Props/OracleEvidenceLayout.lean` with `Interface/OracleEvidence.lean`.

- `Props/OracleFrontier.lean` decides two finite statements with `decide` (the one-bit masks below
  32, the indices below 64 whose power of two is below 32), with `maxRecDepth 8000`; the kernel
  checks each decision (no `native_decide`).

- `Headline/OracleFrontier.lean` proves the 25 rule names distinct (`ruleStr_inj`) from
  `ruleOfBytes_nameBytes`, decided with `decide +kernel`: the kernel computes the UTF-8 bytes of the
  25 string literals and compares them (no `native_decide`; `#print axioms` lists no axiom for it).
  The bytes of a `&'static str` literal are those of the string by `toStr_bytes`, proven from the
  definitions of `toStr` and `ByteArray.toList`.

- `Props/OracleEvidence.lean` imports the specification only (core Lean, no Mathlib); the headline
  theorems of `Headline/OracleEvidence.lean` combine it with `Interface/OracleEvidence.lean`.

- **Re-indented decoders.** The extracted decoders of the matcher market and runtime records of
  `state::matcher` at d8a4d29f (stated in `Interface/MarketCodec.lean` and
  `Interface/RuntimeCodec.lean`) are re-indented before Lean reads them. Aeneas prints with a margin
  of 78 columns and a maximum indent of 68; past column 68 every token goes on its own line at
  column 68, which Lean's layout-sensitive parser reads with the wrong nesting. A script prints the
  same tokens again with 2 columns per nesting level. Checked: the file with all spaces, tabs and
  line ends removed is the same before and after (MD5 `2cdd188d…` for the market record, `2901d7a3…`
  for the runtime record), and every line-start token (`let`, `match`, `|`, `if`, `else`) that the
  original has below column 60 keeps its column. What is trusted: that the re-indented text is read
  with the nesting Aeneas printed.

- **One Charon option for one extraction.** The extraction of
  `normalize_mimir_price_x64`, `normalize_mimir_price_x64_ceil` and `pow10_u128` at 5b65de6c is
  taken with Charon's option `--inline-anon-consts` (with `--preset=aeneas`, as every extraction).
  The option places the body of an anonymous constant, here the constant Rust promotes for
  `-MIMIR_PRICE_EXPONENT_ABS_MAX..=MIMIR_PRICE_EXPONENT_ABS_MAX` (route.rs:39), at its use, as a
  local value. Charon's documentation of the option states that this is unsound for a promoted
  constant used with a `'static` lifetime; at route.rs:39 the constant's only use is the `&self`
  of `RangeInclusive::contains` within the function (read from the Rust, not proven). In this
  extraction the option removes exactly that constant and its initializer: every other global and
  function of the LLBC is the same as without the option. `RangeInclusive::new` is the Aeneas
  library's own definition (`Aeneas/Std/Core/Iter.lean`: the range with `exhausted` false); the
  library model of `core::panicking::panic_const::panic_const_neg_overflow` that the extraction
  without the option declared is not used.

### 3. Hand models of library functions

Aeneas leaves some Rust library functions without a model. Each is modelled by hand in the overlay,
from the Rust standard library documentation; the overlay quotes the documentation sentence next to
each model. Per extraction:

| Extraction | Models | Rust functions |
|---|---:|---|
| `quote` | 10 | `From<u16> for i64`, `TryFrom<i128> for i64`, `TryFrom<i128> for u64`, `i64::unsigned_abs`, `i128::checked_shl`, `u128::checked_shl`, `u16::saturating_mul`, `u64::abs_diff`, `Option::map_or`, `Result::is_ok_and` |
| `funding`, `num::i128` | 4 | `From<u64> for i128`, `i64::saturating_abs`, `i128::checked_neg`, `i128::checked_shl` |
| `margin` | 2 | `TryFrom<u128> for u64`, `RangeInclusive::contains` |
| `pnl` | 7 | `From<u64> for i128`, `TryFrom<i128> for i64`, `TryFrom<i128> for u64`, `i64::unsigned_abs`, `i128::abs_diff`, `i128::checked_neg`, `u64::abs_diff` |
| `oracle::route`, predicates | 7 | `TryFrom<u128> for u64`, `i32::unsigned_abs`, `u64::abs_diff`, `RangeInclusive::contains`, `Option::map_or`, `Option::and_then`, `Result::and_then` |
| `oracle::route`, Mimir normalisation | 2 | `RangeInclusive::contains`, `Option::ok_or_else` |
| `oracle::route`, other functions | 7 | `FnOnce::call_once` for `Into::into`, `TryFrom<u128> for u64`, `u128::saturating_mul`, `Option::transpose`, `PartialEq` for `Option`, `eq` and `ne` for pairs |
| `oracle::route`, robust cap | 0 | — |
| `accounting::pool` | 2 | `TryFrom<u128> for u64`, `Option::and_then` |
| `exposure` | 1 | `TryFrom<u128> for u64` |
| `secure`, step and breaker | 2 | `u128::abs_diff`, `RangeInclusive::contains` |
| `convert`, functions without `U256` | 1 | `Option::and_then` |
| `state::{orders, cross, matcher}` codecs | 7 | `eq` and `ne` of a slice with an array, `Option::ok_or_else`, `Option::and_then`, `Result::ok`, `slice::Iter::any`, `slice::Iter::all` |
| `session` | 10 | `TryFrom<u128> for u16`, `TryFrom<u64> for i64`, `TryFrom<u128> for i64`, `TryFrom<i128> for u128`, `i128::checked_neg`, `u128::saturating_mul`, `Option::and_then`, the `?` operator on `Option` (`branch`, `from_residual`), `Result::ok` |
| `session` conversions (`as_i64`, `as_i64_u128`, `legit_metric_values`) | 2 | `TryFrom<u64> for i64`, `TryFrom<u128> for i64`, in the form of section 5, item 10 |
| `cross`, at d8a4d29f | 0 | — |
| `state::accounts` helpers | 4 | `RangeInclusive::contains`, `Option<&T>::copied`, `PartialEq` for `Option`, `slice::Iter::all` |
| `oracle::admission`, budget and quality marker | 2 | `Option::ok_or_else`, `PartialEq` for `Option` |
| `oracle::admission`, readers and ticker | 6 | `u8::is_ascii_uppercase`, `u8::is_ascii_digit`, `RangeInclusive::contains`, `Option::and_then`, `Result::ok`, `slice::Iter::all` |
| `oracle::liveness`, `t1` | 1 | `eq` of a slice with an array |
| `oracle::liveness`, helpers | 1 | `slice::Iter::all` |
| candidate c28dc4d3, open cost and pool fee | 6 | `TryFrom<u128> for u64`, `TryFrom<i128> for u64`, `i64::unsigned_abs`, `RangeInclusive::contains`, `Option::ok_or_else`, `Option::and_then` |
| program candidate 006d4f53, `accounting::solvency::step_side` | 2 | `Option::as_mut` (the option, and the write-back of the updated option into its place), `Option::ok_or_else` |
| program candidate 006d4f53, `state::episode` readers | 0 | — |
| program candidate 006d4f53, `secure`, step and breaker | 2 | `u128::abs_diff`, `RangeInclusive::contains` |
| program candidate 006d4f53, `quote` | 11 | the 10 of `quote` at 8f7606dd, and `TryFrom<u128> for u64` |
| program candidate 006d4f53, `pnl` | 7 | the 7 of `pnl` at 8f7606dd |
| program candidate 3131d3ec, `accounting::ring` (`plan_trader_ring`, `advance_trader_ring`) | 1 | `Option::ok_or_else` |
| program candidate 3131d3ec, `num::u256` (7 functions) | 0 | — |
| program candidate 65ad1449, `net_exposure_within_limit` | 0 | — |
| program candidate 65ad1449, `accounting` exit functions (16 functions) | 3 | `TryFrom<u128> for u64`, `i64::unsigned_abs`, `Option::ok_or_else` |
| program candidate 65ad1449, `accounting::ring` taken whole | 2 | `Option::ok_or_else`, `Option::and_then` |
| program candidate 65ad1449, `validate_protective_settlement_timeout_vnext` | 1 | `Option::is_none_or` |
| program candidate d8a4d29f, `point_value_cmp`, `net_exposure_above_floor_allowed` | 2 | `Ord` for `[T; N]` (`cmp`: the elements compared in order with `T`'s `cmp`), `PartialEq` for `Ordering` (`eq`) |
| program candidate d8a4d29f, close rewards of `accounting::liquidation` (5 functions) | 0 | — |
| program candidate d8a4d29f, settler rewards and closeout of `accounting::liquidation` (5 functions) | 5 | `Option::ok_or_else`, `Option::and_then`, `Option::filter` (`None` stays `None`; `Some(t)` stays when the predicate answers `true`, else `None`), `PartialEq` for `Option`, `Result::ok` |
| program candidate d8a4d29f, bucket appliers and terminal entry of `accounting::{close, terminal}` (4 functions) | 3 | `TryFrom<u128> for u64`, `i64::unsigned_abs`, `Option::ok_or_else` |
| program candidate d8a4d29f, solvency checks of a full close of `accounting::solvency` | 2 | `RangeInclusive::contains`, `Option::ok_or_else` |
| program candidate d8a4d29f, `terminal_finalize_economic_position` | 0 | — |
| program candidate d8a4d29f, position shape, contribution and 192-bit helpers of `accounting::solvency` (5 functions) | 4 | `TryFrom<i128> for u64`, `i64::unsigned_abs`, `i128::unsigned_abs` (the absolute value, which always fits `u128`), `RangeInclusive::contains` |
| program candidate d8a4d29f, `num::u256` operations with limb loops and `num::q64` products (8 functions, section 4, item 6) | 2 | `PartialEq` for `Ordering` (`eq`), `slice::Iter::rposition` (the predicate called on the items from the last one until it answers `true`; the index of that item from the front, or `None`) |
| program candidate d8a4d29f, live liability of `accounting::solvency` and `candidate_open_allocation` (9 functions, the `num::u256` loops as in section 4, item 6) | 11 | `PartialEq` for `Ordering` (`eq`), `TryFrom<i128> for u64`, `i64::unsigned_abs`, `i128::unsigned_abs`, `RangeInclusive::contains`, `Option::as_mut`, `Option::ok_or_else`, `Option::and_then`, `Option::or_else` (the option when it holds a value, otherwise the closure's answer), `Result::or` (the `Ok` value, otherwise the second result), `slice::Iter::rposition` |
| program candidate d8a4d29f, the nine `convert` functions through `U256`, the two secure fills and four callers (15 functions, the `num::u256` loops as in section 4, item 6; section 5, item 48) | 11 | `PartialEq` for `Ordering` (`eq`), `TryFrom<u64> for u16`, `TryFrom<u128> for u64`, `RangeInclusive::contains`, `Option::and_then`, `Option::filter`, `PartialEq` for `Option`, `Result::ok`, `Result::map_or` (the function applied to the `Ok` value, otherwise the default), `Result::and_then`, `slice::Iter::rposition` |
| program candidate d8a4d29f, `candidate_decrease_position` | 9 | `TryFrom<u64> for i64`, `TryFrom<i128> for u64`, `i64::unsigned_abs`, `i64::signum`, `i128::checked_div_euclid`, `i128::checked_rem_euclid`, `RangeInclusive::contains`, `Option::ok_or_else`, `Option::and_then` |
| program candidate d8a4d29f, `apply_live_decrease_position_plan` | 10 | the nine of `candidate_decrease_position` and `TryFrom<u128> for u64` |
| program candidate d8a4d29f, `candidate_increase_position` | 7 | `TryFrom<i128> for u64`, `i64::unsigned_abs`, `i128::checked_div_euclid`, `i128::checked_rem_euclid`, `RangeInclusive::contains`, `Option::ok_or_else`, `Option::and_then` |
| program candidate d8a4d29f, `candidate_funding_accrual_vnext` | 6 | `From<u64> for i128`, `TryFrom<i128> for i16`, `i64::saturating_abs`, `i128::checked_shl`, `RangeInclusive::contains`, `Option::ok_or_else` |
| program candidate d8a4d29f, `candidate_accept_joint_observation_secure_vnext` (on the extraction of the funding accrual, section 5, item 49) | 7 | the six of `candidate_funding_accrual_vnext` and `Clone` for `Option` |
| program candidate d8a4d29f, `candidate_enter_terminal_observation_only_vnext` | 2 | `Option::ok_or_else`, `Clone` for `Option` |
| program candidate d8a4d29f, `candidate_refresh_closeout_capacity_vnext` | 2 | `Clone` for `Option`, `PartialEq` for `Option` |
| program candidate d8a4d29f, the two terminal freezes of `accounting::terminal` | 2 | `Clone` for `Option`, `Option::ok_or_else` |
| `accounting::ring` at d8a4d29f, with the `accounting/mod.rs` functions the claim calls | 6 | `From<u64> for i128` and `Option::ok_or_else`, word for word the models of item 48's extractions, and through the extraction of the conversions it extends: `PartialEq` for `Ordering`, `TryFrom<u128> for u64`, `Option::and_then`, `slice::Iter::rposition` |
| `accounting::liquidation` at d8a4d29f with the margin encoder (item 53) | 10 | `Option::ok_or_else`, word for word item 48's model; `Option::ok_or` and `Try::branch` on a mutable reference at the two call sites of the byte writers (`okOrBack`, `branchBack`), word for word as in the earlier extractions; and through the private overlay: `PartialEq` for `Ordering` and for `Option`, `Option::and_then`, `Option::filter`, `Result::ok`, `Result::and_then`, `slice::Iter::rposition` |
| The bucket appliers and the terminal entry at d8a4d29f with the ring applier and the margin encoder (item 55) | 6 | `i64::unsigned_abs`, word for word `Exit4`'s; `Option::ok_or_else`, `TryFrom<u128> for u64` and `Option::and_then`, word for word item 48's; `okOrBack` and `branchBack` as in the row above (with their rows) |
| The terminal finalize of a position at d8a4d29f with the position encoder (item 56) | 3 | `RangeInclusive::contains` (in `validate_locked_fee_bps`), and `Option::ok_or` and `Try::branch` on a mutable reference at the two call sites of the byte writers (`okOrBack`, `branchBack`), word for word the |
| The funding accrual at d8a4d29f with the solvency encoder (item 57) | 11 | the six of `candidate_funding_accrual_vnext` (`From<u64> for i128`, `TryFrom<i128> for i16`, `i64::saturating_abs`, `i128::checked_shl`, `RangeInclusive::contains`, `Option::ok_or_else`), word for word; and through the private overlay, word for word the: `Option<&T>::copied`, `PartialEq` for `Option`, `slice::Iter::all`, and `Option::ok_or` and `Try::branch` on a mutable reference (`okOrBack`, `branchBack`); `Iterator::all` (the trait's default method) is declared with no body, as in the extraction, and is never called |
| The observation-only terminal entry at d8a4d29f with the solvency encoder (item 58) | 7 | the two of `candidate_enter_terminal_observation_only_vnext` (`Option::ok_or_else`, `Clone` for `Option`), word for word; and through the private overlay, word for word the five, as in the row above |
| The joint-observation acceptance at d8a4d29f with the solvency encoder (item 59) | 8 | the three of `candidate_accept_joint_observation_secure_vnext`: `RangeInclusive::contains` and `Option::ok_or_else`, the declarations of the private overlay (the same text), and `Clone` for `Option`, word for word the model of the row above; and through the private overlay, word for word the five, as in the rows above |
| The extractions of its rewritten forms of the two `validate_intrinsic` (section 4, item 8), on the copies of the position and solvency extractions of items 56 to 59 | 3 | `TryFrom<i128> for u64` and `i64::unsigned_abs` for the position, `RangeInclusive::contains` for the solvency, word for word the models of its forms extractions |
| program candidate d8a4d29f, solvency and joint observation codecs of `state::accounts` | 5 | `Option<&T>::copied`, `PartialEq` for `Option`, `slice::Iter::all`, `Option::ok_or` on an `Option<&mut T>` and `Try::branch` on a `Result<&mut T, E>`, the last two with the backward function Aeneas expects |
| program candidate d8a4d29f, position codec of `state::accounts` | 6 | `RangeInclusive::contains`, `Option<&T>::copied`, `PartialEq` for `Option`, `slice::Iter::all`, `Option::ok_or` on an `Option<&mut T>` and `Try::branch` on a `Result<&mut T, E>`, the last two with the backward function Aeneas expects |
| copy of d8a4d29f with the forms of section 4, item 1: the solvency validation | 1 | `RangeInclusive::contains` |
| copy of d8a4d29f with the forms of section 4, item 1: the position validation | 2 | `TryFrom<i128> for u64`, `i64::unsigned_abs` |
| `state::{reward, cross, orders}` codecs, at d8a4d29f (cross allocation and order intent at 14ee7551) | 5 | `slice::Iter::any`, `PartialEq` for `Option`, `eq` and `ne` of a slice with an array, `RangeInclusive::contains` |
| `state::matcher` position readers, at 14ee7551 | 8 | `PartialEq` for `Option`, `eq` and `ne` of a slice with an array, `Option::ok_or_else`, `Option::and_then`, `Result::ok`, `slice::Iter::all`, `Option<&T>::copied` |
| program candidate d8a4d29f, `oracle::composite` (17 functions, extracted from the source form of section 4) | 12 | `PartialEq<[U; N]> for [T]` (a slice with an array), `IntoIterator for [T; N]` (`into_iter`), `array::IntoIter::next`, `Iterator::any`, `RangeInclusive::contains`, `Option::map_or`, `Option::ok_or_else`, `Option::and_then`, `Option<&T>::copied`, `PartialEq` for `Option`, `Result::ok`, `Result::map_or` |
| program candidate d8a4d29f, readers, caps, `span` and `meet` of `oracle::caps` (11 functions) | 4 | `TryFrom<i64> for u32`, `u128::saturating_mul`, `Option::and_then`, `Result::ok` |
| program candidate d8a4d29f, `caps::sampled_floor_usdc` and `caps::overlap` (on the forms of the source of section 4) | 5 | `u128::pow`, `Option::is_none_or`, `PartialEq` for `Option` (`eq`), `PartialEq` for `(U, T)` (`eq` and `ne`, field by field) |
| program candidate d8a4d29f, `admission::feed_depth_usd` and `admission::live_cap`, with `evidence::classic_live_depth` and `evidence::layout` (on the forms of the source of section 4) | 11 | `u64::checked_shl`, `u128::pow`, `Option::ok_or_else`, `Option::and_then`, `Result::ok`, `PartialEq<[U; N]> for [T]` (`eq`: `false` on a length other than `N`, otherwise element by element in order; `ne`: its negation), `Iterator::any` (`next` until `None`, then `false`, or until the closure returns `true`, then `true`), `RangeInclusive::contains`, `PartialEq` for `Option` (`eq`), `Result::is_err` |
| program candidate d8a4d29f, `route::generation` (on the form of the source of section 4) | 1 | `Option::ok_or_else` |
| program candidate d8a4d29f, `route::activation_depth_quote_e6` (the `num::u256` loops as in section 4, item 6) | 4 | `PartialEq` for `Ordering` (`eq`), `slice::Iter::rposition`, `u64::checked_pow`, `RangeInclusive::contains` |
| program candidate d8a4d29f, `liveness::{carried_shape, validate_degraded, classify, t2}` | 6 | `PartialEq<[U; N]> for [T]` (`eq`: `false` on a length other than `N`, otherwise element by element in order), `IntoIterator for [T; N]` (`into_iter`: the elements in order), `Iterator::next` for `array::IntoIter` (the next element not yet yielded; the iterator is modelled as the list of the elements not yet yielded), `RangeInclusive::contains`, `Result::unwrap_or_else` (the `Ok` value, or the closure called once on the `Err` value), `slice::Iter::all` |
| program candidate d8a4d29f, margin codec of `state::accounts` (`MarketMarginVNext::encode`, `decode` and `validate_intrinsic`) | 6 | `Option::and_then` (the closure's answer on the value when the option holds one, otherwise `None`), `Option<&T>::copied`, `PartialEq` for `Option`, `slice::Iter::all`, `Option::ok_or` on an `Option<&mut T>` and `Try::branch` (the `?` operator) on a `Result<&mut T, E>`, the last two with the backward function Aeneas expects (forward: the library function; backward: the value given back through the option or the result when it holds one, otherwise the option or the result unchanged) |
| program candidate d8a4d29f, owner bucket codec of `state::accounts` (the six `OwnerBucketTraderVNext` encoders and decoders, `read_u64_array` and `write_u64_array`) | 5 | `Option<&T>::copied`, `PartialEq` for `Option`, `slice::Iter::all`, `Option::ok_or` on an `Option<&mut T>` and `Try::branch` on a `Result<&mut T, E>`, the last two with the backward function Aeneas expects |
| program candidate d8a4d29f, `state::accounts` byte writers, readers and checks (20 functions) | 5 | `Option<&T>::copied`, `PartialEq` for `Option`, `slice::Iter::all`, `Option::ok_or` on an `Option<&mut T>` and `Try::branch` (the `?` operator) on a `Result<&mut T, E>`, the last two with the backward function Aeneas expects (forward: the library function; backward: the value given back through the option or the result when it holds one, otherwise the option or the result unchanged) |
| program candidate d8a4d29f, `oracle::evidence` (12 functions, on the source forms of section 4) | 16 | `eq` and `ne` of a slice with an array, `eq` of a borrowed slice with an array, `bool::then_some`, `TryFrom<i64> for u32`, `Iterator::any`, `u64::count_ones`, `u64::checked_shl`, `u128::saturating_mul`, `RangeInclusive::contains`, `Option::is_none_or`, `Option::ok_or_else`, `Option::and_then`, `PartialEq` for `Option`, `Result::is_err`, `Result::ok` |
| program candidate d8a4d29f, the 11 functions of `accounting/mod.rs` (on the extraction of section 5, item 48, the `num::u256` loops as in section 4, item 6) | 5 | `PartialEq` for `Ordering` (`eq`), `TryFrom<u128> for u64`, `slice::Iter::rposition`, the three of the conversions' extraction (section 5, item 48), and `From<u64> for i128` (zero extension) and `Option::ok_or_else`, word for word as in the extraction of `candidate_funding_accrual_vnext` (definitions only, no axiom). Aeneas also declares the trait default `Iterator::rposition`, which no function of the extraction calls; it has no model and no theorem uses it. |
| program candidate d8a4d29f, `reserved_tail_is_zero` of `state::feed_oi` | 1 | `slice::Iter::all` |
| program candidate d8a4d29f, episode record of `state::episode` (4 functions) | 5 | `eq` and `ne` of a slice with an array, `From<u64> for i128`, `Option::and_then`, `slice::Iter::any` |
| program candidate d8a4d29f, `TerminalEconomicPrestate::capture` of `state::matcher` | 0 | — |
| program candidate d8a4d29f, matcher market record of `state::matcher` (2 functions) | 6 | `eq` and `ne` of a slice with an array, `Option::ok_or_else`, `Option::and_then`, `Result::ok`, `slice::Iter::all` |
| program candidate d8a4d29f, matcher runtime record of `state::matcher` (2 functions) | 6 | the six of the matcher market record |
| program candidate d8a4d29f, `candidate_open_allocation_with_pool_fee` and `candidate_increase_allocation_with_pool_fee`, with the declarations their extraction adds to that of section 5, item 48 (section 5, the item on the Open fee) | 3 | `TryFrom<i128> for u64`, `i64::unsigned_abs`, `Option::ok_or_else`, word for word the models of the extraction of `candidate_increase_position`; and, through item 48's extraction (with its row): `PartialEq` for `Ordering`, `TryFrom<u128> for u64`, `RangeInclusive::contains`, `Option::and_then`, `Result::and_then`, `slice::Iter::rposition` |
| program source f1d121a7, `plan_live_close` and `plan_live_close_full` with the five helpers (section 5, item 93) | 6 | `TryFrom<i128> for u64`, `i64::unsigned_abs`, `i128::unsigned_abs`, `Option::as_mut`, `Option::or_else`, `Result::or`, word for word the models of the extraction in the private overlay (the row of the live liability and `candidate_open_allocation`); the other library functions are declared by the two bases, with their rows |
| program source f1d121a7, `plan_live_decrease` (item 93) | 4 | `TryFrom<u64> for i64`, `i64::signum`, `i128::checked_div_euclid`, `i128::checked_rem_euclid`, word for word the models of the extraction of `candidate_decrease_position`; the others through the layers below it. `PositionVNext::encode` is an `opaque` constant (item 96) |
| program source f1d121a7, `plan_terminal_collect_vnext` (item 93) | 0 | — (every library function it calls is declared by the layers below it) |
| program source f1d121a7, `plan_terminal_finalize_vnext` with its three helpers (item 93) | 0 | — (the same) |
| program source f1d121a7, `plan_live_decrease` with the position encoder (item 101) | 3 | `RangeInclusive::contains` (in `validate_locked_fee_bps`), and `Option::ok_or` and `Try::branch` on a mutable reference at the two call sites of the byte writers (`okOrBack`, `branchBack`), word for word the; `PositionVNext::validate_intrinsic` is the model of section 4, item 8 |
| release commit 5b65de6c, the crowd premium of `accounting::solvency` (`crowd_premium_quote_e6`, `crowd_premium_quote_e6_at`, the seven limb functions, `point_value_cmp` and `empty_live_book`, section 5, item 102) | 3 | `PartialEq` for `Ordering` (`eq`: equality of the variants), `TryFrom<u128> for u64` (the value when it fits 64 bits, else `Err`), `Ord` for 4-tuples (`cmp`: lexicographic, the next component compared only on `Equal`, as `core/src/tuple.rs`) |
| release commit 5b65de6c, the 30 helper functions of `state/` (section 5, items 118 to 122) | 0 | no new model; the chains reach these models already in this table: `slice::Iter::all` and `Option<&T>::copied` (row "solvency and joint observation codecs of `state::accounts`"), `RangeInclusive::contains` (row "the solvency validation"), `TryFrom<i128> for u64` and `i64::unsigned_abs` (row "the position validation"), `Option::and_then`, `Option::ok_or_else` and `Result::ok` (row "`state::{orders, cross, matcher}` codecs"); each copy these chains reach is proven equal to the shared model in `Shared/RustCore` (section 5, item 122) |
| `oracle::route`, Mimir normalisation at 5b65de6c (`--inline-anon-consts`) | 2 | `RangeInclusive::contains`, `Option::ok_or_else` |

That is 396 models in the table; the paragraphs at the end of this section describe the models of
further extractions in words. The same Rust function appears in several extractions; its model is
then the same, word for word, except for the two `i64::try_from` models of the session conversions
(section 5, item 10). The extractions taken again at 65ad1449 and at d8a4d29f (section 5, items 18
and 25) keep their models.

The models of `RangeInclusive::contains`, `Option<&T>::copied`, `PartialEq` for `Option` and
`slice::Iter::all` are those of the row `state::accounts` helpers, word for word. `Option::ok_or`
answers as the library's `ok_or`, and its backward function gives back `Some v` for `Ok v` when the
option was `Some`, otherwise the option unchanged; `Try::branch` answers as the library's `branch`
(`Ok v` to `Continue v`, `Err e` to `Break`), and its backward function gives back `Ok v` for
`Continue v` when the result was `Ok`, otherwise the result unchanged. In both extractions
`Iterator::all` (the trait's default method) is declared with no body (`opaque`) and is never
called. The model of `RangeInclusive::contains` of the solvency validation on the copy is that of
the position codec's row, word for word, and those of `TryFrom<i128> for u64` and
`i64::unsigned_abs` are those of the private overlay, word for word. The decoder on the copy uses
the models of the solvency codec's row.

The four extractions of the `state::{reward, cross, orders}` codecs (at d8a4d29f; the cross
allocation and order intent codecs at 14ee7551, section 4) (`CloseRewardVNext`, `CrossBucketVNext`,
`CrossAllocationVNext`, `OrderIntentVNext`) share five library models, copied word for word from the
earlier models of the private overlay and `ProgFunding` (definitions only, no axiom):
`slice::Iter::any`, in the zero-range checks of the four decoders; `PartialEq` for `Option`
(`(Some(l), Some(r))` compares `l` and `r`), in the magic check of `CloseRewardVNext::decode`; `eq`
of a slice with an array (`false` when the slice length is not `N`, otherwise element by element)
and `ne` (its negation), in the magic checks of `CrossBucketVNext::decode`,
`CrossAllocationVNext::decode` and of `header` (orders.rs:386); and `RangeInclusive::contains`
(`start <= item && item <= end`), in the decimals (6..=9) and mint shape (1..=3) checks of
`CrossBucketVNext::encode`.

The extraction of the two position readers of `state::matcher` (at 14ee7551, section 4)
(`PositionAuthorizationLocatorVNext::decode`, `PositionVNext::decode`) uses eight library models,
copied word for word from the earlier models of the private overlay (definitions only, no axiom):
`eq` and `ne` of a slice with an array, in the discriminator check of `header` (matcher.rs:741);
`PartialEq` for `Option`, in the flags check (byte 413) of the locator reader; `Option::ok_or_else`
(`Some(v)` to `Ok(v)`, `None` to `Err(err)`), in `array` (matcher.rs:698) and in the read of the
pending byte (378) of the locator reader; `Option::and_then` (`None` stays `None`, `Some(v)` gives
`f(v)`) and `Result::ok` (`Ok(x)` to `Some(x)`, an error to `None`), in `array`; `slice::Iter::all`,
in `zeros`, the zero-range checks of both readers; and `Option<&T>::copied` (`Some(&x)` to
`Some(x)`), in the reads of bytes 378, 379 and 413 of the locator reader.

The extraction in the private overlay (`--start-from crate::oracle::stored`; it brings
`oracle::caps::read` and `oracle::composite::is_csp`, which `stored.rs` calls) has three library
functions without a model in the Aeneas library: `Option::and_then` and `Result::ok`, modelled word
for word as in the private overlay, and `PartialEq for Option`, word for word as in the private
overlay (definitions only, no axiom).

The 12 models of `oracle::composite` are definitions, with no axiom, with a helper `listEqBy`, the
element by element comparison of two lists. The models shared with earlier extractions are the same
text: the slice-array equality and `listEqBy` of the private overlay, `RangeInclusive::contains` of
the private overlay, `Option::and_then`, `Result::ok` and `PartialEq` for `Option` of the private
overlay, `Option::map_or` of the private overlay, `Option::ok_or_else` of the private overlay,
`Result::map_or` of the private overlay, `Option<&T>::copied` of the private overlay;
`Iterator::any` is `Iterator::all` of the private overlay with the test reversed.

The proofs of `layout` and `classic_live_depth` of `oracle::evidence` use 8 of the 16 models of
`oracle::evidence` (`eq` and `ne` of a slice with an array, `Iterator::any`,
`RangeInclusive::contains`, `Option::ok_or_else`, `Option::and_then`, `PartialEq` for `Option`,
`Result::is_err`), in a copy of that extraction with its namespace renamed.

In the rows of the margin and owner bucket codecs of `state::accounts`, `Option<&T>::copied`,
`PartialEq` for `Option` and `slice::Iter::all` are the models of the row `state::accounts` helpers,
and `Option::and_then` that of the row `accounting::pool`, word for word. In the extraction of the
owner bucket codec, `Iterator::all` (the trait's default method) is declared with no body (`opaque`)
and is never called.

The first three are the models of the row `state::accounts` helpers, word for word; the last two are
those of the margin codec extraction of the overlay, word for word. `Iterator::all` (the trait's
default method) is declared with no body (`opaque`) and is never called.

The extraction in the private overlay (otherwise the same text) has library functions without a
model
in the Aeneas library, modelled word for word as in earlier islands (no axiom): `<[T] as
PartialEq<[U; N]>>::eq` and its `listEqBy` (Real/LivenessT1), `Iterator::all` as default method
(all1/All1/ShFlat), `RangeInclusive::contains` and `Iterator::all` on `slice::Iter` with `scanUntil`
(Real/OracleAdmit), the `?` on `Option` (`branch`, `from_residual`; Real/Session), `PartialEq for
(U, T)` (`eq`, `ne`; Real/RouteRest). `Debug` and `Default` of pairs, used only by the derived
`Debug` and `Default` of `F1Facts`, stay `opaque` constants; no statement uses them.

The 16 models of `oracle::evidence` are definitions, with no axiom, most of them next to the
sentence of the Rust documentation they follow. Two helpers are defined with them: `listEqBy`, the
comparison of two lists element by element in order, stopping at the first `false` (used by the
slice and array equalities), and `ones64`, the number of the 64 low bits of a value that are 1 (used
by `u64::count_ones`). `Iterator::any`, a default method, is modelled through `next` only.

The models of these five rows are the models of the same Rust functions in the rows above, word for
word.

The extractions taken from 88c321dd use the hand models of the extractions they replace, word for
word, with the namespace renamed, except one: `layout_row` of `oracle::evidence` no longer calls
`Iterator::any`, so the extraction of `oracle::evidence` has 15 functions without a model in the
Aeneas library (16 before) and the extraction of `oracle::admission` with `feed_depth_usd` 10 (11
before); the hand model of `Iterator::any` is not used by either.

#### Shared models of Rust `core`

Aeneas does not translate Rust's `core` library. A call to a `core` function that its Lean library
does not define is extracted without a body, and each extraction supplied one by hand (the models
listed above). The extractions call 77 distinct such functions: 75 that the Aeneas library does not
define, and 2 that it defines but that the extractions call on a mutable borrow, where a backward
function is needed (`Option<&mut T>::ok_or`, and `?` on `Result<&mut T, E>`). `Shared/RustCore`
holds one model for 75 of them; each model has:

- a theorem that characterises it for every input: the result in terms of integers for the integer
  functions, one equation per constructor or a closed form for the others;
- a comparison with the Rust standard library: 16,485 calls in `tests/rustcore/vectors.tsv` (the
  integer functions) and 12,351 calls in `tests/rustcore/vectors_adt.tsv` (the models that take
  closures or instances, with fixed closures and `u64` elements), produced by `rustc` 1.98.0 from
  `tests/rustcore/gen.rs` and `tests/rustcore/gen_adt.rs` and compared with the models by
  `scripts/check.sh`; each function is called on edge inputs (0, 1, the extremes, powers of two, the
  failure boundaries, every constructor) and on 200 inputs of a fixed linear congruential generator
  (every input when they are finite and few); no call differs;
- outside this repository, next to the extractions, one theorem per extraction stating that the
  extraction's own copy of the function equals the shared model. All 573 copies are proven equal and
  checked by the kernel; none differs.

What is trusted for these functions: that the characterisation theorem states the documented Rust
behaviour (the theorem is proven; its agreement with Rust is tested on the vectors, not proven), and
that Aeneas calls the `core` function its name says. A row whose chain reaches a hand-written body
only through these copies carries the mark "core models".

| Rust function | Model (`RustCore.`…) | Characterisation | Vectors | Copies proven equal |
|---|---|---|---:|---:|
| `Ord for [T; N]`, `cmp` | `Array.Insts.CoreCmpOrd.cmp` | `_val` | 929 | 1 of 1 |
| `IntoIterator for [T; N]`, `into_iter` | `Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter` | `_eq` | 792 | 3 of 3 |
| `From<u64> for i128` | `I128.Insts.CoreConvertFromU64.from` | `_val` | 391 | 18 of 18 |
| `TryFrom<i128> for i16` | `I16.Insts.CoreConvertTryFromI128TryFromIntError.try_from` | `_val` | 959 | 4 of 4 |
| `From<u16> for i64` | `I64.Insts.CoreConvertFromU16.from` | `_val` | 247 | 2 of 2 |
| `TryFrom<i128> for i64` | `I64.Insts.CoreConvertTryFromI128TryFromIntError.try_from` | `_val` | 959 | 6 of 6 |
| `TryFrom<u128> for i64` | `I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from` | `_val`, `_eq_match` | 583 | 2 of 2 |
| `TryFrom<u64> for i64` | `I64.Insts.CoreConvertTryFromU64TryFromIntError.try_from` | `_val`, `_eq_match` | 391 | 6 of 6 |
| `Into::into` as a closure, `call_once` | `P.Insts.CoreOpsFunctionFnOnceTupleTU.call_once` | `_eq` | 207 | 3 of 3 |
| `PartialEq for (U, T)`, `eq` | `Pair.Insts.CoreCmpPartialEqPair.eq` | `_val` | 281 | 7 of 7 |
| `PartialEq for (U, T)`, `ne` | `Pair.Insts.CoreCmpPartialEqPair.ne` | `_val` | 281 | 7 of 7 |
| `Default for (U, T)` | `Pair.Insts.CoreDefaultDefault.default` | `_val` | 1 | no copy with a body |
| `PartialEq<[U; N]> for &[T]`, `eq` | `Shared0Slice.Insts.CoreCmpPartialEqArray.eq` | `_eq` | 448 | 3 of 3 |
| `PartialEq<[U; N]> for [T]`, `eq` | `Slice.Insts.CoreCmpPartialEqArray.eq` | `_val` | 448 | 18 of 18 |
| `PartialEq<[U; N]> for [T]`, `ne` | `Slice.Insts.CoreCmpPartialEqArray.ne` | `_val` | 448 | 11 of 11 |
| `PartialEq for (V, U, T)`, `ne` | `TupleVUT.Insts.CoreCmpPartialEqTupleVUT.ne` | `_val` | 264 | no copy with a body |
| `Ord for (W, V, U, T)`, `cmp` | `TupleWVUT.Insts.CoreCmpOrd.cmp` | `_val`, `_eq_alt` | 456 | 2 of 2 |
| `TryFrom<i128> for u128` | `U128.Insts.CoreConvertTryFromI128TryFromIntError.try_from` | `_val` | 959 | 1 of 1 |
| `TryFrom<u128> for u16` | `U16.Insts.CoreConvertTryFromU128TryFromIntError.try_from` | `_val` | 583 | 1 of 1 |
| `TryFrom<u64> for u16` | `U16.Insts.CoreConvertTryFromU64TryFromIntError.try_from` | `_val` | 391 | 1 of 1 |
| `TryFrom<i64> for u32` | `U32.Insts.CoreConvertTryFromI64TryFromIntError.try_from` | `_val`, `_eq_dite` | 575 | 5 of 5 |
| `TryFrom<i128> for u64` | `U64.Insts.CoreConvertTryFromI128TryFromIntError.try_from` | `_val`, `_eq_dite` | 959 | 17 of 17 |
| `TryFrom<u128> for u64` | `U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from` | `_val` | 583 | 18 of 18 |
| `array::IntoIter::next` | `core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next` | `_nil`, `_cons` | 264 | 3 of 3 |
| `bool::then_some` | `core.bool.Bool.then_some` | `_true`, `_false` | 216 | 3 of 3 |
| `PartialEq for Ordering`, `eq` | `core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq` | `_val` | 9 | 6 of 6 |
| `Iterator::all` (default method) | `core.iter.traits.iterator.Iterator.all.default` | `_none`, `_some_true`, `_some_false` | 264 | 4 of 4 |
| `Iterator::any` (default method) | `core.iter.traits.iterator.Iterator.any.default` | `_none`, `_some_true`, `_some_false` | 264 | 5 of 5 |
| `i128::abs_diff` | `core.num.I128.abs_diff` | `_val` | 321 | 3 of 3 |
| `i128::checked_div_euclid` | `core.num.I128.checked_div_euclid` | `_val` | 321 | 6 of 6 |
| `i128::checked_neg` | `core.num.I128.checked_neg` | `_val` | 959 | 6 of 6 |
| `i128::checked_rem_euclid` | `core.num.I128.checked_rem_euclid` | `_val` | 321 | 6 of 6 |
| `i128::checked_shl` | `core.num.I128.checked_shl` | `_val` | 387 | 9 of 9 |
| `i128::unsigned_abs` | `core.num.I128.unsigned_abs` | `_val` | 959 | 4 of 4 |
| `i32::unsigned_abs` | `core.num.I32.unsigned_abs` | `_val` | 383 | 1 of 1 |
| `i64::saturating_abs` | `core.num.I64.saturating_abs` | `_val` | 575 | 7 of 7 |
| `i64::signum` | `core.num.I64.signum` | `_val` | 575 | 4 of 4 |
| `i64::unsigned_abs` | `core.num.I64.unsigned_abs` | `_val` | 575 | 22 of 22 |
| `u128::abs_diff` | `core.num.U128.abs_diff` | `_val` | 300 | 2 of 2 |
| `u128::checked_shl` | `core.num.U128.checked_shl` | `_val` | 370 | 2 of 2 |
| `u128::pow` | `core.num.U128.pow` | `_val` | 330 | 5 of 5 |
| `u128::saturating_mul` | `core.num.U128.saturating_mul` | `_val`, `_eq_min` | 300 | 9 of 9 |
| `u16::saturating_mul` | `core.num.U16.saturating_mul` | `_val` | 300 | 2 of 2 |
| `u64::abs_diff` | `core.num.U64.abs_diff` | `_val` | 300 | 6 of 6 |
| `u64::checked_pow` | `core.num.U64.checked_pow` | `_val` | 356 | 1 of 1 |
| `u64::checked_shl` | `core.num.U64.checked_shl` | `_val`, `_eq_shift` | 370 | 5 of 5 |
| `u64::count_ones` | `core.num.U64.count_ones` | `_val` | 391 | 3 of 3 |
| `u8::is_ascii_digit` | `core.num.U8.is_ascii_digit` | `_val` | 256 | 1 of 1 |
| `u8::is_ascii_uppercase` | `core.num.U8.is_ascii_uppercase` | `_val` | 256 | 1 of 1 |
| `RangeInclusive::contains` | `core.ops.range.RangeInclusive.contains` | `_val` | 488 | 45 of 45 |
| `Clone for Option<T>` | `core.option.Option.Insts.CoreCloneClone.clone` | `_none`, `_some` | 218 | 11 of 11 |
| `PartialEq for Option<T>`, `eq` | `core.option.Option.Insts.CoreCmpPartialEqOption.eq` | `_none_none`, `_some_some`, `_some_none`, `_none_some`, `_eq_alt` | 281 | 30 of 30 |
| `?` on `Option`, `from_residual` | `core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual` | `_eq` | 218 | 4 of 4 |
| `?` on `Option`, `branch` | `core.option.Option.Insts.CoreOpsTry_traitTry.branch` | `_some`, `_none` | 218 | 4 of 4 |
| `Option::and_then` | `core.option.Option.and_then` | `_none`, `_some` | 218 | 30 of 30 |
| `Option::as_mut` | `core.option.Option.as_mut` | `_eq` | 436 | 4 of 4 |
| `Option::filter` | `core.option.Option.filter` | `_none`, `_some`, `_some_ok` | 218 | 2 of 2 |
| `Option::is_none_or` | `core.option.Option.is_none_or` | `_none`, `_some` | 218 | 7 of 7 |
| `Option::map_or` | `core.option.Option.map_or` | `_none`, `_some` | 436 | 5 of 5 |
| `Option::ok_or_else` | `core.option.Option.ok_or_else` | `_some`, `_none` | 218 | 54 of 54 |
| `Option::or_else` | `core.option.Option.or_else` | `_some`, `_none` | 218 | 3 of 3 |
| `Option::transpose` | `core.option.OptionResult.transpose` | `_none`, `_ok`, `_err` | 235 | 3 of 3 |
| `Option::copied` | `core.option.OptionShared0T.copied` | `_eq` | 218 | 13 of 13 |
| `Result::and_then` | `core.result.Result.and_then` | `_ok`, `_err` | 234 | 2 of 2 |
| `Result::is_err` | `core.result.Result.is_err` | `_ok`, `_err` | 234 | 5 of 5 |
| `Result::is_ok_and` | `core.result.Result.is_ok_and` | `_ok`, `_err` | 234 | 2 of 2 |
| `Result::map_or` | `core.result.Result.map_or` | `_ok`, `_err` | 468 | 3 of 3 |
| `Result::ok` | `core.result.Result.ok` | `_ok`, `_err` | 234 | 18 of 18 |
| `Result::or` | `core.result.Result.or` | `_ok`, `_err` | 456 | 3 of 3 |
| `Result::unwrap_or_else` | `core.result.Result.unwrap_or_else` | `_ok`, `_err` | 234 | 1 of 1 |
| `slice::Iter::all` | `core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all` | `_val` | 541 | 22 of 22 |
| `slice::Iter::any` | `core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any` | `_val` | 541 | 4 of 4 |
| `slice::Iter::rposition` | `core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.rposition` | `_val`, `search_val` | 541 | 4 of 4 |
| `Option<&mut T>::ok_or`, with the write-back through the borrow | `okOrBack` | `_some`, `_none` | 218 | 16 of 16 |
| `?` on `Result<&mut T, E>` (`branch`), with the write-back through the borrow | `branchBack` | `_ok`, `_err` | 234 | 16 of 16 |

A theorem name in the third column is the model's name followed by the suffix shown; `search_val` is
a theorem on its own.

What stays opaque:

- 2 `core` functions have no model: `Debug for (U, T)`, `fmt` and `Iterator::rposition` (default
  method). Every copy of them in the extractions is opaque; no statement uses them.
- 334 declarations of `core` functions in the extractions are `opaque`, and 1 is an `axiom` (an
  `Iterator::rposition` of a slice iterator, in an extraction file outside the compiled libraries).
  They are copies of 37 functions, 35 of which have a model here; those extraction files are not
  changed.

`Shared/RustCore/IterMut.lean` holds four more models, for iteration over mutable borrows, that
the Aeneas library lacks: it models `<IterMut<'a, T> as Iterator>::next` with a backward
function, but its record of the `Iterator` trait, its `Iterator::enumerate` and its
`<Enumerate<I> as Iterator>::next` have none, so the loop `for (index, value) in
out.iter_mut().enumerate()` of `read_u64_array` does not typecheck against it. The extraction
of 5b65de6c calls these models by name (the generated names are renamed to them; there is no
copy to prove equal). Each is characterised on every input, and compared with the Rust standard
library on 4,394 calls in `tests/rustcore/vectors_itermut.tsv`, produced by `rustc` 1.98.0 from
`tests/rustcore/gen_itermut.rs` (`k` calls of `next` on `iter_mut().enumerate()` with a write
through each yielded borrow; `k` calls of `next` then `all`; every slice over `{0, 1, 2,
u64::MAX}` up to length 3, edge values, 200 slices of the linear congruential generator) and
compared by `tests/rustcore/CompareIterMut.lean`; no call differs.

| Rust function | Model (`RustCore.`…) | Characterisation | Vectors |
|---|---|---|---:|
| the `Iterator` trait for an iterator of mutable borrows (`next`, `enumerate`, `all`) | `IteratorMut` (record) | the fields of the instance | 4,394 |
| `Iterator::enumerate` (provided method) | `IteratorMut.enumerate.trait_default` | `_eq` | 2,197 |
| `<Enumerate<I> as Iterator>::next`, with its backward function | `IteratorEnumerateMut.next` | `next_none`, `next_some`, `next_fail`, `next_inner_fail`, `next_inner_div`, `back_apply` | 2,197 |
| `<IterMut<'a, T> as Iterator>::all` | `core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT.all` | `all_val` (with `allScan_val`) | 2,197 |

What is trusted for these models: that the characterisation states the documented Rust
behaviour (tested on the vectors, not proven), and that the record the translator builds for
`IterMut` calls them where the Rust calls the trait's methods. The model of `all` gives each
element to the closure by value (the translated closure type has no backward function): a
closure that writes through the borrow it receives is not modelled; no engine function at
5b65de6c that these rows reach calls `all` on an `IterMut` (the loop of `read_u64_array` uses
`next` and `enumerate` only).

### 4. Hand models of Rust code that Aeneas did not translate faithfully

1. The promoted constant `-18..=18` of `normalize_mimir_price_x64` (`oracle/route.rs:39`). Aeneas
   stops on `wrap.-` on `i32` and leaves a `sorry`; the post-processing replaces it with a call to
   a hand model of the range.

   At 5b65de6c no counted row uses this
   hand model. The text to add after the item: "At 5b65de6c, the three functions are proven on an
   extraction taken with Charon's option `--inline-anon-consts` (section 2): the constant's body is
   placed at its use, its negation and the function's overflow check become one checked negation
   (`-. MIMIR_PRICE_EXPONENT_ABS_MAX`), and `RangeInclusive::new` is the Aeneas library's. Aeneas
   translates it; the hand model is no longer used by a counted row."

2. `caps::overlap` (`oracle/caps.rs:89`). Aeneas stops with an internal error on its closure. It is
   kept opaque and modelled from the Rust body.
3. `caps::sampled_floor_usdc` (`oracle/caps.rs:55`). Aeneas translates the loop over
   `wide.iter_mut().rev()` without the write `*limb = (v / divisor) as u64`. It is kept opaque and
   modelled from the Rust body.
4. At c28dc4d3, `convert::atoms_debit_ceil_wide` (`convert.rs:142`) and
5. `convert::atoms_payout_floor_wide` (`convert.rs:151`). Their bodies call the `U256` division,
   which Aeneas refuses. They are kept opaque and modelled from the Rust body.

6. The four limb loops of `num::u256` over `iter_mut().enumerate()`: in `checked_add`,
   `checked_sub` and `checked_mul_u64` (`num/u256.rs:35`, `:49`, `:69`), and the one-bit shift of
   the remainder inside `div_rem_bounded` (`num/u256.rs:100`). The Lean that Aeneas generates for
   them does not typecheck against the Aeneas library. The extractions `U256H` and `Live`, and
   the extraction of the conversions of section 5, item 48, are taken from a copy of the source
   on which each of these loops is written `for index in 0..4` over the same array, with the same
   body on `out[index]`; Aeneas translates that form. Taken with the same command from the
   unchanged source, each pair of extractions has the same types and the same definitions, except
   the definitions of these loops and the iterator instance of `IterMut`. The statements of
   `Interface/U256Ops.lean`, `Interface/LiveLiability.lean`, `Interface/ConvertWide.lean` and
   `Interface/ConvertCallers.lean` are proven on this hand model of the loops. The extraction of the
   two callers of the Open fee (section 5, the item on the Open fee) is taken from the same copy.
   The three functions of `Interface/OpenFee.lean` reach these loops only through the conversions of
   section 5, item 48, which `candidate_open_pool_fee` calls. Their statements are proven on this
   hand model of the loops as well.

No theorem unfolds the models 2 to 5. The theorems that use these functions hold whatever the
functions return. The proofs of item 6 unfold its loops.

Eleven functions of the engine are Lean `opaque` constants, with no body and no model, in two
extractions at 65ad1449 and six at d8a4d29f:

- `secure::checked_secure_fill` (`secure.rs:98`), in the exit extraction `Exit1`: its body calls
  the `U256` division (section 6). `degraded_close_price` calls it, and the statements of
  `degraded_close_price` (`Interface/CloseExit.lean`) take its answer as a hypothesis: each one
  says what `degraded_close_price` returns when the fill returns a given value, or a given error.
- `accounting::ring::checked_bucket_claim_total` (`ring.rs:4`), in `Ring65b`, the extraction of
  `accounting::ring` taken whole: Aeneas does not translate it (the signature of `Chain::try_fold`),
  and it stays as the program writes it. A theorem that uses it takes as a hypothesis its
  specification, from the Rust body: it returns `Ok` of the owner and fee mature amounts plus the 50
  cells of each of the two rings when that sum is at most `2^64 − 1`, and `Overflow` (12) when it is
  above. It is proven at d8a4d29f on another extraction, with the hand model of item 7 (section 5,
  item 52).
- `accounting::ring::apply_trader_ring_plan` (`ring.rs:179`), in `Ring65b`: the Lean that Aeneas
  generates for its `iter_mut().enumerate()` loop does not typecheck against the Aeneas library.
  `Headline/Ring.lean` (`balance`) states the write of a plan as this function makes it, by hand. It
  is proven at d8a4d29f on another extraction, with the hand model of item 7 (section 5, item 52),
  and the bucket appliers are composed with it (item 55).

- `CrossBucketVNext::encode` and `CrossAllocationVNext::encode` (`state/cross.rs:69`, `:129`), in
  the extraction of `cross` at d8a4d29f (section 5, item 26): with their bodies, Aeneas on the moves
  passes the 2.5 GB memory cap. Each move ends by calling one or both encoders on the accounts it
  returns; the statements of `Interface/Cross.lean` describe a move that succeeds and hold whatever
  the encoders return. The statements of `Interface/CrossM.lean` use the same extraction and hold
  for every answer of the two encoders: when the specification writes, the move returns `Ok` of the
  accounts it writes when the encoders accept them, and otherwise the error of the first encoder
  that refuses, the bucket's encoder running first for a pair. None of them takes an answer of the
  encoders as a hypothesis. `Interface/CrossMEnc.lean` states the same moves on a model where the
  two encoders are defined (section 5).
- `MarketMarginVNext::encode` (`state/accounts.rs:328`), and the `U256` conversions
  `convert::quote_e6_floor_wide`, `atoms_debit_ceil_wide` and `atoms_payout_floor_wide`
  (`convert.rs:106`, `:142`, `:151`), in the extraction `Exit3` of five `accounting::liquidation`
  functions at d8a4d29f (section 5, item 29): the conversions call the `U256` products and division,
  and the encoder writes the 256 bytes of the account. The statements of
  `Interface/SettlerExpiry.lean` assume that the margin encoder returns on every margin (it never
  panics and terminates), and read its answer: encoded, or refused with an error, which the
  reclassification then returns. The statements of `Interface/CloseoutCap.lean` (item 30) hold on
  every input on which `atoms_payout_floor_wide` or `quote_e6_floor_wide` returns, and read its
  answer; those of `Interface/ExpireRewards.lean` (item 41) on every input on which the margin
  encoder returns and `atoms_debit_ceil_wide` returns, and read their answers. On a new extraction
  of the same five functions with the encoder and the conversions translated (section 5, items 53
  and 54), the expiry, the reclassification and the non-oracle incident are proven with no
  hypothesis on the encoder or on `atoms_debit_ceil_wide`.
- `accounting::ring::apply_trader_ring_plan` and `MarketMarginVNext::encode` again, in the
  extraction `Exit4` of the three bucket appliers and `candidate_enter_terminal_margin_vnext` at
  d8a4d29f (section 5, item 33). Each applier calls the ring applier on the owner ring and on the
  fee ring of the bucket; the statements of `Interface/BucketApply.lean` take its two answers as
  hypotheses and say nothing of the rings it writes. They assume that the margin encoder returns on
  every margin, as in item 29. On a new extraction of the four functions with both translated (the
  ring applier with the hand model of item 7; section 5, item 55), `Interface/BucketRing.lean`
  restates them with neither as a hypothesis, and with the rings the appliers write.
- `PositionVNext::encode` (`state/accounts.rs:849`), in the extraction `Exit7` of
  `terminal_finalize_economic_position` at d8a4d29f (section 5, item 36): the function encodes the
  position first and returns the encoder's error, if any. The statements of
  `Interface/TerminalFinalize.lean` hold on every position whose encoding returns: refused, the
  function returns the same error; accepted, it returns what `Spec/TerminalFinalize.lean` says. On a
  new extraction of the function with the encoder translated (section 5, item 56),
  `Interface/TerminalFinalizeEnc.lean` restates them on every position, with the encoder's answer:
  bytes on a position whose locked fee and `validate_intrinsic` (item 8) pass, `InvalidAccountData`
  otherwise. `PositionVNext::encode` is proven, on the extraction of the position codec at d8a4d29f,
  to return on every position (`Headline/PositionCodec.lean`, `encode_returns`), with
  `validate_intrinsic` the model of section 4, item 1; the two extractions are not composed in Lean.
- `MarketSolvencyVNext::encode` (`state/accounts.rs:541`), in the extraction of
  `solvency_encodes_to` at d8a4d29f (section 5, item 42), which encodes the account and compares the
  bytes, and in the extraction of `validate_live_inactive_unlatched_solvency` (item 43), which
  encodes the account first and returns the bytes. The statements of
  `Interface/SolvencyEncodes.lean` and `Interface/ValidateLive.lean` hold on every account on which
  the encoder returns, and read its answer: the bytes it writes, or its error. On new extractions of
  `candidate_funding_accrual_vnext`, `candidate_enter_terminal_observation_only_vnext` and
  `candidate_accept_joint_observation_secure_vnext` with the encoder translated (section 5, items 57
  to 59), the accrual, the entry and the acceptance, which call
  `validate_live_inactive_unlatched_solvency` (the entry also the encoder on its candidate, the
  acceptance on its candidate and on its commit), are stated with the proof of the encoder: bytes on
  an account that `validate_intrinsic` (item 8) and `JointObservationVNext::validate_common` on its
  last joint observation accept, `InvalidAccountData` otherwise. `MarketSolvencyVNext::encode` is
  proven, on the extraction of the solvency codec at d8a4d29f, to return on every account
  (`Headline/SolvencyCodec.lean`, `encode_returns`), with `validate_intrinsic` the model of section
  4, item 1; the two extractions are not composed in Lean.

No theorem uses the extraction `Ring65b` yet.

7. The two loops of `accounting::ring` that Aeneas does not translate: in
   `checked_bucket_claim_total` (`ring.rs:4`) the `iter.chain(..).try_fold(..)` over the owner ring
   then the fee ring (Aeneas stops on the signatures of `Chain::try_fold` and `Iterator::try_fold`),
   and in `apply_trader_ring_plan` (`ring.rs:179`) the `iter_mut.enumerate` loop (the Lean that
   Aeneas generates for it does not typecheck against the Aeneas library, as for item 6). The
   extraction in the private overlay (section 5, item 52) is taken from a copy of the source in
   which
   the first is two loops `for index in 0..OWNER_BUCKET_RING_SLOTS` that add
   `owner_ring_atoms[index]`, then `fee_ring_atoms[index]`, to the running total with `checked_add`,
   leave through an overflow flag and `break`, and return `Err(overflow_error)` after the loop when
   the flag is set (the form of `plan_trader_ring` and `advance_trader_ring` since 3131d3ec), and
   the second is `for index in 0..OWNER_BUCKET_RING_SLOTS` that sets `ring[index] = 0` when bit
   `index` of the clear mask is set. What each loop computes, proven on this model: the two
   claim-total loops return `Ok` of the two mature amounts plus the 100 cells when that sum is below
   `2^64`, and `Err` with `Overflow` (12) otherwise (the running total only grows); the clear loop
   sets to 0 exactly the cells `i < 50` whose bit `i` of the clear mask is set and leaves the others
   unchanged. The rest of `accounting/ring.rs` is the program's text (the file is the same at
   3131d3ec and edba36ea). The statements of `Interface/RingClaim.lean` are proven on the extraction
   of this form of the loops; that the form answers what the program's loops answer is read and
   tested side by side on 10,000,000 inputs per function (0 mismatch), not proven.

8. `PositionVNext::validate_intrinsic` (`state/accounts.rs:948`) and
   `MarketSolvencyVNext::validate_intrinsic` (`:721`): with their bodies, Aeneas passes the 2.5 GB
   memory cap. Both are kept opaque at extraction and modelled from the Rust bodies, word for word
   as the overlay models them (`positionIntrinsic`, `solvencyIntrinsic`): `Ok` exactly when the
   checks of the body pass, `Err(InvalidAccountData)` otherwise; none of their checks can panic. The
   statements of section 5, items 56 to 59, read `validate_intrinsic` through these models: which
   positions and which solvency accounts the encoders refuse is said by them. Both models are proven
   equal, on every input, to the extraction of a rewritten form of the body (each body written as
   consecutive Boolean checks, in the order of the Rust checks, and translated on a copy of the
   source): the overlay's holds those extractions and the proofs (restated as `validate_form` next
   to the instances of items 56 to 59). That each form answers what its Rust body answers is read
   and tested side by side on 10,000,000 inputs per body, not proven.

9. Three functions of `state::accounts` at d8a4d29f: `MarketSolvencyVNext::validate_intrinsic`
   (`state/accounts.rs:721`), `PositionVNext::validate_intrinsic` (`:948`) and
   `MarketSolvencyVNext::decode` (`:615`). The translators do not take their bodies under the 2.5 GB
   memory cap: Aeneas passes it on each `validate_intrinsic` translated alone (with `-sequential`,
   and `-strict-joins` for the first); Charon passes it on the decoder (with code duplication, the
   rest of the function is copied after each byte test of its three matches on 8-byte markers, which
   have or-patterns and a guarded arm), and with `--no-code-duplication` Aeneas refuses five bodies
   (breaks to outer loops). The extractions of the two codecs (section 5, items 1 and 2) keep the
   two `validate_intrinsic` opaque (`--opaque crate::state::accounts::_::validate_intrinsic`, the
   form of pattern of section 5, item 26, which names the `impl` block `_`), leave the decoder out,
   and model the three from the Rust bodies: the overlay's and the overlay's write the checks in the
   order of the Rust as one test (`solvencyIntrinsic`, `positionIntrinsic`), `Ok()` when it holds
   and `Err(InvalidAccountData)` otherwise (no check can panic: comparisons of fields with constants
   and with each other, `unsigned_abs` and a `try_from` read as values;
   `last_joint_observation.is_zero` is the test that every field is zero, which the extracted
   `JointObservationVNext::is_zero` is proven to return); the overlay's writes the decoder statement
   by statement in the order of the Rust over the extracted functions it calls (`solvDecode`: `?`
   returns the error at once, and a match on an 8-byte marker compares the 8 bytes read with each
   marker, in the order of the arms). The three functions are taken from a copy of the source on
   which their bodies are written in forms Aeneas translates under the cap. In each
   `validate_intrinsic`, consecutive checks are grouped into Boolean functions, called in the order
   of the Rust as `if !f(self) { return Err(EngineError::InvalidAccountData); }`, each returning the
   negation of the refusal conditions it groups, word for word. In the decoder, each of the three
   matches on an 8-byte marker moves into a function that tests the same comparisons with `if marker
   == CONST` in the order of the arms (the guarded arm in its place), called where the match was,
   the reads and the `?` in the same order. Every refusal of the two validations is
   `Err(InvalidAccountData)` and none of their checks can panic, so grouping consecutive checks
   keeps the answer, and each arm of a match becomes an `if` on the same comparison in the same
   place. Translated from the copy with `-sequential`, starting from the three functions, the
   extractions (`FunsPosVi.lean`, `FunsSolvDec.lean`) have the types of the extractions of the
   unchanged source, text for text, and keep only the definitions those extractions do not have,
   text for text: the three functions, the functions of their forms, and four definitions of
   unchanged code that only the three call (`SECURE_ONE_Q32`, `SECURE_P_MAX_Q32`,
   `U192VNext::is_zero`, `MARKET_SOLVENCY_VNEXT_LEN`); every other name is the definition of the
   unchanged source. Each of the three is proven to return what its model above returns, on every
   input (`PosViEq.lean`, `SolvDecEq.lean`); the models are therefore not hypotheses, and the
   overlay's and `InstPosForms.lean` instantiate `Interface/SolvencyCodec.lean`,
   `Interface/PositionCodec.lean` and `Interface/AccountChecks.lean` with the extraction of the copy
   (section 5, item 62). That each form answers what its Rust body answers is read, not proven. It
   is also tested: a Rust test on a third copy, which runs the forms next to the program's original
   bodies, compared their answers on 10 million generated accounts, 10 million positions and 10
   million byte strings derived from encoded accounts, and found no difference. In the extractions
   of the unchanged source, the two encoders and the position decoder call the models of the two
   validations.

10. `CrossAllocationVNext::encode` (`state/cross.rs:129`) and `OrderIntentVNext::encode`
   (`state/orders.rs:209`). From the source as it is, Charon's control-flow reconstruction copies
   the rest of the `||` chain into each status-dependent `&&` group of their checks (LLBC 10.9 MB
   for the first alone, 16.0 MB for the second alone) and Aeneas passes the 2.5 GB cap; with
   `--no-code-duplication`, Aeneas refuses the body ("Breaks to outer loops are not supported yet").
   The two are extracted, with their decoders, from the program commit 14ee7551 (from the program
   candidate edba36ea), whose source moves the five status checks of the first (cross.rs:136-154 at
   d8a4d29f) and the three late checks of the second (orders.rs:240-263: the nonce domain, the limit
   reservation, the close trigger), word for word, into private `#[inline]` functions returning
   `bool` (`ready_invalid`, `active_invalid`, `reserved_invalid`, `pending_return_invalid`,
   `swept_invalid`; `nonce_domain_invalid`, `limit_reservation_invalid`, `close_trigger_invalid`),
   called at the same place of the same `||` chain or `if`, in the same order. These functions read
   fields of `self` only, so the value of each condition is unchanged; that the two forms behave as
   the source is checked by reading, and by that branch's differential tests (each original body
   kept as a test-only reference), not by a proof. From 14ee7551, the LLBC is 1.26 MB and 1.96 MB,
   and Aeneas translates the codecs at 157 MB and 859 MB. Until 30/11 20:09Z the same forms were
   extracted from a copy of the d8a4d29f source with the helpers named `form_…`; the two extractions
   are the same token for token, those names aside, with the same source spans.
   `CrossAllocationVNext::decode` and `OrderIntentVNext::decode`, which call the encoder for its
   check, are taken from the same forms; their own bodies are the source's.

11. `OrderIntentVNext::decode` (`state/orders.rs:314`). Aeneas prints its 37 reads, nested one
   inside the other, past column 68 one token per line at column 68, which Lean does not parse.
   The printed definition is re-indented, whitespace only; the token sequence (1,423 tokens) is
   checked identical. The proof shows the definition Lean reads equal, by `rfl`, to a copy
   written read by read in the order of the Rust.

12. `PositionAuthorizationLocatorVNext::decode` (`state/matcher.rs:547`) and `PositionVNext::decode`
   (`:588`), which calls it. From the source as it is, Charon's control-flow reconstruction copies
   the rest of the `||` chain of the locator reader's lifecycle condition (matcher.rs:553-561) into
   each status-dependent `&&` group: 15.8 MB of LLBC with the position reader (Aeneas went over the
   2.5 GB cap on a 10.9 MB LLBC of the same shape); with `--no-code-duplication`, Aeneas refuses the
   body ("Breaks to outer loops are not supported yet"). The two are extracted from the program
   commit 14ee7551 (the same branch), whose source writes the two last groups of that condition as
   free `#[inline]` functions taking the values already read as arguments:
   `pending == 0 && (closed_slot != 0 || closed_ts != 0)` as `closed_without_pending`, and the group
   `pending != 0 && (...)` as `pending_invalid`, which returns `Result<bool, EngineError>`, keeps
   inside it the `?` of `u64_at(data, 272)`, and is called with `?` at the same place of the chain;
   it calls six more functions, one for each of the status and slot checks of that group, each with
   the same expression. Each check is evaluated on the same values in the same order, and `||` and
   `&&` stop at the same operand, so the reads, the errors and the answer are those of the source;
   that the form behaves as the source is checked by reading, and by that branch's differential
   test, not by a proof. From 14ee7551, the LLBC is 1.65 MB and Aeneas translates both readers at
   376 MB. `PositionVNext::decode`'s own body is the source's. Until 30/11 20:09Z the form was
   extracted from a copy of the d8a4d29f source with the helpers named `form_…`; the two extractions
   are the same token for token, those names aside, with the same source spans.

13. `oracle::stored::raw_slot` (`oracle/stored.rs:99`). On the line `u64a(snapshot, if
   matches!(snapshot.get(107), Some(1 | 5 | 6 | 7)) { 140 } else { 116 })` Aeneas stops with an
   internal error and leaves `sorry` as the body. The extraction in the private overlay is taken
   from a
   copy of the source on which that line is written `let spot = snapshot.len > 107 &&
   matches!(snapshot[107], 1 | 5 | 6 | 7);` `u64a(snapshot, if spot { 140 } else { 116 })` (item 1),
   which returns the same value on every snapshot. Taken with the same command from the unchanged
   source, the two extractions have the same types and the same definitions, except the body of
   `raw_slot` (`sorry` in the unchanged one) and the qualified name `Aeneas.Std.read_discriminant`
   that the post-processing writes in the derived `PartialEq` of `FreshnessMode`. The statements of
   `Interface/OracleStored.lean` about `raw_slot` are proven on this form.

14. `oracle::composite::layout`, `identity` and `classify_degraded` (`oracle/composite.rs:43`,
   `:173`, `:98`). On the unchanged source Aeneas refuses three bodies: `layout` and `identity` with
   "Arrow types are not supported yet" (Charon types `ok_or_else(bad)`, a function item passed to
   `ok_or_else` on an `Option` of a borrow, through an arrow type), and `classify_degraded` with
   "Could not match the contexts" at `matches!(data[319], 0 | 2)` inside a match guard
   (composite.rs:107). The extraction in the private overlay is taken from a copy of the source on
   which the four `ok_or_else(bad)` (composite.rs:44, :49 and twice :175) are written `ok_or_else(||
   bad)` and the `matches!` is written `(data[319] == 0 || data[319] == 2)`, which return the same
   values on every input (argued from the two texts, not proven). Taken with the same command from
   the unchanged source, the extraction has the same types and the same definitions apart from the
   three bodies (refused there and written `sorry`; that extraction is not kept in the overlay), the
   four closure types of the copy with their `FnOnce` instances, and the order of the `FnOnce`
   instance of `bad`. The statements of `Interface/OracleComposite.lean` about these three
   functions, and about `conversion_feed_id`, which calls `layout`, are proven on this form. The
   form is the overlay's, against `composite.rs` at d8a4d29f. Charon and Aeneas on d8a4d29f's
   `programs/engine` with it applied give the extraction in the private overlay byte for byte
   (before
   the post-processing of item 3).

15. Post-processing of the private overlay: the generated `Iterator` instance of
   `core::array::iter::IntoIter` has a field `any` that the library structure
   `core.iter.traits.iterator.Iterator` lacks, and Lean refuses it; that one field (5 lines) is
   removed, as for `all` on `IterMut`. `classify_degraded` calls the default method `Iterator::any`
   with the instance explicitly, and its model (section 3, the row of `oracle::composite`) uses
   `next` only.

16. `layout` and `classic_live_depth` of `oracle::evidence` (`oracle/evidence.rs:225`, `:272`) are
   proven on the extraction of `oracle::evidence` and its seven source forms (the item of this
   section on `oracle::evidence`), copied in a module of the private overlay: its three files are
   those of another module of the
   private overlay (compared by script). The forms that concern the two functions: the
   bodies of the two loops of `layout` that return early (evidence.rs:231-248) and of the loop of
   `classic_live_depth` (evidence.rs:278-287) are moved, text unchanged, into the functions
   `layout_row`, `layout_module` and `classic_live_depth_row`, each loop stopping at the first `Err`
   of a row and returning it after the loop, and `ok_or_else(bad)` is written `ok_or_else(|| bad)`.
   In `dual_descriptor` (evidence.rs:160), which `layout` calls, the `matches!` on a tuple with
   or-patterns is moved into a function `dual_shape`. On the program's text Aeneas refuses the three
   bodies ("Returns inside of nested loops are not supported yet", "Early returns inside of loops
   are not supported yet", "Could not match the contexts"). These three forms are the overlay's,
   against `evidence.rs` at d8a4d29f. Charon and Aeneas on d8a4d29f with it applied give the 46
   definitions behind the two functions as they are in the private overlay, source positions aside.
   The statements `RefinesLayout` and `RefinesLiveDepth` of `Interface/OracleEvidence.lean` are
   proven on this form.

17. **Forms of the source of `oracle::caps`, `oracle::admission` and `oracle::route` (with
`oracle::evidence`) at d8a4d29f.**
   Aeneas does not translate the program's text of four functions: `caps::sampled_floor_usdc`
   (`oracle/caps.rs:55`, "Unimplemented"), `caps::overlap` (`oracle/caps.rs:89`, an internal error
   on its closure), `admission::feed_depth_usd` (`oracle/admission.rs:60`, "Early returns inside
   of loops are not supported yet") and `route::generation` (`oracle/route.rs:243`, "Arrow types
   are not supported yet" on `ok_or_else(invalid)`). Their extractions are taken from a copy of the
   source on which: the limb loops of `sampled_floor_usdc` over `into_iter().enumerate()` and
   `&mut wide` run over the index ranges `0..2` and `0..5` with the same bodies, and its division
   loop over `wide.iter_mut().rev()` is a new function `div_limbs(wide, divisor, rem)` whose loop
   runs `k = 4 − t` for `t` in `0..5` with the same body; the closure `real` of `overlap` and its
   `count`, two `any` and `fold` are four index loops over the legs that skip the `POINT` legs, in
   the same order; the row loop of `feed_depth_usd` is moved into two new functions,
   `feed_depth_rows` (the loop over `0..n`, carrying the least depth, the count of masked rows and
   the first error, which is returned after the loop) and `feed_depth_row` (one row: `None` when it
   is not masked, `WINDOW_NOT_READY` when its window is not ready, otherwise its completed depth);
   and `ok_or_else(bad)`, `ok_or_else(invalid)` are written `ok_or_else(|| bad())`,
   `ok_or_else(|| invalid())`. The extraction of `feed_depth_usd` and `live_cap` also translates,
   as definitions, `oracle::evidence::classic_live_depth` (`oracle/evidence.rs:272`), which
   `feed_depth_usd` calls, and `layout` (`:225`), which `classic_live_depth` calls, from the seven
   forms of `oracle/evidence.rs` of the item of this section on `oracle::evidence`: the bodies of
   the two
   loops of `layout` that return early (evidence.rs:231-247) and of the loop of
   `classic_live_depth` (evidence.rs:278-287) are moved, text unchanged, into the functions
   `layout_row`, `layout_module` and `classic_live_depth_row`, each loop stopping at the first
   `Err` of a row and returning it after the loop, and `ok_or_else(bad)` is written
   `ok_or_else(|| bad())`; the definitions of these functions and of their callees are the text of
   the extraction on which `Interface/OracleEvidence.lean` is proven, namespace aside (compared by
   script). Each form evaluates the same expressions in the same order, so it returns the same
   value or error and panics at the same expression as the program's text on every input: this is
   argued from the two texts, not proven. The statements of `Interface/OracleCapsSampled.lean`,
   `Interface/OracleFeedDepth.lean` and `Interface/RouteGeneration.lean` are proven on these forms;
   `div_limbs`, `feed_depth_rows` and `feed_depth_row` are not functions of the program and have no
   statement in `Interface/`.
   The statements of `Interface/RouteRest.lean` still take the answers of `overlap` and
   `sampled_floor_usdc` as hypotheses (the extraction of `oracle::route`, items 2 and 3);
   `Interface/RouteRestCaps.lean` composes them with these two functions, on one extraction that
   uses these forms.

18. The ring reader `read_u64_array` (`state/accounts.rs:1329` at 5b65de6c; `:1268` at
   d8a4d29f). At d8a4d29f, the Lean that Aeneas generates for its loop over
   `out.iter_mut().enumerate()` does not typecheck against the Aeneas library (its record of the
   `Iterator` trait has no backward functions), and the post-processing made the body of
   `read_u64_array` a hand model of the loop, written from the Rust body: one step per index from
   0 to 49 in order, on the array of 50 zeros; at each step `InvalidAccountData` when
   `index * 8` or `offset + index * 8` overflows `usize`, the refusal of `read_u64` at
   `offset + index * 8` returned at once, and otherwise the value read stored at the index; after
   the 50 steps, `Ok` of the array. At 5b65de6c the loop is translated as Aeneas generates it,
   against the shared models of `Shared/RustCore/IterMut.lean` (the record of the trait with
   backward functions, `Iterator::enumerate`, `Enumerate::next`, `IterMut::all`; section on the
   shared models of Rust `core`), and the hand model is no longer a body: a theorem proves, for
   every input slice and offset, that the translated `read_u64_array` returns what the hand model
   returns. The statements of `Interface/BucketCodec.lean` about `read_u64_array`,
   `decode_with_role`, `decode` and `decode_cross` are proven on the translated functions of
   5b65de6c through that equality; the decoders of 5b65de6c are proven equal to those of the
   earlier extraction (same translated text). The ring writer `write_u64_array` (`:1348`, a loop
   over `values.iter().enumerate()`) is translated by Aeneas, and its loop is proven as
   translated.

19. `oracle::frontier::validate_f1` (`oracle/frontier.rs:83`). Aeneas refuses the body: the loop
   over the kind codes returns early (`let k = kind_of(*code).ok_or("kind-code")?;`). The extraction
   is taken from a copy of the source on which the loop body runs `if let Some(k) = kind_of(*code) {
   … } else { kind_ok = false; }` (the six flag updates unchanged, `let mut kind_ok = true;` before
   the loop) and `need(kind_ok, "kind-code")?;` comes right after the loop (item 2). Nothing in the
   loop body can fail and the flags are read only after the loop, so both return `Err("kind-code")`
   on the same snapshots and the same answer otherwise.

20. `oracle::frontier::decode_f1` (`oracle/frontier.rs:65`). The Lean that Aeneas generates for `for
   (k, code) in kinds.iter_mut.zip(nib).take(s[185] as usize) { *k = kind_of(code)?; }` does not
   typecheck against the Aeneas library (`IterMut::next` returns a backward function; the library
   `Iterator` has no `zip`). The copy writes it `let taken = (s[185] as usize).min(5); for index in
   0..taken { kinds[index] = kind_of(nib[index])?; }`: `kinds` and `nib` have 5 entries, so the zip
   stops at 5, and both write the same entries in the same order and return `None` at the same first
   code without a kind. Taken with the same command from the unchanged source, the two extractions
   have the same types and definitions except `validate_f1` (refused there), the loop of `decode_f1`
   and its setup, and the three iterator instances (array `IntoIter`, `Zip`, `IterMut`) only that
   loop uses. The statements of `Interface/OracleFrontier.lean` about `validate_f1` and `decode_f1`
   are proven on this copy.

21. `oracle::evidence` (`oracle/evidence.rs`, program candidate edba36ea, engine tree d8a4d29f). On
   the unchanged source, Charon's output for the 12 functions goes above the 2.5 GB cap of these
   runs: in the long refusal conditions of `evidence` (evidence.rs:191-203) and `snapshot_matches`
   (:211-215), Charon copies the rest of the body once per false exit of each compound `&&` term (at
   8f7606dd, the body of `evidence` was 152 MB of Charon's output); with Charon's
   `--no-code-duplication`, Aeneas ignores the body of `evidence` ("Breaks to outer loops are not
   supported yet"). Aeneas also refuses the bodies of `dual_descriptor` ("Could not match the
   contexts", at the `matches!` on a tuple with or-patterns, :160), `layout` ("Returns inside of
   nested loops are not supported yet"), `contributor_ring_slot` and `classic_live_depth` ("Early
   returns inside of loops are not supported yet"); `layout` (:232, :239) and `degraded_converter`
   (:349) also hold `ok_or_else(bad)` on an `Option` of a borrow, the construct on which Aeneas
   stops in `oracle::composite` ("Arrow types are not supported yet"). The extraction in the private
   overlay is taken from a copy of the source with seven forms: (F1) the `matches!` of
   `dual_descriptor` moved, text unchanged, into a function of the four bytes it reads; (F2, F3, F7)
   the refusal conditions of `evidence`, `snapshot_matches` and `degraded_converter` written as one
   `if <term> { return Err(..); }` per top-level `||` term, in the order of the chain, the compound
   terms of the first two moved, text unchanged, into functions (returning `Result<bool, _>` when
   the term holds a `?`); (F4, F5, F6) the bodies of the two loops of `layout` that return early and
   of the loops of `contributor_ring_slot` and `classic_live_depth` moved, text unchanged, into
   functions (the variables they assign passed by `&mut`, `continue` written `return Ok()`), each
   loop calling its function, stopping at the first `Err` and returning it after the loop; (F4, F7)
   `ok_or_else(bad)` written `ok_or_else(|| bad)`. The forms change the bodies of these seven
   functions and add 18 functions that hold the moved text; the other five functions are the
   source's. Each form evaluates the same expressions in the same order, so it returns the same
   value or error and panics at the same expression on every input: this is argued from the two
   texts, not proven. The statements of `Interface/OracleEvidence.lean` are proven on this form.

22. Item 6 (the four limb loops of `num::u256`): the extraction of the 11 functions of
   `accounting/mod.rs` is taken from the same copy of the source, with the loops written
   `for index in 0..4`; the 11 functions reach these loops only through `quote_e6_floor_wide`,
   whose proof is the one of the conversions' extraction (section 5, item 48). Add
   `Interface/AccountingMod.lean` to the interfaces proven on this hand model of the loops.

23. **The forms, now on the program's text f1d121a7.** What the 35 rows moved by this contribution
   rest on, one item at a time. Proven on a model extracted automatically from the Rust by an
   unverified translator.
   - The translator. Charon and Aeneas (toolchain `bin-nightly-20261125`) translate the program's
     source at f1d121a7 (`git archive f1d121a7 programs`, engine tree 7da52968, nothing else
     changed) into Lean. They are not verified. Each of the eleven LLBC files embeds only engine
     files byte-identical to f1d121a7.
   - The overlay's commands and post-processing. Each extraction repeats the overlay's own command
     (start points, `--opaque` list, `-sequential`), recovered from the overlay's logs, and the
     Aeneas output goes through the post-processing the overlay applied to the text it proved: the
     shared post-processing script (u256h with no rewrite; mod11, live, convw, vfee, vrp, vring,
     vexp, vexq, vinc: the qualified `read_discriminant`, `error` → `error1`, renamings of shadowing
     parameters, a `: Bool` annotation, distinct names for the `FnOnce` implementations), and for
     vexq a script of the private overlay (4 call sites). Each is part of the private overlay.
   - Same text. For ten extractions the claim "the overlay's theorems hold on the program's text"
     rests on a byte comparison of `Types.lean`, `Funs.lean` and the external template (empty
     `diff`, after item 2 and the namespace rename, with its outputs).
   - Transplanted islands. The overlay proved islands that hold only the declarations missing from
     the base. That an island with the base is the program's extraction rests on the overlay's
     block-by-block text check, rerun on my re-extractions with the overlay's counts; the base
     itself is compared by the kernel (item 6).
   - Shared types. The program's text of the private overlay is compiled with the private overlay's
     type declarations, whose text equals the program's extraction but for one `Source:` comment
     (the closure of `degraded_close_price`). The functions are compared by the Lean kernel (item
     6); the type declarations by text only.
   - The bridges. Each of the 109 declarations of the program's extraction of the private overlay is
     proven equal to the one the overlay proved by `rfl` with all definitions unfolded
     (`with_unfolding_all rfl`); the body of the private overlay is the post-processed Aeneas output
     with only its namespace, imports and `open` changed (sha256 6c7fc1d1821a97da once these are
     undone). The seven chain theorems are restated on models (or a statement) written with the
     program's functions, the other fields the same text as the overlay's; `model_eq` rewrites them
     by the bridges onto the overlay's model, and the overlay's theorem, imported read only,
     concludes.
   - Hand models. Those the chains reach, as the axiom check lists them (`hand`
     lines: constants of a `FunsExternal` module, or `opaque`; auxiliary `match` constants left
     out), all taken from the overlay word for word: `LibModel.back`, `items`, `search`; slice
     `Iter::rposition`, `PartialEq` of `Ordering` and of options, `Option::and_then`, `filter`,
     `as_mut`, `ok_or_else`, `or_else`, `Result::and_then`, `map_or`, `ok`, `or`,
     `RangeInclusive::contains`, `TryFrom` (u64 → u16, u128 → u64, i128 → u64),
     `i64`/`i128::unsigned_abs`, `u64::checked_pow`; and two `opaque` constants without a model,
     from the `--opaque` of the account encoders: `PositionVNext::encode` (the increase) and
     `MarketMarginVNext::encode` (the reward expiry). The restated chains reach exactly the hand
     models of the overlay's chains.
   - Not covered here: the five planners of the forms (`plan_live_close`, `plan_live_close_full`,
     `plan_live_decrease`, `plan_terminal_collect_vnext`, `plan_terminal_finalize_vnext`), the.

24. **The forms, now on the program's text 14ee7551.** What the rows moved by this contribution rest
   on, one item at a time. Proven on a model extracted automatically from the Rust by an unverified
   translator.
   - The translator. Charon and Aeneas (toolchain `bin-nightly-20261125`) translate the program's
     source at 14ee7551 (`git archive`, engine tree f805e572, matcher 64a49029, colada-wrapper
     a96e91fa) into Lean. They are not verified. Each LLBC file used embeds only files
     byte-identical to 14ee7551 (checked against `git show 14ee7551:<file>`).
   - The overlay's post-processing. The Aeneas output goes through the post-processing the overlay
     applied to the text it proved, as the overlay did: for the base codecs a post-processing
     script, a script of the private overlay (4 call sites), `joinpat` and re-indentation; for its
     forms a script of the private overlay, a post-processing script, a post-processing script; for
     the cross moves and the islands the shared post-processing script (alpha-renamings of bound
     variables that shadow declared names, a `: Bool` annotation on a negated monadic local,
     distinct names for `FnOnce` implementations), and for `OrderIntentVNext::decode` a reflow
     script
     (whitespace only). Each is part of the private overlay.
   - Same text. For the private overlay the claim "the theorems hold on the program's text" rests on
     a byte comparison of the Lean files (empty `diff`, and for `OrderIntentVNext::decode` the
     re-indentation script of the overlay, whitespace only).
   - Shared types. The program's extractions are compiled with the overlay's type declarations,
     whose text equals the program's extraction of the same types but for the `Source:` positions of
     comments. The functions are compared by the Lean kernel (item 5); the type declarations by text
     only.
   - The bridges. Each function of the program's extraction is proven equal to the function the
     overlay proved by `rfl` with all definitions unfolded (`with_unfolding_all rfl`; 15 for the
     forms, 182 for the base codec extractions), then the overlay's theorems are rewritten onto it.
     The definitions are the extraction's text, untouched; only the namespace and the imports
     change.
   - Hand models. Those the chains reach, as the axiom check lists them (`hand`
     lines: constants of a `FunsExternal` module, or `opaque`; their auxiliary `match` / `casesOn`
     constants left out), all taken from the overlay word for word: - solvency chain: the hand model
     of `MarketSolvencyVNext::validate_intrinsic`
     (`state.accounts.MarketSolvencyVNext.validate_intrinsic`, with `solvencyIntrinsic`, `joIsZero`,
     `scanUntil`, `okOrBack`, `branchBack`), proven equal to the program's extraction (item 7);
     `RangeInclusive::contains`, `PartialEq` of options, `Option<&T>::copied`, slice `Iter::all`,
     and `Iterator::all` (the default method, declared `opaque`, never unfolded); - position chain:
     the hand model of `PositionVNext::validate_intrinsic` (with `positionIntrinsic`, `scanUntil`,
     `okOrBack`, `branchBack`), proven equal to the program's extraction;
     `RangeInclusive::contains`, `PartialEq` of options, `Option<&T>::copied`, slice `Iter::all`,
     `TryFrom<i128> for u64`, `i64::unsigned_abs`; - cross chain and the CrossA and OrdI: none in a
     `FunsExternal` module; their library models are in the private overlay; the PosF:
     `Option<&T>::copied`.
   - The hand models of the two `validate_intrinsic` of `state::accounts` remain in the encoders and
     decoders of the overlay (those extractions keep the function opaque), but each is now proven
     equal on every input to the program's extraction of the function. No extraction of an encoder
     with the body of `validate_intrinsic` inlined was made.
   - Not covered: the envelope decoder of the matcher and the field check of the wrapper's
     collateral descriptor are extracted from the program and elaborate (seven and two library or
     engine functions declared `opaque` without a model, and one type annotation `: Bool` on a local
     of the field check, the Rust type, where Aeneas printed `!b` as `¬ b`); no statement about them
     is proven.

25. **The forms of `oracle::{stored, frontier, composite, evidence, caps, route, admission}` in the
   program (candidate 88c321dd).** The program candidate 88c321dd (engine tree
   ffea2dba9786a8313fd128e9634453958a4b699c) is edba36ea with the forms of this section for
   `stored::raw_slot`, `frontier::decode_f1` and `validate_f1`, `composite::layout`, `identity` and
   `classify_degraded`, the seven forms of `oracle::evidence`, `caps::sampled_floor_usdc` and
   `overlap`, `route::generation` and `admission::feed_depth_usd` written into
   `programs/engine/src/oracle/`, each earlier body kept as a test-only reference. Its text differs
   from the forms the proofs were written on by `#[inline(always)]` on 21 helpers, three helpers
   made
   private, one `let` without `mut`, whitespace, and one change of text: `layout_row` tests the
   member
   flags of a membership record with the loop `flag_above_one` (evidence.rs:349,
   `for i in 0..k { if rec[68+65*i]>1 { above=true; break; } }`) instead of `.any(…)`. The seven
   extractions of these functions are taken again from its source with the same Charon and Aeneas
   commands; every engine file Charon read is, byte for byte, the file of 88c321dd. After the
   post-processing of the earlier extractions (`read_discriminant` qualified, a parameter `error`
   renamed `error1`, one `let` of `oracle::frontier` typed `Bool`, and, for `oracle::composite`,
   item 15's removal of the `any` field), the Lean of
   `oracle::stored`, `route::generation`, `oracle::frontier` and `oracle::composite` is byte for
   byte
   the text the proofs were written on; the route path with its two `caps` callees has the same
   definitions with other doc comments; `oracle::evidence` and `oracle::admission` have the same
   definitions apart from `layout_row`, the new `flag_above_one`, and the closure of `.any(…)`,
   gone.
   The proofs are run again on the seven extractions, copied by namespace; one lemma is new:
   `flag_above_one rec k` returns `(List.range' 0 k).any (fun i => rec[68 + 65 i] > 1)` on every
   record of at least `65 k + 4` bytes (`flag_eq`, by induction on the loop), the value the earlier
   proof obtained for `.any(…)` from the hand model of `Iterator::any`. For these functions the
   forms
   are the program's own text at 88c321dd, no longer an argued equality with it; with the text of
   edba36ea they remain an argued equality.

26. **`accounting::solvency` at the release commit 5b65de6c.** Lean Colada Engine. What the rows of
   `accounting::solvency` moved by this contribution rest on, one item at a time. Proven on a model
   extracted automatically from the Rust by an unverified translator.
   - The translator. Charon and Aeneas (toolchain `bin-nightly-20261125`) translate the program's
     release source (`git archive 5b65de6c programs`, engine tree 35112c97) into Lean. They are not
     verified. Each of the nine LLBC files used embeds only engine files byte-identical to 5b65de6c
     (7, 9, 6, 6, 7, 3, 10 and 7 files). The commands are those of the extractions the rows were
     proven on (the same `OPAQUE` lists); `point_value_cmp` is translated alone
     (start point `point_value_cmp`, default options).
   - The post-processing. The Aeneas output goes through the post-processing the overlay applied, as
     it did: the shared post-processing script (among them distinct names for `FnOnce`
     implementations: the Aeneas run of the live liability ends with exit code 1 on that name clash)
     and, for the funding accrual and the joint-observation acceptance, four scripts of the
     private overlay. Each is part of the private overlay.
   - Same text. For the private overlay, the claim "the theorems hold on the program's text at
     5b65de6c" rests on a comparison of the Lean files: the re-extraction's `Types.lean` and
     `Funs.lean` (and the external template) equal the proven ones, `Source:` positions included
     (empty diff).
   - Shared types and library models of the replays. The program's extractions of the live
     liability, the two-step close, the side step, the funding accrual and the acceptance are
     compiled with the type declarations and library models of the proven extractions, whose text
     equals the program's extraction but for the `Source:` positions of comments (for the funding
     accrual, 9 externals, and 44 + 15, declarations the same as the bases, 4 expected differences
     each, and `encode_header`, `MARKET_SOLVENCY_MAGIC` at the block boundary). The functions are
     compared by the Lean kernel (item 5); the type declarations and library models by text only.
   - The bridges. Each function of the program's extraction is proven equal to the function the
     overlay proved by `rfl` with all definitions unfolded (`with_unfolding_all rfl`): 117 for the
     live liability (the bridge of `aggregate_from_solvency` unfolds the new `empty_live_book`), 13
     for the two-step close, 9 for the side step, 26 for the funding accrual, 26 for the acceptance;
     then the overlay's theorems are rewritten onto it (`model_eq`). The definitions are the
     extraction's text, untouched; only the namespace and the imports change.
   - New proofs. `point_value_cmp` (the specification of its earlier body) and `empty_live_book`.
   - The new hand model. `point_value_cmp` compares two 4-tuples of `u64`: the extraction calls the
     library's `impl Ord for (W, V, U, T)`, `cmp`, which Aeneas leaves external. is written by hand
     from the library's definition (`core/src/tuple.rs`, `lexical_cmp!`): the first components
     compared, on `Equal` the next ones in order, the first answer that is not `Equal`, else the
     comparison of the last components. The overlay keeps its own model of the same function in its
     namespace.
   - Hand models taken from the overlay, word for word, that the chains reach (the
     axiom check, `hand` lines: constants of a `FunsExternal` module, or `opaque`): - live
     liability: `Option::or_else`, `Option::ok_or_else`, `Option::and_then`, `Option::as_mut`,
     `Result::or`, `PartialEq` of `Ordering`, `TryFrom<i128> for u64`, `i64::unsigned_abs`,
     `i128::unsigned_abs`, `RangeInclusive::contains`, slice `Iter::rposition`, and the library
     models `LibModel.search`, `back`, `items`; - side step: `Option::ok_or_else`, `Option::as_mut`;
     - checks: `Option::ok_or_else`, `RangeInclusive::contains`; - position shape: `TryFrom<i128>
     for u64`, `i64::unsigned_abs`, `i128::unsigned_abs`, `RangeInclusive::contains`; - two-step
     close: none; - encoder check: `MarketSolvencyVNext::encode`, declared `opaque`, never unfolded
     (item 9); - funding accrual and acceptance: the hand model of
     `MarketSolvencyVNext::validate_intrinsic` (with `solvencyIntrinsic`, `joIsZero`, `scanUntil`,
     `okOrBack`, `branchBack`), proven equal to the program's extraction of the check by the overlay
     at 14ee7551, whose `state/accounts.rs` is byte-identical to 5b65de6c's (sha256
     `b22420c5e224da44…` for both, by `git archive`); slice `Iter::all`, `Option<&T>::copied`,
     `PartialEq` of options, and `Iterator::all` (the default method, declared `opaque`, never
     unfolded). The axiom check does not list, as they are in a `Funs` module, the library models a
     script of the private overlay wrote into the private overlay: `From<u64> for i128`,
     `TryFrom<i128> for i16`, `i64::saturating_abs`, `i128::checked_shl`,
     `RangeInclusive::contains`, `Option::ok_or_else`, and `Clone` for `Option`. The program's
     extractions call the same text (item 4).
   - Declared hypothesis, unchanged. The statements on `solvency_encodes_to`, and some on
     `validate_live_inactive_unlatched_solvency`, `candidate_funding_accrual_vnext` and
     `candidate_accept_joint_observation_secure_vnext`, take as a hypothesis the answer of
     `MarketSolvencyVNext::encode`, kept `opaque` in those extractions, as at d9e5d56 (final3
     census, columns `assumed` and `statements_free`). Each of these functions also has statements
     free of it.
   - The axiom check. The axiom check's program, read only, loads each chain's owned
     modules (8 islands: one extraction per island, two extractions define the same root-level
     instance names) and lists, for every owned declaration, the axioms it reaches: `propext`,
     `Classical.choice`, `Quot.sound` only, everywhere; 0 declarations reach another axiom. The
     walker finds cycles (4 in the live liability island) and, in the encoder island, 10 structure
     declarations of `Interface.SolvencyEncodes` for which it reaches `Quot.sound` and `propext`
     where the stored table lists none. `#print axioms` on the 35 chain and headline theorems gives
     the same three axioms or fewer.
   - Builds. This contribution's 21 overlay modules and 5 repository modules are compiled with plain
     `lean` under the 2,500 MB cap, against the shared overlay build and the repository build at
     6bf0e76, read only. The overlay modules the chains import were checked by content against
     Lake's traces (sources and artifacts equal to the traces, 650 import edges, 0 mismatch). That
     build is at 6bf0e76 with a clean tree, and no Lean file changes between 6bf0e76 and d9e5d56
     (151 files added; `README.md`, `TRUST.md`, `modules.txt` and `scripts/check.sh` modified).

27. **The rows of `accounting/position.rs`, `close.rs` and `terminal.rs` on the release tree
   5b65de6c.** What the ten rows moved by this contribution (and the two functions that replace
   `candidate_increase_position`) rest on, one item at a time. Proven on a model extracted
   automatically from the Rust by an unverified translator.
   - The translator. Charon and Aeneas (toolchain `bin-nightly-20261125`) translate the program's
     source at the release 5b65de6c (`git archive 5b65de6c programs` of the program repository, its
     56 engine files checked blob by blob against `git ls-tree 5b65de6c`, engine tree 35112c97, no
     Rust source changed) into Lean. They are not verified. Each of the eleven LLBC files (`vfee`,
     `convw`, `live`, `candopen`, `capdec`, `incat`, `lclose`, `lfull`, `tcol`, `ldec2`, `ldenc`)
     embeds only engine files byte-identical to 5b65de6c.
   - The overlay's commands and post-processing. Each extraction repeats the command of the overlay
     whose text it replaces (start points, `--opaque` list, e2's, the new `incat`: start from
     `candidate_increase_position_at` and `increase_entry_price`, the account encoders, the ring
     plan and the claim total opaque), and the Aeneas output goes through the post-processing the
     overlay applied: the shared post-processing script; for the planners two scripts of the
     private overlay (tokens unchanged) and, for `ldenc`, a
     script of the private overlay (4 call sites); `lfull` the first only.
   - Same text. Four rows rest on extractions whose text the release does not change: `vfee`,
     `convw` and `candopen` give an empty `diff` of `Types.lean`, `Funs.lean` and the external
     template, `Source:` positions included; for the private overlay the 36 declarations
     `candidate_open_allocation` reaches are the same text, positions included. That the island the
     private overlay with its base is the program's extraction rests on the block-by-block check,
     rerun on `vfee` with the counts.
   - The replayed layers. Where the release text differs (the `Source:` comments of
     `candidate_decrease_position`; the closure of `aggregate_from_solvency` and the new
     `empty_live_book` in the four planners' extractions), the program's text is compiled in the
     overlay and each of its definitions is proven equal to the one the overlay proved by `rfl` with
     all definitions unfolded (`with_unfolding_all rfl`, 17, 29). Only the declarations that depend
     on the changed text are compiled (closure by exact name tokens); the others are the, whose text
     is the re-extraction's, `Source:` positions apart: per planner chain, of the declarations the
     planner reaches, 11 to 28 differ from the re-extraction in `Source:` positions only
     (`solvency.rs`, `position.rs`, and the opaque encoder's line in `accounts.rs`), the rest are
     the same text positions included, and up to 6 are core-library externals that the overlay
     models by hand where the release template has an `opaque`. The layers nest so that Lean
     resolves a re-declared name first; the private overlay checks in Lean that no definition of a
     layer uses a the overlay constant where the layer or an enclosing one declares its own (90
     definitions, 0). The chain theorems are restated on models written with the program's
     functions, the other fields the overlay's; `model_eq` rewrites them by the bridges onto the
     overlay's model, and the overlay's theorem, imported read only, concludes.
   - Shared types. is compiled with the private overlay's types and library models, and the
     planners' layers with the: their text equals the release extraction's but for `Source:`
     comments. They are compared by text only.
   - The Increase. `Spec/IncreaseAt.lean` (repository) is written by hand, on integers, with no
     extracted code: `entryPrice` lists the refusals of `increase_entry_price` in the order of the
     code; `increaseAt` takes the checks of the former specification `RealSpec.IncreaseM.increase`
     word for word, then the entry price (`entryAt`), then the allocated atoms and the revision.
     That they are the Rust's behaviour rests on the two equality proofs (every input) against the
     extraction in the private overlay (its 20 new declarations, word for word from `incat`, every
     other name the same text as the base's, `Source:` positions included, the externals apart). The
     steps of the private overlay up to the remainder are the word for word. The three `U256`
     operations are proven to answer as `Interface.Increase.U256Exact` states.
     `PositionVNext::encode` is an `opaque` constant of the bases (`--opaque`, as the former chain):
     the statements hold for every answer of the encoder.
   - Hand models. Those the chains reach, as the axiom check lists them (`hand`
     lines: constants of a `FunsExternal` module, or `opaque`), all the overlay's word for word:
     `LibModel.back`, `items`, `search`; slice `Iter::rposition`, `PartialEq` of `Ordering`,
     `Option::and_then`, `ok_or_else`, `Result::and_then`, `map_or`, `RangeInclusive::contains`,
     `TryFrom` (u128 → u64, i128 → u64, u64 → i64), `i64::signum`, `i64::unsigned_abs`,
     `i128::checked_div_euclid`, `checked_rem_euclid`; and the `opaque` `PositionVNext::encode`. Not
     listed by the axiom check because they sit in a `Funs` module: the five hand models of the
     private
     overlay, word for word from the private overlay (`RangeInclusive::contains`, TRUST section 4
     item 8), on which rests as the private overlay's chain does. The restated chains reach the hand
     models of the overlay's chains.
   - Not covered here: `aggregate_from_solvency` and `empty_live_book` on their own (not a statement
     about `aggregate_from_solvency`); the crowd premium's functions; what the wrapper passes as the
     merged entry price.

28. The closure `own_after` of the wrapper's `open_crowd_premium`
   (`programs/colada-wrapper/src/instructions/collateral_vnext.rs:3408-3426`, release commit
   5b65de6c). The wrapper is not part of the engine's extractions; the closure is written by hand in
   the private overlay, from the Rust text, in the types of the premium's extraction.
   It calls the extracted `q64_ratio_floor` and the extracted conversion of `ColadaError` into
   `EngineError`; `increase_entry_price` is read through its specification
   `RealSpec.IncreaseAt.entryPrice` (its own extraction answers that specification on every input);
   `i64::unsigned_abs` is the hand model `uabs`, the text of its model in section 3. Taken as given,
   not modelled: the account borrow and the two reads at bytes 160 and 168 are an input `read`
   (`none` when the borrow fails or the account holds fewer than 176 bytes), and
   `map.position.unwrap` succeeds. The assignment `merged_entry = merged` is the separate function
   `merged`, since the extraction's `FnOnce` has no output for a captured `&mut`. Charon and Aeneas
   translate `open_crowd_premium` and the closure from the release source (`--start-from` on
   `open_crowd_premium`; Charon 698 MB, Aeneas 325 MB, no body refused; LLBC 1,546,029 bytes, sha256
   starting a11fc0ff64c8acd4). That translation calls eight declarations outside it
   (`increase_entry_price`, `q64_ratio_floor`, `crowd_premium_quote_e6`, `AccountView::try_borrow`,
   `Ref::deref`, `i64::unsigned_abs`, `From<ColadaError> for EngineError`, `From<EngineError> for
   ProgramError`) and four types, given definitions in the overlay's and `TypesExternal` (no axiom):
   `q64_ratio_floor` as the engine's extraction of it, the premium's, `increase_entry_price` by its
   specification `RealSpec.IncreaseAt.entryPrice`, the borrow as the account's data (it does not
   fail: the borrow's refusal, read as `InvalidAccountData`, is not covered by the translation),
   `Ref::deref` as the identity, `i64::unsigned_abs` as the absolute value, `From<ColadaError>` as
   the discriminant; the other two, not called by the closure, as stand-ins. With those definitions
   the translated closure body typechecks, answers the closure's specification on every input and
   gives the hand model's answer (section 5, item 146); its `FnOnce` instance does not typecheck
   (its `call_once` returns the closure's state with the answer, for the captured `&mut
   merged_entry`, where the instance's type has the answer only), nor does `open_crowd_premium` (it
   destructures a pair from `crowd_premium_quote_e6`, whose declared type has no state); they are
   left out of the overlay's copy of the translation. That copy declares under its own namespace,
   with the same definitions, the four `Discriminant`

### 5. Choices in the `Interface/` statements

1. **One structure pair per island.** `Model` lists the extracted functions with the signatures
   Aeneas gives them; `Refines (m : Model)` is a `Prop` structure of statements about them. A
   headline theorem holds for every `m` with `Refines m`.
2. **Reading a result.** `Interface.Refines code x f s` says that the extracted call `x` returns
   (no panic, no failed arithmetic check, termination) and that its Rust `Result`, with `Ok v` read
   as `f v` and `Err e` read as `code e`, equals the specification's answer `s`.
3. **Errors.** A `Model` whose functions return errors carries an abstract error type `E` and a map
   `code : E → Nat`. In the overlay, `E` is the engine's `error::EngineError`; `code` sends
   `Custom c` to `c` and the five other variants to `2^32 + k`: `InvalidArgument` (k = 0),
   `InvalidInstructionData` (1), `InvalidAccountData` (2), `ArithmeticOverflow` (3),
   `UninitializedAccount` (4). This encoding belongs to this repository: it gives distinct errors
   distinct codes, and it is not the Solana runtime's encoding. The statements use the
   `ColadaError` discriminants `Overflow` = 12, `TradingSessionScopeExceeded` = 63 and
   `TradingSessionLaneTopologyInvalid` = 66 at 8f7606dd, `InvalidOraclePrice` = 29 at c28dc4d3,
   and, at 65ad1449, `InvalidConfig` = 10, `Underflow` = 13, `ExecutionBoundsExceeded` = 36,
   `PoolMinimumOutNotMet` = 103 and `NetExposureLimitExceeded` = 131; the Instances check each code
   on the extraction.
4. **Copied reading definitions.** Some statements need a definition that the overlay's proofs use:
   `bytes`, `lane`, `laneCond`, `lanesFrom`, `market`, `inc`, `marketCond` and `marketsFrom`
   (`Interface/Session.lean`), `leValue` and `leNum` (`Interface/Bytes.lean`), `tickerChar` and
   `tickerOk` (`Interface/OracleAdmit.lean`), `magic`, `headerOk` and `t1Rule`
   (`Interface/Liveness.lean`), `isOpen`, `isCloseFull` and `tri` (`Interface/QuoteExecution.lean`),
   and the exit-timeout `rule` (`Spec/ExitTimeout.lean`). Each is a copy; the Instance proves the
   copy equal to the overlay's definition, by `rfl`, by unfolding, by cases or by induction, so a
   statement here means what the overlay proves.
5. **Abstract account types.** `Interface/Codec.lean`, `Interface/Cross.lean` and
   `Interface/PoolFee.lean` leave the account structures abstract, read through field projections
   that the Instance sets to the Rust struct fields. Their statements describe a call that succeeds:
   they say nothing about when it fails, nor about the encoded bytes.
6. **Panics stated as such.** On data shorter than 140 bytes, `t1` is stated to return
   `fail .panic` (`Interface/Liveness.lean`, `Headline/Readers.lean`), as the extraction does.
7. **Specifications shared with the overlay.** The overlay's equality proofs import the `module`
   specifications of this repository directly (`Spec/SessionM`, `Spec/SessionOrder`,
   `Spec/OracleBudget`, `Spec/CandOpenM`, `Spec/SecureCandidateM`, and those of items 8, 15 to 17,
   19 and 20), and the reused files of `ColadaEngine/`. Its plain proof files use copies of the
   other specifications and properties; its gate compares each copy with the file here, apart from
   the import lines (25 copies, 0 differences on 2026-11-30). Its Instances import `Interface/` and
   `Headline/`.
8. **Islands without an `Interface/` statement yet.** The equality proofs of `route`, of part of
   `state`, and of `quote`, `policy`, `guard`, `pnl` and `secure` at 8f7606dd, are plain Lean files
   (`funding` and `margin`: item 15; `convert`: item 16; `accounting::pool`, `exposure` and
   `session`: item 20; `state::accounts`: item 46; the 18 proven `route` functions and three proven
   with them: item 47). A `module`
   file cannot import them, and a plain Instance file passes the 2.5 GB memory cap used for this
   work (the import base of a plain file alone passes it). For these islands the link between the
   specifications here and the Rust is made in the overlay, not in `Interface/`. At 006d4f53, the
   proofs of `quote` (with `policy` and `guard`) and `pnl` are
   `module` files, which import the `module` specifications of this repository (`Spec/QuoteM`,
   `Spec/PolicyM`, `Spec/QuoteAdmitM`, `Spec/QuoteResizeM`, `Spec/QuoteCloseM`, `Spec/QuoteModesM`,
   `Spec/FundingM`, `Spec/PnlCloseM`); `Interface/Quote.lean` states ten `quote` functions and
   `Interface/Pnl.lean` six `pnl` functions (item 14); `Interface/Policy.lean` and
   `Interface/QuoteExecution.lean` state the other 28 `quote` functions (item 22).
9. **`import all`.** Seven Instances use `import all`: six (`CandOpen`, `OracleBudget`, `PoolFee`,
   `SecureStep`, `Session`, `SessionArith`) on the overlay file they restate, to read bodies the
   module system does not export, and `ProtectiveTimeout` on the checked subtraction of the Aeneas
   library (item 24). It adds no definition and no axiom.
10. **Session conversions.** `legit_metric_values`, `as_i64` and `as_i64_u128` are proven on their
    own extraction from `crate::session::legit_metric_values` at 8f7606dd. In that extraction the
    hand models of `TryFrom<u64> for i64` and `TryFrom<u128> for i64` compare the value with
    `2^63` on `Nat` and, below it, build the `i64` from the value's low 64 bits; from `2^63` on
    they return the error. The `session` extraction keeps its earlier form of the same two models
    (a `match` on `IScalar.tryMkOpt .I64`): unfolding that form makes Lean recurse too deep on the
    literal `2^63`, and no theorem unfolds it. The other session proofs are unchanged.
11. **Error conversions, 16-byte values and `U256`.** The `error` conversions are proven on the
    census extraction of the crate at 8f7606dd, `num::bytes` on the `session` extraction, and the
    seven `num::u256` functions without an `iter_mut` limb loop (`from_u64`, `from_u128`,
    `from_limbs_le`, `compare`, `checked_shl_64`, `bit`, `try_u64`) on their own extraction. None of
    them needs a hand model. `Interface/Error.lean` reads a `MathError` as `Interface.Error.MathErr`
    and states the `ColadaError` code each one becomes (`mathCode`); `Interface/U256.lean` reads a
    `U256` as the value of its four limbs (`limbValue`, the least significant limb at index 0) and
    its `MathError` through the same `MathErr`.
12. **Program candidate 006d4f53.** `accounting::solvency::step_side` and the episode readers
    `read_u64`, `read_i64` are proven on their own extractions at 006d4f53.
    `Interface/SolvStep.lean` reads the three fields of `SideAggregatesVNext` as numbers (`Side`),
    states the step as `step`, with the codes 12 (`Overflow`) and 13 (`Underflow`), and says that an
    error leaves the aggregates unchanged. `Headline/SolvStep.lean` states the bound of
    `long_entry_max` for a list of open longs given as an argument; it does not say which positions
    a market holds. `Interface/EpisodeRead.lean` states the readers when `offset + 8` is at most
    `usize::MAX`: above it, the extracted `offset + 8` fails, as the Rust addition overflows. The 4
    `secure` functions are proven again on their extraction at 006d4f53, in a `module` file, against
    `Spec/SecureCandidateM.lean`: the constants, `StepMode`, `Reference`, `clampNat` and the breaker
    of `ColadaEngine/Spec/Secure.lean` word for word, and the step of 006d4f53 (`candidateStepAt`).
    `Interface/SecureStep.lean` reads a `SecureReferenceVNext` through its four fields and a
    `SecureStepMode` through the Instance's `mode` (the mode of the same name); it states the steps
    from a reference price at most `P_MAX_Q32` (for `secure_reference_step_at`, at a rate below
    `2^55`) and the breakers for a reference price below `2^114`.
13. **Program candidate 3131d3ec.** `plan_trader_ring` and `advance_trader_ring` are proven on their
    own extraction at 3131d3ec, from the two functions, with the hand model of `Option::ok_or_else`
    of section 3. `Interface/Ring.lean` reads a ring as the values of its 50 cells (`cell`, the cell
    of index `i` at position `i`), a `TraderRingApplyPlanVNext` through its seven fields (`Plan`)
    and each side of an `OwnerBucketTraderVNext` through its cells, mature amount, cursor and
    maturity slot (`Side`); the Instance's readers `owner` and `fee` pick the fields of the side,
    and `isOwner` sends `Owner` to the owner side. The statements use the codes 12 (`Overflow`), 75
    (`OperationSequenceMismatch`) and `2^32 + 2` (`InvalidAccountData`). For an `Err` of
    `advance_trader_ring`, they say nothing about the returned bucket. The extraction of the fee
    side of `advance_trader_ring` repeats the loops of the owner side; the overlay proves the two
    copies equal by `rfl`. `checked_bucket_claim_total`, which Aeneas does not translate (the
    signature of `Chain::try_fold`), is called by neither function, and no statement here depends on
    it (section 4 gives the specification that a theorem using it takes as a hypothesis). The seven
    `num::u256` functions of item 11 have at 3131d3ec an extraction identical to the private
    overlay, one source line comment aside.
14. **`quote` and `pnl` at 006d4f53.** `Interface/Quote.lean` reads `ParentMarketPricingV1`,
    `ParentRuntimePricingV1` and `ParentExecutionQuoteV1` through their fields (`Model.market`,
    `Model.runtime`, `Model.quote`) and the four pricing fields of `MatcherMarketVNext` as a
    market; the Instance sets each reader to the field of the same name. The error of
    `max_abs_execution_closeout_price_parent_v1`, a `MatcherError`, is read through `mcode`, which
    the Instance sets to the variant's number. `Interface/Pnl.lean` reads the errors of the
    specifications as `EngineError` codes (`fundingCode`, `mathCode`, `closeCode`: `Custom(n)` as
    `n`, the other variants as in item 3), reads a `MathError` through `math`, stated one to one,
    and reads the solvency record that `close_owner_delta` tests through `funded_loss.is_some()`
    and `secure_reference.is_none()`. The Instance proves each code equal to the code of the
    overlay's error map, variant by variant. `funded_signed_floor` is stated when its quotient plus
    one is below `2^127`, the condition of the overlay's theorem; both calls from
    `funded_net_and_capped` have a quotient below `2^109`. The source of these functions at
    3131d3ec is that of 006d4f53.
15. **`funding` and `margin`.** Their proofs are `module` copies of the plain proofs, on the same
    extractions at 8f7606dd, against `module` copies of their specifications (`Spec/FundingM`,
    `Spec/FundingRevM`, `Spec/MarginM`). Two of them need more elaboration steps in the `module`
    form: `div_i128_floor` and `margin_requirement_ceil` carry a heartbeat limit of `10^6`, as
    `div_i128_floor` does in the `pnl` proofs. `Interface/Funding.lean` reads a `FundingIndexStepV1`
    through its five fields (`Model.step`). The codes are `Custom(12)` (`Overflow`), `Custom(35)`
    (`StateVersionMismatch`), `Custom(115)` (`InitialMarginOutOfRange`) and `2^32 + 3`
    (`ArithmeticOverflow`); the Instances check each one by `decide` on the extraction.
    `div_i128_floor` and `funding_pnl_for_signed_size_values` are stated in `Interface/Pnl.lean`, on
    the extraction at 006d4f53.
16. **`convert`.** The proofs of its four functions that do not use `U256` are a `module` copy of
    the plain proof, on the same extraction at 8f7606dd, against a `module` copy of their
    specifications (`Spec/ConvertM`: `ColadaEngine/Spec/Convert.lean` and `Spec/ConvertBasic.lean`,
    word for word). At 006d4f53 and 3131d3ec, `convert.rs` differs from 8f7606dd in
    `compose_confidence_bps` and a test module; the bodies of the four functions are the same, one
    line lower. `Interface/Convert.lean` reads a `MathError` as `ColadaEngineM.MathError` (`math`,
    one to one: `math_inj`) and a `PriceBoundsQ64` through its two fields (`Model.bounds`).
17. **Program candidate 65ad1449.** `net_exposure_within_limit` is proven on its own extraction at
    65ad1449 (taken with `--start-from` on the function and on `ColadaError`), against
    `Spec/NetM.lean`, in a `module` file. Aeneas translates its helper `wide` (a 64 × 64-bit product
    from four 32-bit products) and its limb comparison as written: no hand model and no `U256`.
    `Interface/Net.lean` reads the candidate through `gross_floor_normalized_base_q64` and the long
    base of its side aggregates; a `ColadaError` is numbered by its discriminant, and the Instance
    checks by `rfl` that `NetExposureLimitExceeded` is 131.
18. **Every extraction taken again at 65ad1449.** Charon and Aeneas were run at 65ad1449 with the
    command of each extraction that the overlay's proofs use (32 commands), and each output was
    compared with the overlay's file after the same post-processing, source line comments aside.
    17 are identical. 11 differ in nothing but the variant `NetExposureLimitExceeded` in
    `Types.lean`, with an identical `Funs.lean`: `funding`, `margin`, `exposure`, `session`,
    `error`,
    `accounting::pool`, the open cost and pool fee of c28dc4d3, `step_side`, `quote` and `pnl` at
    006d4f53, and `accounting::ring` at 3131d3ec. The overlay now holds the 65ad1449 files of these
    11, and every proof builds on them. The Charon output of `cross` is identical apart from
    `ColadaError`; Aeneas on its moves passed the 2.5 GB cap (the moves together, and each move
    alone; the `--opaque` pattern given for the two encoders did not match them), so at 65ad1449 the
    proofs of the 8 functions of `cross` stayed on their extraction at 8f7606dd (item 26). The
    extractions of `quote`, `pnl` and `secure` at 8f7606dd differ as they did at 006d4f53, where
    their functions were proven again (items 12 and 14).
19. **Exit functions at 65ad1449.** Seven functions of `accounting::{liquidation, close, terminal}`
    are proven on their own extraction at 65ad1449 (`checked_secure_fill` opaque, section 4),
    against `Spec/Incentive.lean` and `Spec/CloseExit.lean`, in a `module` file: the forced-close
    incentive (both kinds), the terminal liquidation and settlement incentives, the closed terminal
    surplus route, `close_only_valuation_live_vnext`, `decrease_remaining_allocated_atoms` and
    `degraded_close_price`. `Interface/Incentive.lean` reads each plan through the fields these
    functions read or write (released atoms, free atoms, payable claims, fee claim, fee ring cell,
    reward, reward revision, terminal total, backing, the final status as `liquidated`) and states
    each write through a setter (`setL`, `setP`, `setT`, `setF`, `setS`); the Instance sets each
    setter to the Rust struct update of the same fields, so a successful call returns the input plan
    with these fields written and the others unchanged. `Interface/CloseExit.lean` reads a position
    through its allocated atoms and its signed size. The 9 plan appliers of the same extraction are
    stated in `Interface/ExitApply.lean` (item 23).
20. **`accounting::pool`, `exposure` and `session` in `module` form.** At 65ad1449, their proofs
    are `module` copies of the plain proofs, as in items 15 and 16, against `module` copies of
    their specifications (`Spec/PoolM`, `Spec/PoolCountM`, `Spec/PoolFeeM`, `Spec/ExposureM`,
    `Spec/ExposureRiskM`, `Spec/SessionArithM`), and the plain copies left the overlay's gate. The
    proof of `vnext_pool_close` carries a heartbeat limit of 200,000 in the `module` form.
    `Interface/Pool.lean` reads a margin account through its pool
    fields (`Margin`), the result of an add through its margin account and minted shares, and an LP
    position through its shares, pending claim and fee checkpoint. `Interface/Exposure.lean` reads
    a FeedOI account through its open-interest fields (`oi`), its funded filled notional and funded
    count (`filled`, `count`: bytes 0..16 and 16..24 of `reserved`, little-endian), and two
    erasures: `frame`, the account with its open-interest, count, revision and last-mutation fields
    set to zero, and `rest`, the account with the 24 funded bytes set to zero. "No other field
    changes" is `frame k = frame f` for the open-interest writes, and `rest k = rest f` for the
    funded adjustment.
21. **The wrapper's net test.** `Spec/WrapperNetGate.lean` is a hand specification of code of the
    program's wrapper (`open_finalize`, `collateral_vnext.rs`:3326-3352 at d8a4d29f), which is not
    extracted: a stored floor of 10,000 bps or more skips the net test, a floor of 0 is read as
    `NET_FLOOR_DEFAULT_BPS` (500 bps), and the open is refused when `net_exposure_within_limit` at
    the floor and `net_exposure_above_floor_allowed` both answer false (the call of
    `net_exposure_above_floor_allowed` runs when the call at the floor answered false). The
    specification reads the backing of that call as the value the call at the floor reads (at
    d8a4d29f the wrapper read it with `core::ptr::read_volatile`; at 30481b06, whose engine is
    that of d8a4d29f, the wrapper passes the same field directly), and takes the aggregates
    before the trade that the wrapper passes (`current_solvency`) as inputs. `gate65` keeps the
    test of 65ad1449 (a limit of 0 read as 1,000 bps, one call).
    `Headline/WrapperNetGate.lean` composes the specification with the extracted functions
    (`Interface/NetFloor.lean`). No theorem says that the wrapper follows the hand specification.
22. **Session arithmetic, admission rules and the other `quote` functions.**
    `Interface/SessionArith.lean` states the six `session` functions of item 20 that
    `Interface/Session.lean` does not state, on the `session` extraction at 65ad1449; it reads a
    `TraderLegitState` through its flags and its count of qualifying resolved cycles, and uses the
    codes 12 (`Overflow`) and `2^32 + 2` (`InvalidAccountData`). `Interface/Policy.lean` states the
    11 admission rules of `quote::policy` and the 2 guard-order functions of `quote::guard` proven
    at 006d4f53 that `Interface/Quote.lean` does not state; `validate_numeric_envelope` answers
    `MatcherError::Overflow` (2) through `EngineError::Custom`. `Interface/QuoteExecution.lean`
    states the 15 other `quote` functions. It reads a `VNextMode` and a `PositionResize` through
    the Instance's readers `spec_mode` and `spec_resize`, which send each variant to the mode of
    the same name (`spec_mode` is stated one to one), a `PositionVNext` through the ten fields that
    `position_resize` reads (`Model.pos`), a `CollateralObservation` through its two input slots,
    a `[u64; 3]` through its three entries (`tri`), and the two pricing structures through their
    fields. The proofs are those of item 8 at 006d4f53, on the `quote` extraction at 65ad1449
    (item 18).
23. **Plan appliers at 65ad1449.** The 9 functions of the private overlay that apply a plan to an
    account (`apply_live_close_full_margin_plan` and `apply_live_close_full_position_plan`, the
    terminal collect of a margin, bucket, position and solvency account, the terminal finalize of a
    margin, position and solvency account) have no specification file and no equality proof in the
    overlay: the Instance proves the statements of `Interface/ExitApply.lean` on the extraction, 6
    by `rfl`, the collect and the finalize of a position by cases on the forced-close kind (1 or
    not) and on the pending episode (1 or not), and the collect of a solvency account through the
    monad law `bind_tc_ok` of the Aeneas library (`Result` is an interaction tree whose bind does
    not reduce by `rfl`). `Interface/ExitApply.lean` leaves the four account types and the three
    plan types abstract, reads each plan through the fields the appliers read and an account through
    the three fields they test or keep (`allocated_user_atoms_total`, `forced_close_kind`,
    `episode_pending`), and states each write through a setter (`setMargin`, `setBucket`,
    `clearPosition`, `collectPosition`, `finalizePosition`, `setSolvency`, `setSolvencyFinal`). The
    Instance sets each setter to the Rust struct update of the fields named in its documentation, so
    each applier returns the input account with these fields written and the others unchanged. Read
    in this repository alone, the statements say that each applier never fails and that its result
    is the setter applied to the input account and to the plan fields named.
24. **Protective settlement timeout at 65ad1449.** `validate_protective_settlement_timeout_vnext`
    (liquidation.rs:138) is extracted alone at 65ad1449 (`--start-from`, one hand model:
    `Option::is_none_or`). The Instance proves the statement of `Interface/ProtectiveTimeout.lean`
    against `Spec/ProtectiveTimeout.lean` by cases on the market status, the incident flag and the
    two checked subtractions; it reads the body of the Aeneas library's checked subtraction with
    `import all`, as the private overlay does. `Interface/ProtectiveTimeout.lean` reads a
    `MarketMarginVNext` through its status, mapped one to one onto the states of the specification
    (`spec_status`), and through its three incident fields; the refusal is
    `ColadaError::ProtectiveSettlementNotEligible` through `EngineError::Custom` (code 109). Read in
    this repository alone, the statement says that the function never fails and answers `Ok` exactly
    when the rule of the specification admits.
25. **Program candidate d8a4d29f.** The engine of d8a4d29f was exported from the git objects of the
    program repository, and Charon and Aeneas were run there with the commands of the 34 extractions
    taken at 65ad1449, and Charon alone on `cross`. Each output is, byte for byte, the 65ad1449
    output of the same command, apart from three source-line comments in the extraction of
    `net_exposure_within_limit`, whose source moved 8 lines; the overlay now holds that file, and
    every proof builds on the d8a4d29f files. `point_value_cmp` and
    `net_exposure_above_floor_allowed` are proven on their own extraction (taken with `--start-from`
    on the two functions, the three constants and `ColadaError`, two hand models, section 3),
    against `Spec/NetFloorM.lean`, in a `module` file. That extraction holds its own copy of
    `net_exposure_within_limit`, whose text is that of the private overlay, with the proof of item
    17 word for word. For `point_value_cmp`, the proof names each 128-bit intermediate value and
    shows it equal to its integer value, so no step wraps. `Interface/NetFloor.lean` extends
    `Interface/Net.lean` with the side aggregates type, read through its long base and its short
    entry notional, the two functions and the three constants; the Instance checks the constants by
    `rfl` on their definitions.
26. **`cross` at d8a4d29f.** Charon and Aeneas were run on `crate::cross` at d8a4d29f with
    `--opaque 'crate::state::cross::_::encode'`, the pattern that matches the two account encoders
    (the pattern of item 18 named their `impl` blocks and matched nothing), and the Aeneas option
    `-sequential` (one task at a time; on the exit extraction of item 19 it gives byte-identical
    files at half the memory). Aeneas translates the 8 functions with no refused body (peak
    122 MB). The 13 definitions of `Funs.lean` (the 8 functions, the derived `Clone` of the bucket,
    the allocation and its status, the derived `PartialEq` of the status, and `From<ColadaError>`
    for `EngineError`) are those of the extraction at 8f7606dd, source line comments aside, and
    `Types.lean` adds the variant 131; the extraction at 8f7606dd held the bodies of the two
    encoders and of their helpers, which no proof unfolded. No hand model of a library function is
    needed, and no post-processing rule applies. The overlay now holds this extraction, and the
    proofs of the 8 functions and the Instance of `Interface/Cross.lean` build on it.
27. **Close rewards at d8a4d29f.** `candidate_accrue_close_reward_vnext`,
    `candidate_claim_close_reward_vnext` and `candidate_forfeit_close_reward_vnext`
    (`accounting::liquidation`) are proven on their own extraction (taken with `--start-from` on the
    three and on `spend_funded_loss` and `apply_live_close_full_solvency_plan` of
    `accounting::solvency`, with `-sequential`, no refused body, no hand model, no post-processing
    rule applies), against `Spec/CloseReward.lean`, in a `module` file. `Interface/CloseReward.lean`
    reads a reward through its two amounts, settlement epoch, revision and paid nonce (`rdR`) and
    through its other fields (`idR`), and a market margin account through its settlement reward
    epoch, payable claims, recognized raw atoms, pending settler reward atoms and revision (`rdM`)
    and through all its fields but the last four (`idM`). The Instance sets `idR` and `idM` to the
    account with those fields at 0, and proves that the two readers together determine the account
    (`reward_ext`, `margin_ext`): the statements that a successful call keeps `idR` and `idM` say
    that it writes no other field. `same` is the test that the reward and the margin name the same
    market, incarnation, collateral descriptor and descriptor hash; the Rust joins these four tests
    and those of the revision and the paid nonce with `||` under one error, and the specification
    makes them as one test. Aeneas translates the test `payout_atoms == 0 && reward.settlement_atoms
    == 0` as two nested tests and copies the code after it into both branches; the two copies are
    the same term, and the proof folds them into one.
28. **Solvency at the close, at d8a4d29f.** `spend_funded_loss` and
    `apply_live_close_full_solvency_plan` (`accounting::solvency`) are proven on the extraction of
    item 27, the first against `Spec/SolvencyClose.lean` on every input, the second equal to a
    record update that writes the observation, the four funding fields of the accrual candidate,
    the six fields that `LiveLiabilityCandidate::store` writes, the plan's next revision and next
    funded loss (it never fails). `Interface/SolvencyClose.lean` reads a solvency account through
    those fields and through its 17 other fields (`idS`); the Instance proves that these readers
    together determine the account (`solvency_ext`), so the statement that the call keeps `idS`
    says it writes no other field. `spend_funded_loss` returns an `Option<FundedLossVNext>`: a
    market without a funded loss gets `None`, and the specification reads the answer through the
    remaining allowance and the spent total (`rdFL`). The Rust tests the loss against the allocated
    atoms and the gross credit against the entry notional, then makes `checked_sub` and
    `checked_add` under the same error; the specification makes these four tests one test.
29. **Settler reward reclassification at d8a4d29f.** `candidate_reclassify_frozen_settler_rewards`
    (`accounting::liquidation`) is proven on the extraction in the private overlay, taken with
    `--start-from` on it and on `candidate_expire_settler_rewards`, `liquidation_reward_cap_atoms`,
    `closeout_capacity_sufficient_vnext` and `candidate_enter_non_oracle_incident_vnext`, with
    `--opaque` on the account encoders of `state::accounts` and on the three `U256` conversions
    (section 4) and `-sequential`; no refused body; the post-processing renames 7 `FnOnce`
    implementations (rule 5). It is proven against `Spec/SettlerExpiry.lean`, on every input on
    which the margin encoder returns. The specification takes the encoder's two answers, on the
    margin and on the candidate, as parameters; `Interface/SettlerExpiry.lean` reads them through
    `encAnswer`, and names the candidate's margin `next` (the margin with no pending settler reward
    atoms, the epoch and the revision plus one). The Instance proves that a successful call returns
    `next`, that `next` keeps every other field (`next_keeps`), and that the readers determine the
    account (`margin_ext`). `same` and `ready` join the tests that the Rust makes one after the
    other under one error each (`CollateralProfileMismatch` for the four binding tests,
    `OperationSequenceMismatch` for the five state tests). This extraction cannot be imported with
    the private overlay in one Lean file: both declare the same root-level discriminant instance of
    `ColadaError`, so the helper lemmas of the private overlay are copied into the private overlay.
30. **Reward cap and closeout capacity at d8a4d29f.** `liquidation_reward_cap_atoms` and
    `closeout_capacity_sufficient_vnext` (`accounting::liquidation`) are proven on the extraction of
    item 29, against `Spec/CloseoutCap.lean`, on every input on which the wide conversion each one
    calls returns. `Interface/CloseoutCap.lean` reads that answer as the conversion returns it: a
    `U256` as its value (`Interface.U256.value`), a `MathError` as `Interface.Error.MathErr`
    (`wide`), or, after `Result::ok`, as an optional value (`wideOk`); `fifty` is the `U256` of
    50,000,000 that `U256::from_u64` builds. The specification narrows a value as
    `try_u64.unwrap_or(u64::MAX)` does: the value below `2^64`, `u64::MAX` from `2^64` on; on a
    conversion error, the capacity check reads `u64::MAX` too, as the Rust does
    (`.ok.and_then(...).unwrap_or(u64::MAX)`). The certificate test is the closure the Rust passes
    to `Option::filter` (the hand model of item 29); its `checked_add(1) == Some(revision)` is read
    as `source + 1 = revision` on integers, which is false on an overflow since the revision is
    below `2^64`. copies the `U256` limb lemmas of the private overlay for this extraction's `U256`,
    for the reason of item 29.

31. **Cross principal, decrease and pending return.** `candidate_cross_principal`,
    `candidate_cross_decrease` and `candidate_cross_pending_return` (`cross`, d8a4d29f) were
    proven outside this repository with no `Interface/` statement. `Interface/CrossCalls.lean`
    states what a successful call returns, as the overlay's theorems give it: an implication from
    `ok (Ok _)`, not an equality with a specification, and nothing on the errors. Each account is
    read through the fields the call writes and through the rest of its fields (`keepB`, `keepD`,
    `keepP`: the account with those fields at a fixed value), so a call that keeps that reader
    writes no other field. The status of an allocation is read as `Status`, variant by variant.
32. **The callers of the Open fee at c28dc4d3.** `candidate_open_allocation_with_pool_fee` and
    `candidate_increase_allocation_with_pool_fee` (`accounting::position`) are stated through
    `candidate_open_pool_fee`: a successful call returns what the Open fee returns on an
    allocation candidate (for an Open, the one `candidate_open_allocation` returns), so the
    statements of `Interface/PoolFee.lean` apply. Nothing is stated on the allocation step itself.
33. **Bucket appliers and terminal entry at d8a4d29f.** `apply_live_close_full_bucket_plan`,
    `apply_live_decrease_bucket_plan` (`accounting::close`),
    `apply_terminal_finalize_bucket_plan_vnext` and `candidate_enter_terminal_margin_vnext`
    (`accounting::terminal`) are proven on the extraction in the private overlay, taken with
    `--start-from` on the four, with `--opaque` on `apply_trader_ring_plan`,
    `checked_bucket_claim_total`, the account encoders of `state::accounts`, the wide conversions,
    the `U256` operations and the `q64` products; no refused body; the post-processing renames 4
    `FnOnce` implementations (rule 5). The three appliers are proven equal to the record update
    their Rust writes, whatever the ring applier returns on each ring. `Interface/BucketApply.lean`
    reads a bucket through the fields an applier writes and through the rest of its fields (`keep`,
    as in item 31), and a decrease through `RealSpec.CloseExit.remaining`, the specification of
    `decrease_remaining_allocated_atoms` (item 19), which this extraction translates again and which
    is proven again on it. The terminal entry is proven against `Spec/BucketApply.lean` on every
    input on which the margin encoder returns; a successful entry returns `settled` (status
    `Settled`, the revision plus one), which keeps every other field (`keepM`). The lifecycle of a
    market is read as `Lifecycle`, variant by variant. This extraction cannot be imported with the
    private overlay in one Lean file (item 29), so copies the helper lemmas it needs.
34. **Non-oracle incident at d8a4d29f.** `candidate_enter_non_oracle_incident_vnext`
    (`accounting::liquidation`) is proven on the extraction of item 29, against
    `Spec/Incident.lean`, on every input on which the margin encoder returns.
    `Interface/Incident.lean` joins the tests the Rust makes one after the other under one error
    into Booleans: `fresh` (the market `Active` with no incident stamp, `OperationSequenceMismatch`)
    and `eligible` (the closeout capacity certificate present and the ten tests of
    liquidation.rs:189-201, `ProtectiveSettlementNotEligible`); its `checked_add(1) != Some(...)`
    is read as `source + 1 = revision` on integers, as in item 30. A margin is read through its
    lifecycle (`Lifecycle`, variant by variant), revision, incident flag and two stamps, and through
    the rest of its fields (`keepI`). With an incident already active, the call returns the margin
    as it is (a clone); otherwise `incident`.
35. **Solvency checks of a full close at d8a4d29f.** `observation_is_identity_shape`,
    `validate_live_liability_candidate`, `u192_lt`, `validate_aggregate_shape`,
    `validate_close_full_solvency_plan_at`, `validate_live_close_full_solvency_plan` and
    `validate_degraded_close_full_solvency_plan` (`accounting::solvency`) are proven on the
    extraction in the private overlay, taken with `--start-from` on
    `validate_live_close_full_solvency_plan` and `validate_degraded_close_full_solvency_plan` and
    with `-sequential`, against `Spec/SolvencyCheck.lean`, on every input; no refused body, no
    opaque function reached, no `FnOnce` rename. `Interface/SolvencyCheck.lean` reads a joint
    observation through the twelve fields the identity test reads (`Obs`; the ordered input hash as
    the test that it is 32 zero bytes) and a `U192VNext` through `value`, the number its three limbs
    make, least significant first. The specification reads the funding limit `[0, e << 63, e >> 1]`
    of `validate_aggregate_shape` as `e · 2^127`; the proof checks it for every `u64` `e` (the bit
    that `e << 63` shifts out is the bit that `e >> 1` drops). `u192_lt` is proven through its loop
    over the reverse range `0..3`, as the `compare` of `num::u256`.
    `validate_close_full_solvency_plan_at` is proven against `closeAt`, which takes the answer of
    `validate_live_liability_candidate` on the plan's live liability as an argument and lists the
    tests of the Rust in their order, one test per `if` (the Rust joins the funding tests with `||`,
    and the extraction repeats the code that follows each of them). The interface reads the solvency
    account through `Solv` (status, terminal phase, freeze slot, its four keys as one test, its
    funding fields and its solvency revision) and a funding candidate through `Fund`. The degraded
    check is proven with the derived `Clone` and `PartialEq` of `JointObservationVNext` (the
    `PartialEq` is equality, field by field); the interface reads its test through `agrees`, which
    the instance defines as the equality of the 20 other fields.
36. **Terminal finalize of a position at d8a4d29f.** `terminal_finalize_economic_position`
    (`accounting::terminal`) is proven on the extraction in the private overlay, taken with
    `--start-from` on it, with `-sequential` and the opaque list of item 33 (the position encoder is
    the one reached), against `Spec/TerminalFinalize.lean`, on every position whose encoding
    returns; no refused body, no `FnOnce` rename. In the Earlier census (65ad1449, default schedule,
    no opaque name) it was one of 12 functions for which Aeneas passed the 2.5 GB cap; with
    `-sequential` and the opaque list, Aeneas translates it at 62 MB and the 11 others at most 696
    MB. `Interface/TerminalFinalize.lean` reads a position through the eleven fields the function
    reads (`Pos`: the pending flag as its `u8` value, the status variant by variant) and names
    `clearNotional` the position with its entry notional set to 0, which the instance defines as the
    extracted record update of the Rust write `position.entry_notional_quote_e6 = 0`.
37. **Position shape, the 192-bit product, sum and difference, and the contribution of a position at
    d8a4d29f.** `validate_position_shape`, `u192_mul_u64_u128`, `u192_checked_add`,
    `u192_checked_sub` and `position_contribution` (`accounting::solvency`) are proven on the
    extraction in the private overlay, taken with `--start-from` on these five, with `-sequential`
    and
    the opaque list of item 33 (no opaque name reached); no refused body, no `FnOnce` rename. The
    check is proven against `Spec/PositionShape.lean`, which lists the ten tests of the Rust's `||`
    chain in their order, one per `if`; the funding remainder test, `u64::try_from` of the remainder
    matching `Ok(r)` with `r` below the absolute value of the size, is read as `remainderFits`: the
    remainder is from 0 to `u64::MAX` and below the absolute value of the size.
    `Interface/PositionShape.lean` reads a position through the nine fields the check reads (`Pos`;
    the status as the test that it is `Open`) and states that the size it reads is that of an `i64`
    (`size_bound`, proven from the type), which the converse of the headline `shape_iff` uses. The
    product is stated on `value`, the number the three limbs of the result make, least significant
    first; the proof shows that neither the low product, the high product nor their sum overflows
    `u128`. The sum is stated on `value` as `add192`: the sum when it is below `2^192`, `Overflow`
    otherwise; the proof follows the three passes of the loop, the carry staying at most 1. The
    difference is stated as `sub192`: the difference when the first number is at least the second,
    `Underflow` otherwise; each pass of the loop is shown to keep the new limb, plus the limb taken
    and the borrow, equal to the limb of the first number plus the new borrow times `2^64`.
    `position_contribution` is stated as `contribution`: the refusal of the check, or the three
    amounts, the funding remainder read as `toNat` (the Rust `as u64`, exact once the check holds:
    the remainder is from 0 to below the absolute value of the size). The interface also states that
    the funding checkpoint it reads is that of an `i128` (`checkpoint_bound`, proven from the type),
    which `contribution_values` uses to show that the 192-bit sum never overflows (`|size| ·
    |checkpoint| ≤ 2^190`).
38. **`U256` operations and `q64` products at d8a4d29f.** `checked_add`, `checked_sub`,
    `checked_mul_u64`, `checked_mul_u128`, `div_rem_bounded` and `div_ceil_bounded` (`num::u256`),
    and `mul_q64_floor` and `mul_q64_ceil` (`num::q64`), are proven on the extraction in the private
    overlay (section 4, item 6), taken with `--start-from` on the two modules and `-sequential`; no
    refused body, no opaque name. `Interface/U256Ops.lean` reads a `U256` as its value
    (`Interface.U256.value`) and a `MathError` as `MathErr`, and states each function on every
    input: the exact result when it is in range, the named error otherwise. The proofs of the three
    loops follow them limb by limb with the carry or borrow at most 1. The division is proven as the
    Rust computes it: when the high limbs of both numbers are zero, with the `u128` division;
    otherwise, from the index of the top nonzero limb (`rposition`, through its model), bit by bit
    from the top significant bit down to bit 0, by induction: after the bits above `k`, the quotient
    and the remainder are those of the value shifted right by `k`, and the remainder stays below the
    denominator and below `2^255`, so the doubling of the remainder never overflows. The proofs copy
    the `U256` lemmas of the private overlay for this extraction's `U256`: the two extractions
    declare an instance of the same name at the root and cannot be imported together.
39. **Live liability at d8a4d29f.** `aggregate_from_solvency`, `live_upper`, `compute_live_upper`,
    `select_live_upper` and the candidates `candidate_observe_live_liability`,
    `candidate_open_live_liability`, `candidate_remove_live_liability` and
    `candidate_resize_live_liability` (`accounting::solvency`) are proven on the extraction in the
    private overlay, taken with `--start-from` on these functions and `candidate_open_allocation`,
    `-sequential` and the opaque names of the private overlay; no refused body, and no opaque name
    reached. The `U256` arithmetic of `live_upper` runs on the hand model of the limb loops (section
    4, item 6). `Interface/LiveLiability.lean` reads an account through the fields the candidates
    read (`Solv`: the aggregates, the side aggregates, the remaining quote of the funded loss
    allowance and whether the runtime status is live), a position as `Pos`, as
    `Interface/PositionShape.lean` does, and a candidate as `Cand` (the aggregates, the upper bound
    and the side aggregates). The binding check of a position to the account (the same market,
    incarnation, collateral descriptor and descriptor hash) is a field of the model (`same`,
    `sameQ`), whose instance is the test the Rust makes, field by field. `compute_live_upper` and
    `select_live_upper` are stated as changing only the upper bound of the candidate they take
    (`Sets`). The resizing replaces the funding product of the open position by that of the resized
    one with a 192-bit difference then a 192-bit sum, read as `swap192`. The proof of `live_upper`
    shows that the numerator never overflows `U256`: it stays below `2^194`. The proofs copy those
    of `Exit5S`, `Exit6`, `SolvStep` and `U256H` for this extraction.
40. **Open allocation at d8a4d29f.** `candidate_open_allocation` (`accounting::position`) and the
    vault ledger check it makes, `validate_vault_ledger`, are proven on the extraction in the
    private
    overlay (item 39). `Interface/OpenAllocation.lean` reads a margin through the eight fields the
    allocation reads or writes (`Margin`: whether its lifecycle is `Active`, its bad debt, its
    recognized raw atoms, its seed, allocated user, backing and payable claim atoms, and its
    revision) and a trader bucket through four (`Bucket`: its free atoms, its allocated atoms, its
    count of open unsettled positions and its revision); `idG` and `idT` read the other fields, and
    the statement `keeps` says that a candidate's margin and bucket keep them. The binding check is
    a field of the model (`same`), whose instance is the test the Rust makes. The subtraction of the
    allocation from the bucket's free atoms, which the Rust makes with `checked_sub`, is not in the
    specification: the proof shows that it never fails once the allocation is at most the free
    atoms.
41. **Settler reward expiry at d8a4d29f.** `candidate_expire_settler_rewards`
    (`accounting::liquidation`) and `MarketMarginVNext::free_user_atoms_total` are proven on the
    extraction in the private overlay (opaque margin encoder and wide conversions), by the private
    overlay. `Interface/ExpireRewards.lean` reads a margin through the eight fields the expiry reads
    or writes (`Margin`: its pending settler reward atoms, its settlement reward epoch, its
    revision, its payable claim, backing, seed and allocated user atoms, and its recognized raw
    atoms); `idG` reads the other fields, and the statement `keeps` says that a candidate's margin
    keeps them. The binding check and the readiness test (market settled, solvency account terminal,
    collecting, funding not frozen) are fields of the model (`same`, `ready`), whose instances are
    the tests the Rust makes. The statements assume that the margin encoder returns on every margin
    and that `atoms_debit_ceil_wide` returns on the terminal positive quote, and read their answers:
    the encoder's answers on the margin and on the margin after (`next`), and the conversion's value
    or error code. The subtraction of the backing delta from the pending rewards, which the Rust
    makes with `checked_sub`, is not in the specification: the proof shows that it never fails, the
    backing delta being at most the pending rewards.
42. **Solvency encoding check at d8a4d29f.** `solvency_encodes_to` (`accounting::solvency`) is
    proven on its own extraction, one of the 12 of the census translated one at a time with
    `-sequential` and the opaque list of item 33 (item 36), against `Spec/SolvencyEncodes.lean`.
    The solvency encoder `MarketSolvencyVNext::encode` is reached and kept opaque; the external
    functions of the extraction are `opaque` constants. `Interface/SolvencyEncodes.lean` keeps the
    account and the bytes abstract (`B`, with its equality) and states the answer as
    `encodesTo` of the encoder's answer; the byte comparison `[u8; 768] == [u8; 768]` is proven to
    be equality of the two arrays.
43. **Live solvency check at d8a4d29f.** `validate_live_inactive_unlatched_solvency` and
    `observation_is_identity_shape` (`accounting::solvency`) are proven on the extraction of the
    first, one of the 12 of item 36, against `Spec/ValidateLive.lean` and `identityShape` of
    `Spec/SolvencyCheck.lean`; the solvency encoder is reached and kept opaque. The proof of
    `observation_is_identity_shape` repeats that of item 35 on the types of this extraction.
    `Interface/ValidateLive.lean` reads an account through `Live` (whether its status is `Live`,
    whether its terminal phase is `Inactive`, its funding freeze slot, and whether each of its four
    keys is 32 zero bytes) and its last joint observation through `Obs`. The seven tests the Rust
    makes with `||` all return `InvalidAccountData`, so the specification tests them as one
    condition (`Live.ready`).
44. **State byte helpers at 8f7606dd.** The writers `put32` and `put64` (`state::orders`),
    `write_array32` and `write_u64` (`state::cross`), the readers `get32`, `get64`,
    `read_array32` and `read_u64`, the account checks `header` and `zero` (`state::orders`) and
    `CrossAllocationStatusVNext::decode` were proven outside this repository with no `Interface/`
    statement. `Interface/StateBytes.lean` states them as the overlay's theorems give them: a
    writer with its bytes inside the output, as the output with the value at the offset and every
    other byte unchanged (`WritesAt`, `WritesNum`); `get32` and `get64` with their bytes inside
    the input; `read_array32` and `read_u64` with the end of their bytes inside a `usize`;
    `header` and `zero` on inputs they accept, with nothing on the inputs they refuse; `decode`
    on every byte, the status read through its `repr(u8)` value.
45. **Matcher byte helpers at 8f7606dd.** `custom`, `array::<N>`, `zeros`, `header` and `put`
    (`state::matcher`) were proven outside this repository with no `Interface/` statement.
    `Interface/MatcherBytes.lean` reads `MatcherError` through the number of each variant, as
    `Interface/Error.lean` does, and names the four variants that `header` and `array` return.
    `array` and `zeros` are stated with the end of their bytes inside a `usize`, `header` for a
    length of at least 9, and `put` with the value inside the output, as the overlay's theorems
    are.
46. **Account byte helpers at 8f7606dd.** `validate_locked_fee_bps`, `decode_bool`, the four enum
    decoders, `U192VNext::from_le_limbs` and `to_le_limbs`, `read_u8` and `is_zero32`
    (`state::accounts`) were proven outside this repository in a plain Lean file (item 8). The
    overlay repeats those proofs in a `module` file, which its Instance imports.
    `Interface/AccountsBytes.lean` leaves the enum and `U192VNext` types abstract: an enum decoder
    is stated by the bytes it accepts, with nothing on the value it returns, and the two limb
    functions by their round trip, as the overlay's theorems give them.
47. **Route functions at 8f7606dd.** `normalize_price`, `cap_from_floor`,
    `requested_collateral_scalar`, `observation_span_within_limit`, `route_cap_clamp`,
    `cap_v2_robust_notional`, `pow10_u128`, `normalize_mimir_price_x64`,
    `normalize_mimir_price_x64_ceil`, `invalid`, `typed_observation`,
    `OrdinaryLegObservation::has_temporal_floor`, `leg_support`, `finish_route_collateral`,
    `sampled_floor_usdc`, `finish_sampled_collateral`, `sampled_shared_cap` and
    `clamp_sampled_via` (`oracle::route`), with `live_point_cap` and `sampled_caps`
    (`oracle::caps`) and `OracleSample::has_temporal_floor` (`state::matcher`), were proven outside
    this repository in plain Lean files (item 8). The
    overlay repeats those proofs in `module` files, against `Spec/RouteM.lean`,
    `Spec/RouteCapM.lean`, `Spec/RouteMimirM.lean` and `Spec/RouteRestM.lean`, `module` copies of
    `Spec/Route.lean`, `Spec/RouteCap.lean`, `Spec/RouteMimir.lean` and `Spec/RouteRest.lean` (the
    same declarations word for word, in the namespaces `RealSpec.RouteM`, `RealSpec.RouteCapM`,
    `RealSpec.RouteMimirM` and `RealSpec.RouteRestM`). The four extractions that hold these
    functions cannot be imported together (each defines an instance of the same name), so
    `cap_v2_robust_notional`, the three Mimir functions and the twelve functions of the last
    extraction have their own `Interface/RouteCap.lean`, `Interface/RouteMimir.lean` and
    `Interface/RouteRest.lean`. In that extraction `caps::overlap` and `caps::sampled_floor_usdc`
    are opaque: the model of `Interface/RouteRest.lean` carries them as functions (the instance
    gives their hand models), and the statements take their answers as hypotheses.

48. **Conversions, secure fills and four callers at d8a4d29f.** The nine `convert` functions that go
    through `U256` (`compose_confidence_bps`, `quote_e6_floor_wide`, `atom_ratio_wide`,
    `atoms_debit_ceil_wide`, `atoms_payout_floor_wide`, `credited_quote_e6_wide`, `cap_quote_wide`,
    `open_pre_haircut_requirement`, `final_debit_partition`) and `secure::secure_fill` and
    `secure::checked_secure_fill` are proven on one extraction, taken with `--start-from` on these
    eleven and on `degraded_close_price`, `liquidation_reward_cap_atoms`,
    `closeout_capacity_sufficient_vnext` and `candidate_open_pool_fee`, with `-sequential` and
    `--opaque` on the account encoders, `apply_trader_ring_plan` and `checked_bucket_claim_total`,
    from the copy of section 4, item 6 (Charon 298 MB, Aeneas 355 MB, no refused body), against
    `Spec/ConvertWideM.lean` and `Spec/SecureFillM.lean`. Its `U256` declarations are the text of
    those of `U256H`, whose proofs are reused under a renamed namespace. In this extraction the four
    callers call the conversions and the fill; their bodies are those of their earlier extractions,
    whose proofs are reused. `Interface/ConvertCallers.lean` states them with models that hold no
    conversion and no fill: the statements of `Interface/CloseExit.lean`,
    `Interface/CloseoutCap.lean` and `Interface/PoolFee.lean` that took their answers as hypotheses
    are restated without them. A `U256` is read through the value of its four limbs, a `MathError`
    through `ColadaEngineM.MathError`.
49. **The nine accounting functions at d8a4d29f.** `candidate_decrease_position`,
    `apply_live_decrease_position_plan` (with `decrease_remaining_allocated_atoms`, which it calls),
    `candidate_increase_position`, `candidate_funding_accrual_vnext`,
    `candidate_enter_terminal_observation_only_vnext`, `candidate_refresh_closeout_capacity_vnext`
    and `candidate_freeze_terminal_coverage_core_vnext` are proven each on its extraction of the 12
    of item 36 (one at a time, `-sequential`, the opaque list of item 33), against
    `Spec/DecreaseM.lean`, `Spec/DecreasePlanM.lean`, `Spec/IncreaseM.lean`,
    `Spec/FundingAccrualM.lean`, `Spec/TerminalEntryM.lean`, `Spec/CloseoutRefreshM.lean` and
    `Spec/FreezeCoreM.lean`. The extraction of `candidate_freeze_terminal_coverage_vnext` is that of
    the freeze core plus three types (`OwnerBucketTraderVNext`, `PositionStatusVNext`,
    `PositionVNext`), the derived `PartialEq` of `PositionStatusVNext` and the wrapper; the
    extraction of `candidate_accept_joint_observation_secure_vnext` is that of the funding accrual
    (the same text for its 12 types, 7 functions and 3 external functions) plus 3 types, 23
    functions and the `Clone` model of `Option`. In both cases the declarations that the larger
    extraction adds are copied into the namespace of the proven one, after a check that every shared
    declaration is the same text, so the wrapper calls the proven core and the acceptance the proven
    checks; they are proven against `Spec/FreezeM.lean` and `Spec/AcceptM.lean`. The acceptance
    repeats the proofs of the private overlay (item 35) on its types: the identity shape, the
    192-bit order, the aggregate check and the live liability check. Opaque in these extractions:
    `PositionVNext::encode` in the decrease, the plan and the increase (the statements hold whatever
    it returns); `MarketSolvencyVNext::encode` in the others (the statements of the accrual and of
    the terminal entry assume that it returns on the account, those of the acceptance that it
    returns on the account and on the candidate, and those of the refresh and the freezes hold
    whatever it returns); `quote_e6_floor_wide` in the refresh and the freezes (the statements hold
    for each of its answers, read through `quoteR`); and `checked_mul_u64`, `div_rem_bounded` and
    `div_ceil_bounded` in the increase, whose statements assume `U256Exact`, word for word the
    answers that `Interface/U256Ops.lean` proves of them. Each interface reads the accounts through
    the fields the function reads, states the fields it writes, and states that the other fields are
    those of the account.

50. **Closeout refresh and terminal freezes with their conversion.**
    `candidate_refresh_closeout_capacity_vnext`, `candidate_freeze_terminal_coverage_core_vnext` and
    `candidate_freeze_terminal_coverage_vnext` were extracted again at d8a4d29f with
    `quote_e6_floor_wide` not opaque (the encoders opaque as in item 49), from the source copy with
    the limb loops over `0..4` (section 4, item 6). The declarations this extraction adds to that of
    the conversions of item 48 are copied word for word into its namespace, after a check that each
    shared declaration is the same text (41 shared, 3 differ: the opaque conversion pieces of item
    49's extractions) and that the extraction is the union of the two, block for block (109
    declarations). The proofs of item 49 for the three functions are copied by namespace onto the
    private overlay and build unchanged. `Interface/QuoteCallers.lean` extends the three models of
    item 49 with the backing atoms and the lower price the conversion reads, and its `Refines` adds
    the statement that the conversion returns, on every input, the answer `quoteAnswer` that item 48
    proves (`quote_e6_floor_wide` returns `⌊atoms · price · 10^6 / (scale · 2^64)⌋`, code 72 for
    decimals outside 6..9, code 29 for a zero price). The statements of item 49 on these three
    functions no longer hold "for each answer" of the conversion: `Headline/QuoteCallers.lean`
    states the certificate and the terminal asset with the conversion's value.

51. **The increase with its `U256` operations.** `candidate_increase_position` was extracted again
    at d8a4d29f with `checked_mul_u64`, `div_rem_bounded` and `div_ceil_bounded` not opaque (the
    position encoder, the ring plan writer and the claim total opaque), from the same source copy,
    and copied into the namespace of the conversions (3 differ, the three operations that item 49's
    extraction kept opaque, 81 declarations the same text as the extraction). The proofs of item 49
    are copied by namespace onto it and build unchanged. `Interface/IncreaseExact.lean`'s `Refines`
    is that of item 49 together with `U256Exact`, and the overlay proves `U256Exact` on this
    extraction from the proofs of item 38 (on the hand model of the limb loops): the theorems of
    `Headline/IncreaseExact.lean` take no hypothesis on the three operations.

52. **`accounting::ring` at d8a4d29f.** `checked_bucket_claim_total`, `apply_trader_ring_plan`,
    `candidate_trader_claim_payout`, `plan_trader_ring` and `advance_trader_ring` were extracted at
    d8a4d29f with the functions of `accounting/mod.rs` (`require_same_binding`,
    `validate_vault_ledger`, `validate_maintenance_liquidation_vnext`, the margin store and the
    eight error helpers), from the source copy of section 4, item 7, the state encoders opaque, with
    `-sequential`; the post-processing renames the `FnOnce` instances of the error helpers passed to
    `ok_or_else` (7 definitions, section 2). The declarations are copied into the namespace of the
    conversions: 69 shared declarations the same text, 4 differ (section 3), 64 added; 130
    declarations the same text as the extraction. The proofs of item 13 are copied by namespace onto
    it and build with the `FnOnce` instance name as the only change: `plan_trader_ring` and
    `advance_trader_ring` are proven at d8a4d29f. `Interface/RingClaim.lean` reads a ring through
    its 50 cells (`cell`), a plan through its seven fields (`Plan`), a margin through the eight
    fields of `Spec/OpenAllocation.lean` (`Margin`), a bucket through its two sides (item 13's
    `owner` and `fee`), its two paid nonces and its revision (`Bucket`), and a candidate through its
    margin, bucket, payout and vault after the payout (`Claim`); `idG` reads the other fields of the
    margin (all but the payable claim atoms, the recognized raw atoms and the revision), and `idT k`
    the fields of the bucket a claim of kind `k` does not write (all but the four fields of the
    side, its paid nonce and the revision). The statements: the claim total returns on every bucket
    the answer `claimTotal`; the plan writer returns, on a disabled plan or one whose issue index is
    below 50, the side `applyPlan` gives (its cells are `Headline.Ring.after`), and fails (the Rust
    panics: the issue index is outside the ring) on an enabled plan whose issue index is 50 or more;
    the claim returns on every input the answer `claim`, which reads `require_same_binding` as the
    model's test `same` (its instance is the test the Rust makes), `validate_vault_ledger` as
    `marketFree` of `Spec/OpenAllocation.lean` (item 40) and `advance_trader_ring` as item 13 does;
    a candidate keeps the fields `idG` and `idT` read. On an `Err` of `advance_trader_ring`, the
    claim returns that error and no candidate, and the statements say nothing of the bucket
    `advance_trader_ring` returned. The codes used: 4 (`NoFeesToClaim`), 12 (`Overflow`), 42
    (`NoPnlToClaim`), 73 (`CollateralProfileMismatch`), 74 (`CollateralLedgerMismatch`), 75
    (`OperationSequenceMismatch`), 77 (`CollateralConservationViolation`), `2^32 + 2`
    (`InvalidAccountData`).

53. **The settler reward expiry with its conversion and the margin encoder.**
    `candidate_expire_settler_rewards` was extracted again at d8a4d29f, with the four other
    functions of item 29, with no account encoder opaque: `atoms_debit_ceil_wide` and
    `MarketMarginVNext::encode` (with `validate_intrinsic`, `free_user_atoms_total`,
    `encode_header`, `encode_prefix` and the byte writers) are translated, from the source copy of
    section 4, item 6; the post-processing renames the `FnOnce` instance of the error helpers (7
    definitions, section 2). The declarations are copied into the namespace of the conversions: 93
    shared declarations the same text, 7 differ (section 3), 39 added; 130 declarations the same
    text as the extraction. The two call sites of `Option::ok_or` and `Try::branch` on a mutable
    reference in the byte writers are modelled as in the earlier extractions (section 3). The proofs
    of item 41 build unchanged on it, copied by namespace. The proof that the margin encoder returns
    on every margin (its specification `Spec/MarginCodecM.lean` and its overlay proofs of
    `validate_intrinsic` and of the encoder) is copied by namespace, after a check that the
    encoder's declarations are the same text in the extraction and in this one (24 the same; 4
    differ only by where a block ends, or are not called by the encoder).
    `Interface/ExpireExact.lean`'s `Refines` is item 41's with the debit's answer on every `u64`
    quote, price and decimals (`debitAnswer`: `⌈quote · scale · 2^64 / (price · 10^6)⌉`, 72 for
    decimals outside 6..9, 29 for a zero price) and the encoder returning on every margin, both
    proven on this extraction: `Headline/ExpireExact.lean` states the expiry with no hypothesis.

54. **The reclassification and the non-oracle incident with the margin encoder.** On the
    extraction of item 53, the proofs of items 29 and 34 build unchanged, copied by namespace.
    `Interface/MarginEncoder.lean` states `SettlerRefines` and `IncidentRefines`: the statements of
    `Interface/SettlerExpiry.lean` and of `Interface/Incident.lean`, and the margin encoder
    returning on every margin, proven on this extraction as in item 53.
    `Headline/MarginEncoder.lean`
    restates the headline theorems of items 29 and 34 with no hypothesis on the encoder.

55. **The bucket appliers and the terminal entry with the ring applier and the margin encoder.** The
    four functions of item 33 were extracted again at d8a4d29f with no account encoder opaque and
    the ring applier translated, from the source copy of section 4, item 7, with `-sequential`; the
    post-processing renames the `FnOnce` instance of the error helpers (4 definitions, section 2).
    The declarations are copied into the namespaces of the conversions and of the ring (so that the
    ring applier is item 52's). The proofs of item 33 and the encoder proofs of item 53 build
    unchanged on it, copied by namespace. `Interface/BucketRing.lean` reads a ring of a bucket as a
    side (`side`: its 50 cells, mature amount, cursor and maturity slot) and a ring plan through its
    seven fields (`rdP`, as in item 52); a plan fits when it is disabled or its issue index is below
    50 (`Fits`). Its `Refines` is item 33's with: the ring applier returns, on a plan that fits, the
    side `Interface.RingClaim.applyPlan` gives, and fails (the Rust panics) on the others (item 52);
    each applier fails with the error of the first ring call that fails (the owner ring, then the
    fee ring); a decrease that `RealSpec.CloseExit.remaining` refuses is refused with
    `InvalidArgument` before any ring call; the margin encoder returns on every margin. The last
    three are proven on the extraction by unfolding the appliers. `Headline/BucketRing.lean` states
    the three appliers on plans that fit, with the two rings they write equal to `applyPlan` of the
    bucket's rings and the plans, the panics on a plan that does not fit, and the terminal entry,
    with no hypothesis on the ring applier or the encoder. The ring plans come from the five
    planners that Aeneas refuses: the statements take them as given.

56. **The terminal finalize of a position with the position encoder.**
    `terminal_finalize_economic_position` was extracted again at d8a4d29f with `--start-from` on it,
    `-sequential`, and `validate_intrinsic` the only opaque name (section 4, item 8), so that
    `PositionVNext::encode`, `validate_locked_fee_bps`, `encode_header`, `encode_prefix` and the
    byte writers are translated. The extraction of the position encoder is copied into the overlay,
    and this extraction is copied into its namespace: 13 shared declarations the same text, 4 differ
    (`RangeInclusive::contains` and `validate_intrinsic`, and `encode_header` and `POSITION_MAGIC`,
    the same text once the block boundaries are normalized), 4 added (the function, `ColadaError`
    and the `From<ColadaError>` conversion). The proofs of item 36 build unchanged on it, copied by
    namespace, and so do the proofs of the encoder (`pos_encode_ok`, `pos_encode_err_fee`,
    `pos_encode_err_intrinsic`). `Interface/TerminalFinalizeEnc.lean` extends the model of item 36
    with the position's locked fee (`fee`) and the answer of `validate_intrinsic` (`intrinsic`); a
    position is `valid` when its fee is 0 or between 100 and 5,000 bps (`feeOk`, the test of
    `validate_locked_fee_bps`) and `intrinsic` accepts it. Its `Refines` is item 36's with: the
    encoder returns bytes on a valid position and `InvalidAccountData` on the others.
    `Headline/TerminalFinalizeEnc.lean` states the function on every position (it returns, and
    answers `Model.answer`: item 36's specification on a valid position, `InvalidAccountData` on the
    others), and restates the headline theorems of item 36 with no hypothesis on the encoder's
    answer. The instance reads `intrinsic` as the model of item 8.

57. **The funding accrual with the solvency encoder.** `candidate_funding_accrual_vnext` was
    extracted again at d8a4d29f with `--start-from` on it, `-sequential`, and `validate_intrinsic`
    the only opaque name (section 4, item 8), so that `MarketSolvencyVNext::encode`,
    `JointObservationVNext::validate_common`, `encode_header` and the byte writers are translated;
    its library functions are modelled word for word as in item 49's extraction of the accrual
    (section 3). The extraction of the solvency encoder is copied into the overlay, and this
    extraction is copied into its namespace: 43 shared declarations the same text, the encoder among
    them, 4 differ (`slice::Iter::all` and `validate_intrinsic`, and `encode_header` and
    `MARKET_SOLVENCY_MAGIC`, the same text once the block boundaries are normalized), 37 added. Of
    the 48 declarations of item 49's extraction of the accrual, 47 are the same text in the private
    overlay; the last is the encoder, opaque there and translated here. The proofs of item 49 for
    the accrual build unchanged on it, copied by namespace, and so do the proofs of the encoder
    (`solv_encode_ok`, `solv_encode_err_intrinsic`, `solv_encode_err_jo`).
    `Interface/FundingAccrualEnc.lean` extends the model of `Interface/FundingAccrual.lean` with the
    answer of `validate_intrinsic` on the account (`intrinsic`) and that of `validate_common` on its
    last joint observation (`observation`); an account is `valid` when both accept it. Its `Refines`
    is that of `Interface/FundingAccrual.lean` with: the encoder returns bytes on a valid account
    and `InvalidAccountData` on the others. `Headline/FundingAccrualEnc.lean` states the accrual on
    every account, premium and target slot (it returns, and answers `Model.answer`: `accrual` of
    `Spec/FundingAccrualM.lean` with an encoder that returns, on a valid account;
    `InvalidAccountData` on the others), and restates `refuses_live` and `refuses_state` of
    `Headline/FundingAccrual.lean` with no hypothesis on the encoder's answer. The instance reads
    `intrinsic` as the model of item 8, and `observation` as the statement of what the extracted
    `validate_common` accepts (`joValid`, proven of it).

58. **The observation-only terminal entry with the solvency encoder.**
    `candidate_enter_terminal_observation_only_vnext` was extracted again at d8a4d29f as in item 57
    (`--start-from` on it, `-sequential`, `validate_intrinsic` the only opaque name), with its
    library functions modelled word for word as in item 49's extraction of the entry (section 3),
    and copied into the namespace of the extraction of the encoder: 43 shared declarations the same
    text, the encoder among them, the same 4 differences as in item 57, 28 added. Of the 39
    declarations of item 49's extraction of the entry, 38 are the same text in the private overlay;
    the last is the encoder, opaque there and translated here. The proofs of item 49 for the entry
    build unchanged on it, copied by namespace, and so do the proofs of the encoder.
    `Interface/TerminalEntryEnc.lean` extends the model of `Interface/TerminalEntry.lean` as item 57
    extends that of the accrual (`intrinsic`, `observation`, `valid`), with `Model.spec` (`enter` of
    `Spec/TerminalEntryM.lean` with an encoder that returns, on a valid account;
    `InvalidAccountData` on the others) and `Model.Final` (the function's result for an answer of
    the specification, the candidate's encoding resolved: the candidate when it is valid,
    `InvalidAccountData` otherwise). Its `Refines` is that of `Interface/TerminalEntry.lean` with
    the encoder's answer of item 57. `Headline/TerminalEntryEnc.lean` states the entry on every
    account and observation (it returns, and answers `Model.spec` as `Model.Final` says), states
    that a returned candidate comes from a valid account and is valid, and restates `refuses_live`
    and `refuses_state` of `Headline/TerminalEntry.lean` with no hypothesis on the encoder's answer.
    The instance reads `intrinsic` and `observation` as item 57 does.

59. **The joint-observation acceptance with the solvency encoder.**
    `candidate_accept_joint_observation_secure_vnext` was extracted again at d8a4d29f as in item 57
    (`--start-from` on it, `-sequential`, `validate_intrinsic` the only opaque name), with its
    library functions modelled word for word as in item 49's extractions (section 3), and copied
    into the namespaces of the extraction of the encoder and of item 57's extraction: 44 shared
    declarations the same text as in the private overlay, the encoder among them, 15 as in the
    private overlay, the same 4 differences as in item 57, 30 added. Of the 32 declarations of item
    49's extraction of the acceptance (over that of the accrual), 31 are the same text in the new
    extraction, and the last, the acceptance itself, differs only in its line layout (the same 2,855
    tokens); the encoder, opaque in item 49's extraction of the accrual, is translated here. The
    proofs of item 49 for the acceptance build unchanged on it, copied by namespace, and so do the
    proofs of the encoder. `Interface/AcceptEnc.lean` extends the model of `Interface/Accept.lean`
    as item 57 extends that of the accrual (`intrinsic`, `observation`, `valid`), with the bytes the
    encoder writes for a valid account (`img`), the encoder's answer as the specification reads it
    (`encA`: `img` on a valid account, `InvalidAccountData` otherwise), `Model.spec` (`accept` of
    `Spec/AcceptM.lean` on the `encA` of the account and of the candidate) and `Model.Final` (the
    function's result for an answer of the specification, the commit's encoding resolved: the commit
    when the account committed is valid, `InvalidAccountData` otherwise). Its `Refines` is that of
    `Interface/Accept.lean` with: the encoder writes `img` on a valid account and refuses the others
    with `InvalidAccountData`. `Headline/AcceptEnc.lean` states the acceptance on every input (it
    returns, and answers `Model.spec` as `Model.Final` says); an answer that is not a refusal comes
    from a valid account and a valid candidate, is no write exactly when the commit kind is
    `Observe` and the candidate's bytes are the account's, and is otherwise the commit of a valid
    account with the solvency revision plus one, below `2^64`; and it restates `requires` and
    `refuses_secure` of `Headline/Accept.lean` with no hypothesis on the encoder's answer. The
    instance reads `intrinsic` and `observation` as item 57 does, and `img` as the bytes the
    extracted encoder returns, which on a valid account are the image of the layout (`solvImg`, by
    `solv_encode_ok`): on the extraction, no write exactly when the commit kind is `Observe` and the
    candidate's image is the account's.

60. **Solvency account and joint observation codecs at d8a4d29f.** `MarketSolvencyVNext::encode`
   (`state/accounts.rs:541`), and `JointObservationVNext::encode` (`:437`), `decode` (`:467`),
   `is_zero` (`:502`) and `validate_common` (`:507`), are translated from one extraction at edba36ea
   (the engine tree of d8a4d29f, unmodified; `--start-from` on the solvency encoder, the joint
   observation codec and the readers and checks the solvency decoder calls, `-sequential`, the two
   `validate_intrinsic` opaque; no refused body; Charon 306 MB, Aeneas 2,218 MB). After Aeneas, the
   call sites of `Option::ok_or` and `Try::branch` on a mutable borrow are renamed to the two models
   of section 3 that carry a backward function, and two scripts of the overlay change the layout of
   the text only, tokens unchanged: the private overlay joins the match alternatives that the Aeneas
   printer splits over lines, and the private overlay re-indents the lines that the printer puts at
   its floor column past a nesting depth of about 34. `MarketSolvencyVNext::decode` and the two
   `validate_intrinsic` are taken from the copy of section 4, item 9. `Interface/SolvencyCodec.lean`
   keeps both account types abstract and reads them through all their fields (`Fields`, `JoFields`:
   each field with its Rust type, the status and the phase as their `repr(u8)` values, each optional
   part as an `Option` of its fields, the kind of secure reference as `lifted`), the bytes as their
   values and an error as its code (`InvalidAccountData` `2^32 + 2`). `Layout` and `JoLayout` state
   an encoding field by field: a number as its Rust `to_le_bytes` at its offset, a key as its 32
   bytes, the joint observation's 256 bytes at 248 of the account, each optional part behind its
   8-byte marker (the side aggregates when present, with `long_entry_max` at 752, otherwise the
   funded loss), every other byte zero. The encoders are stated on every value (`EncodeRefines`);
   `is_zero` and `validate_common` on every observation, by `JoZero` and `JoFail`, the 18 refusals
   of the Rust in its order (`JoChecksRefines`); the joint observation decoder on every input
   (`JoDecodeRefines`); the solvency decoder on every input, by what it returns (`decode`) and by
   its answer on the bytes of an account both validations accept (`decode_ok`) (`DecodeRefines`),
   from which `Headline/SolvencyCodec.lean` derives that it refuses exactly the other inputs. The
   statements of `MarketSolvencyVNext::encode` hold with the model of `validate_intrinsic`, and
   those of the decoder and of the validation on the extraction of the copy (section 4, item 9).
   `encode_returns` (`Headline/SolvencyCodec.lean`) says that the encoder returns on every account:
   the hypothesis made of this encoder, opaque in other extractions, by the statements of
   `candidate_funding_accrual_vnext` and `candidate_enter_terminal_observation_only_vnext` (it
   returns on the account), of `candidate_accept_joint_observation_secure_vnext` (on the account and
   on the candidate, item 49), and of `solvency_encodes_to` and
   `validate_live_inactive_unlatched_solvency` (items 42 and 43), holds for the Rust function on
   this extraction; the two extractions are not composed in Lean.

61. **Position codec at d8a4d29f.** `PositionVNext::encode` (`state/accounts.rs:849`) and `decode`
   (`:893`) are translated from their own extraction at edba36ea (`--start-from` on the two,
   `-sequential`, `validate_intrinsic` opaque and taken from the copy of section 4, item 9; no
   refused body; Charon 298 MB,
   Aeneas 654 MB), with the same renaming and the same two layout scripts as section 5, item 60.
   `Interface/PositionCodec.lean` reads a position through all its fields (`Fields`: the status as
   its `repr(u8)` value, the episode pending flag and the forced close kind as their `u8` values,
   `pnl_remainder`, which the account does not store, as its value), and states its 416 bytes field
   by field (`Layout`: byte 413 holds the two flags, bytes 414 and 415 are zero). The encoder is
   stated on every position (`EncodeRefines`, with `validate_locked_fee_bps`: accepted exactly on
   0 and 100..=5000); the decoder on every input (`DecodeRefines`), with the uniqueness of the
   position laid out as given bytes among those with the same `pnl_remainder`, which
   `validate_intrinsic` accepts only at 0. `encode_returns` (`Headline/PositionCodec.lean`) says
   that the encoder returns on every position: the statements of
   `terminal_finalize_economic_position` (item 36), made on every position whose encoding returns,
   cover every position on this extraction, and the statements of the decrease, the plan and the
   increase (item 49), which hold whatever the encoder returns, can be read with the answer that
   `encode_ok_iff` gives; the extractions are not composed in Lean.

62. **The two validations at d8a4d29f.** `Interface/AccountChecks.lean` states
   `MarketSolvencyVNext::validate_intrinsic` and `PositionVNext::validate_intrinsic` on every
   account and every position (`SolvencyChecksRefines`, `PositionChecksRefines`): `Ok` when the
   fields pass `SolvencyOk` or `PositionOk`, `InvalidAccountData` otherwise. The two tests are the
   checks of the Rust in its order over the fields of `Interface/SolvencyCodec.lean` and
   `Interface/PositionCodec.lean`: the status and the phase as their `repr(u8)` values, each `return
   Err(InvalidAccountData)` a test that fails, `u64::try_from` as its range and `unsigned_abs` as
   the absolute value, the final `match` of the solvency checks a `match` on the status, the phase
   and the latch with the arms of the Rust. `Headline/AccountChecks.lean` derives that each
   validation accepts exactly the values that pass its test, that the solvency encoder returns `Ok`
   exactly when the account passes `SolvencyOk` and its joint observation is all zero or passes
   `validate_common`, that the position encoder returns `Ok` exactly when the fee is allowed and the
   position passes `PositionOk`, and that every value a decoder returns passes its test. Proven on
   the extraction of the copy of section 4, item 9, whose functions are proven equal to the models
   of that item; each test is proven equal to the model's test on the fields of every value
   (`solv_ok_eq`, `pos_ok_eq`).

63. **The byte codecs of `state::{reward, cross, orders}` at d8a4d29f.** Each record is read
   through `view`, the values of its fields as a `Spec.<Record>Codec.Record` (a byte, a `u16`, a
   `u64` as its value; a `[u8; 32]` as its 32 byte values; an `i64` as its integer value, which
   the bytes hold as its 64 bits, `Spec.OrderIntentCodec.i64Bits`; the cross allocation status as
   its discriminant), and an `EngineError` through `code` (`Custom(c)` as `c`, the built-in
   variants as `2^32 + k`, `InvalidAccountData` as `2^32 + 2`). `Refines` says that `encode`
   returns, and never panics, the answer of `Spec.<Record>Codec.encode` on the record read, its
   bytes as byte values, and `decode` the answer of `Spec.<Record>Codec.decode` on the byte values
   of its input; that two records read the same are the same record; and that every record read
   fits the Rust types of its fields. The specifications are written from the Rust: the bytes
   `encode` writes, field by field at the offsets of the Rust, and the checks of `encode` and
   `decode` in the order of the Rust.

64. **The model of the matcher position readers.** The overlay's gives
   `Interface/MatcherPositionCodec.lean` the model of the extraction: `viewL` and `view` read the
   locator and the position through the values of their fields as the statement describes (a byte, a
   `u16` or a `u64` as its value, an array as its byte values, an `i64` or `i128` as the value of
   its two's-complement bits, the accrued flag as a Boolean), and `code` reads an `EngineError` as
   for the other codecs (`Custom(c)` as `c`). Both are injective (`viewL_inj`, `view_inj`).

65. `Interface/OracleStored.lean`. An `EngineError` is read as a code: `Custom(c)` as `c`, the five
   built-in variants as `2^32 + 0..4`; every refusal of `stored.rs` is `InvalidInstructionData`,
   `2^32 + 1`. The extraction's `FreshnessMode` is read as the specification's `Mode` through a
   reading that the interface requires to be one-to-one and onto (`mode_inj`, `mode_onto`). A
   snapshot is read as the list of its byte values; an `i64` as its 64 bits (`bv.toNat`); the answer
   of `persisted_cells` as the list of its three booleans. The constants of the file are fields of
   the model, with their values in the specification.

66. `raw_slot` calls `oracle::composite::is_csp`; its equality with the specification's `isCsp` (the
   first 8 bytes are `MIMIRCSP`) is proven inside (`is_csp_eq`), for every snapshot. `composite` is
   the: no statement about `is_csp` is added to `Interface/`.

67. `Interface/OracleComposite.lean`. An `EngineError` is read as a code (`Custom(c)` as `c`, the
   five built-in variants as `2^32 + 0..4`); every refusal of `composite.rs` is
   `InvalidAccountData`, `2^32 + 2`. A slice is read as the list of its byte values; the extracted
   `Layout` (ten `usize` fields) through `view`, the record of their values; the extracted
   `stored::FreshnessMode` through `live`, which the interface requires to be one-to-one and onto
   (`live_inj`, `live_onto`). `Layout::row` and `Layout::ring_at` are stated when the
   specification's
   offset fits a `usize`; the readers when the end offset does; `membership_len` on 16 bytes or more
   and `facts` on the bytes it reads (both index the data directly). `classify_degraded` is stated
   on every account except the accounts of at most 109 bytes that pass its header test, and its
   panic on those is stated separately (`classify_degraded_panics`).

68. The specification reads `stored::age_bound_for` and `stored::age_ok` with its own definitions
   `ageBound` and `ageOk`, proven equal to this extraction's copies of the two functions inside
   (`age_bound_for_eq`, `age_ok_eq`); no statement about them is added to `Interface/`.

69. `RefinesLayout` and `RefinesLiveDepth` of `Interface/OracleEvidence.lean`, the statements of
   `layout` and `classic_live_depth` of `oracle::evidence`, are proven, each (`refines_layout`,
   `refines_live_depth`) and together (`refines`, for the structure `Refines` of
   `Interface/OracleEvidenceLayout.lean`, whose two fields are the two statements), by the model of
   the private overlay: the extracted `layout` and `classic_live_depth` of the private overlay (its
   ten
   other functions fail; the two statements do not read them), an error read as its code (every
   refusal of the two functions is `InvalidAccountData`, `2^32 + 2`), the extracted `Geometry` read
   as the record of the values its fields hold, the depth as its value. Its readings of
   `ClassicConverter`, `ConverterLeg` and `ConverterRefusal` are those of the overlay's; the two
   statements do not use them. The domains are those of the interface: at most 10 rows in all and an
   account of at most 10 MiB for `layout`, an account of 651 bytes to 10 MiB whose bytes 649 and 650
   add up to at most 10 for `classic_live_depth`.

70. **Oracle caps, route, admission and liveness at d8a4d29f.** An `EngineError` is read as a code:
   `Custom(c)` as `c`, the five built-in variants as `2^32 + 0..4`; `MathError` as
   `Interface.Error.MathErr` (`Interface/RouteActivation.lean`). Byte data is read as the list of
   its byte values; an `i64` read from bytes as its 64 bits (`bv.toNat`) in
   `Interface/OracleCaps.lean`, and as its signed value in `Interface/OracleLiveness.lean`.
   `Interface/OracleLiveness.lean` leaves the extraction's `Rule` and `Liveness` abstract, with
   readings as the specification's types that it requires to be one to one (`rule_inj`, `live_inj`);
   `Degraded` reads its integers by their values. `carried_shape` and `validate_degraded` are
   private and called by `classify` only after `header_valid`, that is on 512 bytes: they are stated
   on every slice of at least 512 bytes (on a shorter slice they can index past its end). `classify`
   and `t2` are stated on every slice. The 16 rules of `validate_degraded` and their conditions are
   the `need` checks of `Spec.OracleLiveness.validateDegraded`, in the Rust order, so each refusal
   has its rule; the seven cold-zero ranges and the plan hash are the loop over the array of pairs,
   proven by induction on the pairs left.

71. **Margin account codec at d8a4d29f.** `MarketMarginVNext::encode` (`state/accounts.rs:328`),
   `decode` (`:359`) and `validate_intrinsic` (`:409`) are proven on the extraction `MmCodec` of
   the margin codec at edba36ea (the engine tree of d8a4d29f), copied by namespace, with the
   model of `Option::and_then` of section 3; no other text is changed. `Interface/MarginCodec.lean`
   also restates `free_user_atoms_total` (`:393`, already proven with `accounting::pool`) on this
   extraction. It reads a margin through all its fields (`Margin` of `Spec/MarginCodecM.lean`: the
   lifecycle as its discriminant, each 32-byte key as its byte values, every other field as its
   value), the bytes of `encode` and the input of `decode` as their byte values, and an error as
   its code (`InvalidAccountData` `2^32 + 2`, `ArithmeticOverflow` `2^32 + 3`). The statements
   hold on every margin and every input slice: no panic, no failed arithmetic check. `view_shaped`
   and `view_inj` say that the reading is one to one onto the values a `MarketMarginVNext` can
   hold, so that the round trips of `Headline/MarginCodec.lean` are equalities of accounts. The
   layout of the specification is `@[irreducible]`: the proofs unfold it explicitly.

72. **Owner bucket codec at d8a4d29f.** `OwnerBucketTraderVNext::encode_with_role`
   (`state/accounts.rs:1027`), `encode` (`:1017`), `encode_cross` (`:1022`), `decode_with_role`
   (`:1087`), `decode` (`:1077`), `decode_cross` (`:1082`), `write_u64_array` (`:1348`) and
   `read_u64_array` (`:1268`) are translated from their own extraction at edba36ea (from the
   bucket's encoders and decoders, `-sequential`, no engine function opaque). After Aeneas, the
   post-processing renames the four call sites of `Option::ok_or` and `Try::branch` on a mutable
   borrow in the byte writers to the two models of section 3 that carry a backward function,
   replaces the reader's loop by the hand model of section 4 (the ring reader), and joins the
   alternatives of nested match patterns and re-indents, tokens unchanged.
   `Interface/BucketCodec.lean` reads a bucket through all its 22 fields (`Bucket` of
   `Spec/BucketCodecM.lean`: each key as its byte values, each ring as its 50 values, every other
   field as its value), the role as its value, the bytes as their values and an error as its
   code. The statements hold on every bucket, role, input slice and offset. Where the 400 bytes of
   a ring fit inside the slice (`offset + 400` at most its length, as the codec calls the ring
   functions, at offsets 224 and 624 of 1,136 bytes), the reader returns the 50 values and the
   writer writes the ring; otherwise both return `InvalidAccountData`, and the slice the writer
   returns holds the bytes of its `(length - offset) / 8` first cells at the offset, every other
   byte unchanged.

73. **Account byte writers, readers and checks at d8a4d29f.** `write_bytes`, `write_u8`,
   `write_u16`, `write_i16`, `write_u32`, `write_u64`, `write_i64`, `write_u128`, `write_i128`,
   `write_array32`, `write_u192`, `encode_header`, `encode_prefix`, `read_i16`, `read_i64`,
   `read_i128`, `read_u192`, `require_zero`, `decode_header` and `U192VNext::is_zero`
   (`state::accounts`) are translated from their own extraction at edba36ea (the engine tree of
   d8a4d29f, unmodified; `--start-from` on the 20, `-sequential`, no opaque function). After
   Aeneas, the four calls of `Option::ok_or` and `Try::branch` on a mutable borrow (the
   `get_mut(..).ok_or(InvalidAccountData)?` of `write_bytes` and `write_u8`, through which every
   other writer goes) are renamed to the two hand models of section 3 that carry a backward
   function; no other text is changed. The 20 are proven for every input, and
   `Interface/AccountsWrite.lean` states them as follows.
   - A writer is stated by the bytes of the output after the call: `putAll` of its pieces
     (offset, bytes) on the bytes of the output (`Spec/AccountsWrite.lean`), the pieces written
     in order up to the first one that does not fit. A writer of several pieces (`write_u192`,
     `encode_header`, `encode_prefix`) that meets a piece that does not fit leaves the pieces
     before it written, as the Rust does. The answer is `Ok` when every piece fits and
     `InvalidAccountData` otherwise; a writer never panics. A number is written as its
     little-endian bytes, a signed number as those of its two's complement.
   - A reader is stated with `ReadsAt`, as the readers of item 46: its value when its bytes are
     inside the input, `InvalidAccountData` otherwise. `read_i16`, `read_i64` and `read_i128`
     return the number whose two's complement is the little-endian value of their bytes.
   - `U192VNext` is abstract and read through its three limbs, least significant first, as in
     item 46; `write_u192` and `read_u192` are stated with the limbs, `U192VNext::is_zero` by
     whether the three limbs are 0.
   - `require_zero` and `decode_header` are stated by their specifications `requireZero` and
     `decodeHeader`, on every input, refusals included.
   - The error of the extraction is read as in the other `Interface/` files (for example
     `Interface/Exposure.lean`): `Custom(n)` as `n`, the built-in variants as `2^32` plus their
     number, `InvalidAccountData` as `2^32 + 2`.
   The headline theorems (`Headline/AccountsWrite.lean`) are derived from these statements only;
   six of them also take a model of `Interface/AccountsRead.lean` (the readers proven at
   8f7606dd, item 8) and state that its readers read back what these writers wrote.

74. `Interface/OracleFrontier.lean`. A byte string is read as the list of its byte values; a rule
   (`&'static str`) as the `Rule` of the specification whose name it is (`ruleStr`), an answer
   `Result<(), Rule>` through `toR`; the records `F1Facts` and `O1Facts` field by field (`readF1`,
   `readO1`), the model's record types being fields of the model. The specification reads a byte
   past the end as 0 (`l[i]!`); the statements use the readers only inside the data, and state
   `validate_f1`, `validate_o1` and `validate_witness` on snapshots of at least 253, 430 and 302
   bytes (the largest offset each reads, plus one), which the 512-byte snapshot that
   `validate_frontier` passes to the first two satisfies.

75. `F1Rules`, `O1Rules`, `WitnessRules` and `F1Guarantees` (`Props/OracleFrontier.lean`) are
   named conjunctions, written out in their definitions; the headline theorems use the names.

76. `Interface/OracleEvidence.lean`. Errors are read as in item 3 of this section (every refusal of
   `oracle/evidence.rs` is `InvalidAccountData`, `2^32 + 2`, except the stale band of `evidence`,
   `OrderStalePrice`, `Custom(111)`, and the short snapshot of `contributor_ring_slot`,
   `InvalidInstructionData`, `2^32 + 1`). The error of `classic_converter_leg` has its own type,
   `ConverterRefusal` (`Account`, `Price`). A slice or a `[u8; 32]` is read as the list of its byte
   values. The extracted records `ClassicConverter`, `ConverterLeg`, `ConverterRefusal` and
   `Geometry` are types of the model with readings `conv`, `leg`, `refusal` and `geom` into the
   specification's records; the interface does not constrain these readings, and the instance of the
   extraction reads each field as the value it holds.

77. Domains. `dual_descriptor`, `compact_dlmm_descriptor`, `classic_converter_at`,
   `classic_converter_leg` and `degraded_converter` are stated for every input; `membership_len` on
   descriptors of 16 bytes or more and `dual_decision` on records of 8 bytes or more (both index the
   bytes directly); `evidence` and `snapshot_matches` on records of 80 bytes or more and snapshots
   of 472 bytes or more; `contributor_ring_slot` on the first `n` rows of the geometry with `n` at
   most 10 (the length of `Geometry::rows`) and each of these rows' rings (the 944 bytes from the
   row's start) inside the account, the bytes it slices. The statements of the degraded converter
   and the ring slot are the separate propositions `RefinesDegraded` and `RefinesRingSlot`, which
   the headline theorems about them take as an argument, next to the eight fields of `Refines`.

78. `layout` and `classic_live_depth`: `RefinesLayout` is stated on at most 10 rows in all (`layout`
   indexes `Geometry::rows` with the row count `n + s`) and accounts of at most 10 MiB, the Solana
   maximum, which keeps its byte cursor inside `usize`; `RefinesLiveDepth` on accounts of 651 bytes
   to 10 MiB whose bytes 649 and 650 (the counts it reads directly and passes to `layout`) add up to
   at most 10.

79. **The 11 functions of `accounting/mod.rs` at d8a4d29f.**
   `validate_maintenance_liquidation_vnext`, `require_same_binding`, `LiveLiabilityCandidate::store`
   and the eight error constructors are proven on one extraction, taken with `--start-from` on the
   11, with `-sequential` and the `--opaque` list of section 5, item 48 (the account encoders,
   `apply_trader_ring_plan`, `checked_bucket_claim_total`), from the copy of section 4, item 6
   (Charon 303 MB, Aeneas 217 MB, no refused body). The overlay keeps of it only the declarations
   that the conversions' extraction of item 48 does not hold (21), and resolves every other name to
   that extraction: the 68 declarations they share are checked to be the same text (the script that
   compares the two extractions: 87 declarations of the new extraction are the text of the union,
   its 5 referenced library functions are modelled), so `quote_e6_floor_wide` and `try_u64` keep
   their proofs (`try_u64_ge`). `margin_requirement_ceil` is the text of the private overlay, and
   its proof is the one of the private overlay. `Interface/AccountingMod.lean` reads an
   `EngineError` as a code (`Custom(c)` as `c`, the five built-in variants as `2^32 + 0..4`, as in
   the private overlay); a margin account through its market, market incarnation, collateral
   descriptor and descriptor hash (the four fields the binding check reads); a solvency account
   through its six live liability fields (of the same type as a candidate's six fields) and its 24
   other fields, which together determine it (`solvency_ext`). The equity is read as an integer, the
   requirement as a natural number.

80. **`validate_vault_ledger` on its own.** `Interface/AccountingMod.lean` states it with a model of
   its own (`LedgerModel`): a margin account read as the `Margin` of `Spec/OpenAllocation.lean` (its
   recognized raw atoms and its seed, allocated user, backing and payable claim atoms among its
   fields), the answer against `marketFree`. The instance is the extraction `Live` at d8a4d29f, with
   the reading and the equality of the private overlay (`rdG`, `ledger_refines`), proven before this
   contribution and checked up to date before use (`lake build --no-build`). The extractions `Live`
   and that of item 3 both declare the top-level instance `instDiscriminantMathErrorIsize`, so no
   module imports both: the two instances and their axiom checks are in separate modules.

81. **Record codecs of `state::{episode, matcher}` at d8a4d29f.** `Interface/EpisodeCodec.lean`,
   `Interface/MarketCodec.lean` and `Interface/RuntimeCodec.lean`. The Rust
   `encode(&self, out: &mut [u8; N])` of the market and runtime records is extracted as a function
   from the old array to the new one; the statements say that it returns, whatever the old array,
   the bytes of the record read. Each record is read through `view`, with every `[u8; K]` as its
   byte values, every unsigned integer as its value and every signed integer as the value of its
   two's-complement bits (`Spec.CodecBytes.leValue` of its little-endian bytes); the statements
   include that `view` is injective and that every record read fits the Rust types of its fields.
   The matcher errors `MatcherError::VNextAccountLength`, `VNextAccountDiscriminator`,
   `VNextAccountVersion` and `VNextAccountReserved` are `Custom(40)` to `Custom(43)`.

82. **The eight moves of `cross` at d8a4d29f, both ways (`Interface/CrossM.lean`).** A bucket is
   read through the four fields the moves read and write (`bucket`: free atoms, deployed basis,
   sequence, revision) and through the rest of its fields (`keepB`); an allocation through its
   status and four numbers (`alloc`) and the rest (`keepA`). In the overlay, `keepB` and `keepA` are
   the account with the fields read set to 0 (and the status to `Ready`). `Refines` asks that the
   two readers of an account determine it (`bucket_ext`, `alloc_ext`) and that the fields read are
   at most `u64::MAX` (`bucket_lt`, `alloc_lt`); the overlay proves all four for the extracted
   types, so they are not hypotheses. Error codes are read as in item 3 (`Custom(c)` reads `c`,
   `InvalidInstructionData` reads `2^32 + 1`); the status of an allocation is the five-variant
   `Spec.CrossM.Status`, read variant by variant. The model is the extraction of item 26, the two
   encoders opaque (section 4). The instance takes no hypothesis: `#print axioms` lists only
   `propext`, `Classical.choice` and `Quot.sound`.

83. **The four conversions to `ProgramError` at d8a4d29f (`Interface/ProgramError.lean`).** The
   conversions (`error.rs:171`, `:197`, `:204`, `:236`) are compiled only with the feature `solana`.
   Their extraction is of the engine source as it is at d8a4d29f with that feature, a stand-alone
   `Cargo.toml` (a `[workspace]` stanza carrying the workspace lints) and a `Cargo.lock` that pins
   `solana-program-error` 3.0.1, read offline from the local registry, started from
   `colada_engine::error`; it has no refused body, no hand model and no opaque function.
   `ProgramError` is the type of `solana-program-error` 3.0.1 as the translator reads it (26
   variants, `Custom` carrying a `u32`). `Interface/ProgramError.lean` reads it variant by variant
   (`Prog`), and `EngineError` variant by variant (`Eng`, with the codes of item 3); both readers
   are one to one, which the overlay proves for the extracted types (`eng_inj`, `prog_inj`). The
   number of a `ColadaError` or `MatcherError` variant is its discriminant (`e as u32`), as in
   `Interface/Error.lean`. The instance takes no hypothesis (axioms `propext`, `Classical.choice`
   and `Quot.sound` only).

84. **`wide` alone at d8a4d29f (`Interface/NetWide.lean`).** The model is a copy of the extraction
   in the private overlay with its namespace renamed and nothing else changed (checked by `diff`).
   The
   instance repeats on it the lemmas of the private overlay that prove `wide` (`wide_spec` and its
   arithmetic lemmas), and takes no hypothesis (axioms `propext`, `Classical.choice` and
   `Quot.sound` only).

85. **The eight moves of `cross` with their two encoders at d8a4d29f (`Interface/CrossMEnc.lean`).**
   The encoders' checks on the fields the moves never write are read on the rest of each account:
   `bucketOk` (collateral decimals in `6..=9`, mint shape in `1..=3`, five keys other than 32 zero
   bytes) and `allocKeysOk` (six keys other than 32 zero bytes); the allocation's status rule is
   `Spec.CrossMEnc.statusOk`, on the fields the moves read; `InvalidAccountData` reads `2^32 + 2`.
   The model is one extraction: Charon and Aeneas (`-sequential`) run once at d8a4d29f, in the
   source form of section 5, item 87, from the eight functions of `cross`, with no opaque function,
   so that `CrossBucketVNext::encode` and `CrossAllocationVNext::encode` come with their helpers
   (Charon 249 MB, Aeneas 135 MB); `Funs.lean` is post-processed as the private overlay says
   (`read_discriminant` qualified). Its definitions are, one for one, those of the extraction of
   item 26 and of the extractions of the two encoders, source comments aside (compared by a script),
   but for the two length constants `CROSS_*_VNEXT_LEN`, which nothing it extracts uses. The proofs
   of the two encoders and the proofs of section 5, item 82 are copied onto it with their namespaces
   renamed, and built unchanged. The instance (axioms `propext`, `Classical.choice` and `Quot.sound`
   only) rests on the two hypotheses of the next items.

86. **Hypothesis of section 5, item 85: the hand model of `RangeInclusive::contains`.** The hand
   model, the only library function of the extraction without a definition, is called twice by
   `CrossBucketVNext::encode`; the zero-key checks use `core.array.equality.PartialEqArray.eq` of
   the Aeneas library.

87. **Hypothesis of section 5, item 85: the form of `state::cross`.** The extraction is made from a
   rewritten source form in which the five status checks of `CrossAllocationVNext::encode` are moved
   into `#[inline]` helper functions, with the same expressions in the same order; the rest of the
   engine source is that of d8a4d29f. The equivalence with the Rust is by reading.

88. **The sampled collateral path of `oracle::route` with its `caps` callees at d8a4d29f
   (`Interface/RouteRestCaps.lean`).** The model is that of `Interface/RouteRest.lean`; `Refines`
   adds two fields on its callees `floorUsdc` and `overlap`, the latter on the pair of legs the
   route passes (`oracle/route.rs:266`, `:296`). A leg support is read with numbers (`supp`), and a
   refusal of the callees' specification (`none`) as `InvalidAccountData` (`orBad`, `2^32 + 2`).
   `Spec/RouteRestCapsM.lean` restates the definitions `Support`, `point`, `meet`, `real`,
   `sampledSet`, `common`, `short`, `overlap` and `sampledFloorUsdc` word for word, so that the
   repository builds on its own; the overlay checks by `rfl` that the definitions it copied
   are the same. The model is one extraction: Charon and Aeneas run once at d8a4d29f, in the source
   form of section 5, item 89, from the eight functions of `oracle::route` that the private overlay
   starts from, with no opaque function, so that `caps::sampled_floor_usdc` and `caps::overlap` come
   with their helpers and closure types; `Funs.lean` is post-processed as the private overlay says
   (`read_discriminant` qualified, a bound variable `error` renamed `error1`). Its definitions are,
   one for one, those of the private overlay (whose hand models of the two callees are items 2 and 3
   of section 4) and of the extraction of the two callees, source comments aside (compared by a
   script). Its hand models of library functions are those of the private overlay (section 3), with
   the two of the next items. The proofs of the two callees and the proofs of the private overlay
   are copied onto it with their namespaces renamed, and built unchanged. The instance (axioms
   `propext`, `Classical.choice` and `Quot.sound` only) rests on the three hypotheses of the next
   items.

89. **Hypothesis of section 5, item 88: the forms of the two callees.** The extraction is made from
   a rewritten source form of `oracle::caps`: the limb loops of `sampled_floor_usdc` run over index
   ranges, and its division loop over `wide.iter_mut.rev` is a new function `div_limbs` whose loop
   runs `k = 4 − t` for `t` in `0..5` with the same body; the closure `real` of `overlap`, with its
   `count`, two `any` and `fold`, is four index loops over the legs that skip the `POINT` legs, in
   the same order. The rest of the engine source is that of d8a4d29f. The equivalence with the Rust
   is by reading.

90. **Hypothesis of section 5, item 88: the hand model of `u128::pow`** of the overlay, called by
   `sampled_floor_usdc`.

91. **Hypothesis of section 5, item 88: the hand model of `Option::is_none_or`** of the same file,
   called by `overlap`.

92. **The Open fee and its two callers at d8a4d29f, both ways.** `candidate_open_pool_fee`,
   `candidate_open_allocation_with_pool_fee` and `candidate_increase_allocation_with_pool_fee`
   (`accounting::position`) are proven against `Spec/OpenFee.lean` on every input. Refusals are
   included, each with its code (`Interface/OpenFee.lean`).
   - **The fee.** `candidate_open_pool_fee` is proven on the extraction of item 48, where it calls
     the conversions proven there.
   - **The extraction of the two callers.** It was taken with `--start-from` on the three
     functions, `-sequential` and the opaque list of item 48, from the copy of section 4, item 6:
     Charon 309 MB, Aeneas 332 MB, no refused body. The post-processing renames 7 `FnOnce`
     implementations (rule 5).
   - **The assembled model.** The declarations this extraction adds to that of item 48 are copied
     word for word into its namespace. Two checks come first. Each shared declaration must be the
     same text: 95 are shared, `candidate_open_pool_fee` among them; 6 differ, the library functions
     this extraction leaves external and item 48 models (section 3). And the extraction must be the
     union of the two, declaration for declaration (128 declarations). A script that compares the
     text of the declarations makes both checks, not Lean.
   - **An unused declaration.** The extraction also declares the default method
     `Iterator::rposition` as an `opaque` constant with no body. No declaration refers to it.
   - **The calls inside the callers.** `require_same_binding`, `validate_vault_ledger` and
     `candidate_open_allocation` are handled with the lemmas of item 40. `validate_position_shape`
     is handled with those of the extraction of `candidate_increase_position` (item 49). Both sets
     are copied onto the private overlay, after a check that the extracted text is the same.
   - **What the interface reads.** `Interface/OpenFee.lean` reads a margin as item 40 does
     (`Margin`, `idG`), plus its creator fee share (`share`). It reads a trader bucket as item 40
     does (`Bucket`, `idT`). It reads a position through the fields its shape check reads (`pos`)
     and its allocated atoms (`posAlloc`). The binding test is a field of the model (`same`), whose
     instance is the test the Rust makes. A fee candidate is read as its margin, its bucket and its
     four amounts (`rdO`: the charge in quote units, the debit, the protocol atoms and the creator
     atoms). `Keeps` states that the candidate keeps the margin's and the bucket's other fields and
     the creator share. An `EngineError` is read as a code: `Custom(c)` as `c`, the five other
     variants as `2^32 + 0..4`.
   - **Two checks left out of the specification.** The Increase makes two checked operations that
     the specification does not have, and the proof shows that neither ever fails. The subtraction
     of the allocation from the bucket's free atoms cannot fail once the allocation is at most the
     free atoms. The position's allocated atoms plus the allocation cannot fail once the bucket's
     allocated atoms are the position's and the bucket's checked add has passed.

93. **The program source f1d121a7 and its extractions.** The five planners `plan_live_close`,
   `plan_live_close_full`, `plan_live_decrease` (`accounting/close.rs`),
   `plan_terminal_collect_vnext` and `plan_terminal_finalize_vnext` (`accounting/terminal.rs`) are
   proven at the program source f1d121a7 (engine tree 7da52968), taken with `git archive`. There the
   program holds them in forms with one continuing path per branching: `plan_live_close` calls five
   helpers once each, `plan_terminal_collect_vnext` is written anew, `plan_terminal_finalize_vnext`
   calls three helpers; `plan_live_close_full` and `plan_live_decrease` are as at d8a4d29f. The
   engine tree differs from that of d8a4d29f in four files only. `accounting/close.rs` and
   `accounting/terminal.rs` hold the new forms. The previous bodies stay there as test-only
   references, against which the program repository tested the new forms (boundary sets and random
   inputs, no mismatch); that test is the only link between these theorems and the bodies at
   d8a4d29f. `num/u256.rs` and `accounting/ring.rs` now hold in the program the loop forms of
   section 4, items 6 and 7 (the four limb loops over `0..4`, `checked_bucket_claim_total` and
   `apply_trader_ring_plan` over index ranges), with test-only references as well. For the five
   planners these loop forms are therefore the program's own text: the layers below find the
   extracted declarations the same text as those of the private overlay. The engine's `Cargo.toml`
   gets a `[workspace]` stanza and the lock file of the shared copy `eng-u256form`, so that Charon
   builds it alone and offline; no Rust source file is changed.
   - **The runs.** Charon and Aeneas run once per planner, `--start-from` on it, `-sequential`,
     with no opaque name, except in the decrease. Charon 307 to 318 MB (the collect's peak was not
     kept); Aeneas 723 MB (finalize), 826 MB (collect), 853 MB (live close), 864 MB (full close),
     957 MB (decrease). No refused body. The decrease taken with the full close and nothing opaque
     made Aeneas pass the 2.5 GB
     cap: `PositionVNext::validate_intrinsic`, reached through `candidate_decrease_position` and
     `PositionVNext::encode`, is 267,561 LLBC lines. The decrease is therefore taken alone with the
     account encoders `crate::state::accounts::_::encode` opaque, as in item 49.
   - **The post-processing.** Aeneas ends with code 1 on one thing only, the name clash of two
     `FnOnce` implementations, which the post-processing renames (as in item 90). Two layout scripts
     rejoin and reindent lines; a token comparison checks that they change no token.
   - **The layers.** Each extraction is copied into the namespace of a layer over the extractions it
     extends, by the transplant script: a declaration that a base holds as the same text resolves to
     the base's, and the others are copied word for word. (live close) over the private overlay
     (item 48) and the private overlay (item 52): 86 and 35 shared declarations the same text, 7
     differing (the library functions the bases model, section 3), 72 added. (full close) over these
     and the private overlay: one declaration added, `plan_live_close_full`; its `plan_live_close`
     is the private overlay's, the same 1,522 tokens. (decrease) over the private overlay: 86, 36
     and 66 the same text, 13 differing as above, 31 added. (collect): 84, 27 and 56 the same text,
     13 differing, 4 added. (finalize) over these and the private overlay: 11 added. The scripts
     compare the text of the declarations, not Lean. The library functions no base declares are the
     hand models of section 3, word for word.
   - **The raw extractions.** The five Aeneas outputs as generated stay in the overlay's
     `pl/val/{LClose, LFull, LDec, TCol, TFin}`, outside the library; nothing imports them.

94. **The live close planners at f1d121a7, both ways (`Interface/LiveClose.lean`).**
   `plan_live_close`, `plan_live_close_full` and the five helpers
   `owner_delta_loss_and_gross_credit`, `live_close_liability`, `remaining_positive_upper`,
   `live_positive_atoms_required` and `live_close_fee_quote_e6` are proven against
   `Spec/LiveClose.lean` on every input, refusals included, each with its code.
   - **What the interface reads.** A margin as item 40's `Margin`, and whether its lifecycle is
     `Active`, `CloseOnly` or `SafetyOnly` (`closable`). A solvency account through its aggregates,
     side aggregates, funded loss (remaining and spent quote), whether its runtime status is
     `Live` and its terminal phase `Inactive`, and its revision (`Solvency`). A trader bucket
     through its free and allocated atoms, its count of open unsettled positions, its owner side
     and fee side (ring, mature amount, cursor, maturity slot) and its revision (`Bucket`). A
     position through the fields its shape check reads (`Pos`, as `Interface/PositionShape.lean`
     does), its allocated atoms, final nonce, locked minimum pnl for a fee and revision
     (`Position`). A live liability candidate as item 39's `Cand`. A plan through all 28 fields of
     `LiveCloseFullApplyPlan`, its final position status as "is `Finalized`" (`Close`). The four
     binding tests are fields of the model (`sameS`, `sameT`, `sameP`, `sameSP`), whose instance is
     the test the Rust makes. An `EngineError` is read as a code: `Custom(c)` as `c`, the five other
     variants as `2^32 + 0..4`.
   - **The callees.** The live liability and the vault ledger check are handled with the lemmas of
     items 39 and 40 (`RealEquiv/Live*.lean`), the funded loss with those of item 28
     (`Exit2S.lean`), copied onto the private overlay with their names replaced (`LiveS2`).
     Declarations that name functions this layer does not hold are left out of the copies:
     `observe_refines` of `LiveO`, the close reward part of `Exit2C` (item 27), and `clone_obs`,
     `writeClose` and `apply_close_eq` of `Exit2S`. The conversions, the final debit,
     `quote_e6_floor_wide` and the ring plan are those of the bases, with their proofs (items 48 and
     52).
   - **A restated definition.** `Spec/LiveClose.lean` restates `claimTotal` of
     `Interface/RingClaim.lean` word for word: importing that file clashes in the overlay with the
     namespace.

95. **The live decrease at f1d121a7, both ways (`Interface/LiveDecrease.lean`).**
   `plan_live_decrease` is proven against `Spec/LiveDecrease.lean` on every input on which the
   position encoder returns (item 96), refusals included, each with its code. The model is the live
   close model of item 94 with the encoder's answer (`encodes p reduce enc`) and the planner. The
   specification decreases the position as item 49's `Spec/DecreaseM.lean`, takes the encoder's
   answer `enc` (`none`: it succeeds, `some c`: it refuses with the code `c`, returned as it is),
   resizes the live liability as item 39's `resize` without a parent cap, and closes the slice as
   `close` of item 94, with the position's own final nonce. The instance's `encodes p reduce enc`
   says: whenever the decrease of the position is accepted, the encoder returns, on the position
   with the six fields the decrease writes (size, notional, funding checkpoint and remainder,
   allocated atoms, revision), an answer read as `enc`. holds for every answer of the encoder. The
   proofs of item 49 for `candidate_decrease_position` and of item 39 for the resizing are copied
   onto the private overlay with their names replaced; in the private overlay the `FnOnce` instance
   of `ok_or_else` takes the name this extraction gives it
   (`accounting.overflow_error.Insts.CoreOpsFunctionFnOnceTupleEngineError`), and `open_refines` is
   left out of the private overlay (this layer does not hold `candidate_open_live_liability`).

96. **Hypothesis of item 95: the position encoder returns on the resized position.**
   `PositionVNext::encode` is an `opaque` constant in the private overlay. The statements of the
   decrease hold for each answer it gives and assume that it returns (no panic) on the resized
   position. Its source is the same at f1d121a7 as at edba36ea and d8a4d29f (`state/accounts.rs`,
   the same git blob a81086ba), and item 60's `encode_returns` proves on that encoder's own
   extraction that it returns on every position. The two extractions are not composed in Lean. On
   the second extraction of the decrease, with the encoder translated (item 101), this hypothesis
   is not needed.

97. **The terminal collect at f1d121a7, both ways (`Interface/TerminalCollect.lean`).**
   `plan_terminal_collect_vnext` is proven against `Spec/TerminalCollect.lean` on every input,
   refusals included, each with its code. The accounts are read as in item 94, and further:
   whether the margin's lifecycle is `Settled` (`settled`); the solvency account's runtime status
   `Terminal`, terminal phase `Collecting`, terminal funding freeze slot, terminal asset, `h`, low
   and high prices, the low and high collateral prices of its last joint observation, its cumulative
   funding index and its terminal positive total (`Terminal`); the position's terminal transition
   nonce and forced close reward revision (`TPos`). A plan is read through the fields of
   `TerminalCollectApplyPlanVNext` (`Collect`).

98. **The terminal finalize at f1d121a7, both ways (`Interface/TerminalFinalizePlan.lean`).**
   `plan_terminal_finalize_vnext` is proven against `Spec/TerminalFinalizePlan.lean` on every input,
   refusals included, each with its code. Its three helpers `terminal_fee_quote_e6`,
   `terminal_claim_exceeds` and `terminal_next_bad_debt` are proven inside that proof. The files are
   named `TerminalFinalizePlan` because `Spec/Interface/Headline/TerminalFinalize.lean` hold item
   36's `terminal_finalize_economic_position`.
   - **What the interface reads.** The margin as in item 94 and whether its lifecycle is
     `Settled`. The solvency account through its runtime status `Terminal`, terminal phase
     `ClaimsReady`, funding freeze slot, terminal low and high prices, `h`, position obligation
     count, open positive liability, terminal positive total and revision (`TermS`). The bucket as
     in item 94. The position through its status `Collected`, signed size, entry price, entry
     notional, pnl remainder, funding checkpoint and remainder, allocated atoms, whether its
     trading session and its authorization lane are all 32 zero bytes, its lane sequence and lane
     identifier, terminal gross credit, locked minimum pnl and fee rate, final nonce and revision
     (`TermP`). A plan through the fields of `TerminalFinalizeApplyPlanVNext` (`Final`).
   - **One binding.** The planner tests only that the solvency account names the margin's market,
     incarnation, collateral descriptor and descriptor hash (`sameS`, a field of the model whose
     instance is the Rust test). The bindings of the bucket and of the position are tested by its
     caller in the wrapper (`terminal_finalize_plan_from_accounts`: `validate_bucket_account`,
     `PositionVNext::validate_account`), which is not covered (section 6).
   - **The `u128` product.** The payable credit is computed as `u128::from(gross) * u128::from(h)
     >> 64`, with the Aeneas library's model of `From<u64> for u128`; the proof shows that the
     product fits `u128` once `h ≤ 2^64`, which the sequence check has established.

99. **Axiom check of items 94 to 98.** The overlay files print the axioms of the 50 theorems of the
   five chains (the refinements, the instances, and the headline theorems on the extraction: 15, 16,
   8 and 11): each rests on `propext` and `Quot.sound`, and 28 of them also on `Classical.choice`.
   No `sorry`, `admit`, `axiom`, `native_decide` or `implemented_by` appears in the Lean files of
   the overlay's folder (the templates Aeneas writes, `*_Template.lean.txt`, are not Lean files).

100. **`plan_live_close` with the override `match` inline (a copy of the source with one edit).** At
   f1d121a7 `plan_live_close` takes the live liability through the helper `live_close_liability`, a
   `match` on the candidate the wrapper passes. The program repository proposes the form with that
   `match` written inline in `plan_live_close`, as in the test-only reference body, and the helper
   removed. A copy of the source of item 93 with this one edit of `accounting/close.rs` (the diff is
   kept in the overlay) is translated three times as in item 93, `--start-from` `plan_live_close`,
   `plan_live_close_full` and `plan_live_decrease` (the last with the account encoders opaque):
   Charon 217 to 309 MB, Aeneas 1,315, 1,271 and 1,392 MB, no refused body, the same `FnOnce` name
   clash only. Against the layers of item 93, every declaration of the three is the same text as a
   base's except the inline `plan_live_close` (and `live_close_liability` is gone); the full close
   and the decrease are word for word those of the private overlay. The layer holds the inline
   `plan_live_close` and copies of the other two in its namespace, so that they call it; no hand
   model is added (section 3 unchanged).
   - **The equalities.** : the two `plan_live_close` are equal on every input (without a candidate
     by `rfl`, with a candidate `c`). : the two full closes and the two decreases are equal on every
     input.
   - **What carries over.** The refinements of items 94 and 95 hold of the inline form as they
     are (the last under the hypothesis of item 96), and so do the headline theorems on the
     extraction (the decrease where the encoder answers, the close and the decrease conserve
     backing, claims payable and free atoms). The helper's own statement in item 94 has no
     counterpart, and no instance of `Interface.LiveClose` is made for the inline form: that
     interface's model names the helper.
   - **Axioms.** prints the axioms of these 14 theorems: each rests on `propext`, `Classical.choice`
     and `Quot.sound`.
   - **Scope.** The program does not hold this form at f1d121a7; the theorems are about this edit,
     and another writing of the inline `match` needs the three translations and the comparison with
     the layers again. The program repository measured this form 28 CU cheaper per live exit and 61
     per Decrease; no CU figure is checked here.

101. **The live decrease at f1d121a7 with the position encoder translated.** `plan_live_decrease`
   is extracted a second time from the program source of item 93, `--start-from` on it,
   `-sequential`, with `crate::state::accounts::_::validate_intrinsic` the only opaque name, as in
   item 56: Aeneas 906 MB, so that `PositionVNext::encode`, `validate_locked_fee_bps`,
   `encode_header`, `encode_prefix` and the byte writers are translated. The post-processing is that
   of item 93 and a script of the private overlay, which renames the four calls of
   `Option::ok_or` and `Try::branch` on a mutable reference to `okOrBack` and `branchBack`. Against
   the layers of item 93 and the private overlay (item 56), every declaration is the same text as
   a base's: the encoder's twelve as the private overlay's (`POSITION_MAGIC`, `LAYOUT_VERSION` and
   `encode_header` are the same three declarations, grouped in other blocks), the others as those of
   the private overlay. Only `PositionVNext::encode`, `candidate_decrease_position` and
   `plan_live_decrease` reach the encoder. The layer holds the models of `RangeInclusive::contains`,
   `okOrBack`, `branchBack` and `validate_intrinsic` word for word from the private overlay (section
   3; section 4, item 8), the encoder's twelve declarations, and the two functions that call it, in
   its namespace so that they call it. A print with full names shows the statements below on the
   private overlay's `plan_live_decrease`, which calls the private overlay's
   `candidate_decrease_position` and encoder; the only names of the private overlay they reach are
   closures and `candidate_resize_live_liability`, which do not reach the encoder.
   - **The proofs.** The proofs of the encoder (item 56) and those of the decrease are copied onto
     the private overlay by namespace (the writer copy leaves out `read_bytes_eq`: this layer holds
     no decoder). : on a position whose locked fee passes `validate_locked_fee_bps` and which
     `validate_intrinsic` accepts, the encoder answers bytes, on the others `InvalidAccountData`
     (2^32 + 2) (`encode_answer`). So the premise `encodes` of item 95 holds on every input with
     that answer (`encodes_all`), and the decrease is stated on every input with no hypothesis on
     the encoder: `decrease_refines` (`decrease` of `Spec/LiveDecrease.lean`), `decrease_returns`
     (no panic), `decrease_conserves`, and `decrease_encoder_refused` (a resized position the
     encoder refuses gives `InvalidAccountData`).
   - **What this changes.** On this extraction the hypothesis of item 96 is replaced by the model
     of `validate_intrinsic` of section 4, item 8, which says which positions the encoder refuses.
     Items 95 and 96 stay as they are for the extraction in the private overlay.
   - **Axioms.** prints the axioms of 16 theorems: each rests on `propext`, `Classical.choice` and
     `Quot.sound`.

102. **The release commit 5b65de6c and its extraction.** The source is `git archive 5b65de6c
   programs` of the program repository (engine tree 35112c97; no worktree of that repository was
   made). One Charon and Aeneas run, `--start-from` on `crowd_premium_quote_e6` and
   `q64_ratio_floor`, `-sequential`, no opaque name: Charon 299 MB, Aeneas 291 MB, under the 2,500
   MB cap. Every body is translated: the nine functions of this item, `point_value_cmp` and
   `empty_live_book` with them, and the types they read. The LLBC `prem_rel.llbc` (3,815,714 bytes,
   sha256 starting 7a7c58addedc7c0a) embeds seven engine files (`lib.rs`, `accounting/mod.rs`,
   `accounting/solvency.rs`, `error.rs`, `state/mod.rs`, `state/accounts.rs`, `secure.rs`), each
   byte for byte the blob of 5b65de6c. `Funs.lean` (1,850 lines) is post-processed by the rules of
   section 2. Aeneas run again on the saved LLBC (298 MB), with the same post-processing, gives
   `Types.lean` and `Funs.lean` identical to the proven ones. The three library functions it calls
   without a model in the Aeneas library are modelled by hand in the private overlay (section 3), as
   definitions, with no axiom. The extraction is the overlay's, built by the overlay's
   `[[lean_lib]]` block.

103. **The limb arithmetic, both ways (`Interface/CrowdPremium.lean`).** Each function equals its
   specification of `Spec/CrowdPremium.lean`, including when it fails and with which failure:
   - `wide_product` (:857), on every input: `a × b` as its two 64-bit limbs.
   - `div_wide_digit` (:869), when `high` is below the divisor: `floor((high × 2^64 + low) / d)`.
     Its two correction loops are proven to terminate, with the invariant `q × d1 + rest = u` and
     `T < (q + 1) × v` (Knuth's algorithm D, two 32-bit digits). `div_wide` calls it with
     `high % d`, so always on this domain; with `high ≥ d` it is not stated (section 6).
   - `div_wide` (:907), on every input: the same quotient for a nonzero divisor; a division by
     zero (`fail divisionByZero`) at `d = 0`.
   - `q64_ratio_floor` (:917), on every input: `floor(n × 2^64 / d)`, `None` at `d = 0`.
   - `square_over` (:923), on every input: `floor(z² / w)` of the low 64 bits of `z` (the function
     reads `z as u64`; the premium calls it with `z < 2^55`); a division by zero at `w = 0`.
   - `point_value` (:930), on every input: `floor(x × p / 2^64)`, never failing.
   - `backing_share` (:939), on every input (`backingShareAny`): with `q = floor(B / 10,000)` and
     `r = B mod 10,000`, `(q × bps mod 2^64) + floor(r × bps / 10,000)` (the Rust's two
     `wrapping_mul`), and an overflow panic (`fail integerOverflow`) where that sum is `2^64` or
     more. It is `floor(B × bps / 10,000)` whenever that is below `2^64`, so for every
     `bps ≤ 10,000` (`backingShareAny_eq`; the Rust's comment says "for `bps` below 10,000", and
     the premium passes the field below 10,000 or `max(field, 3,000)`).

104. **`crowd_premium_quote_e6_at` and `crowd_premium_quote_e6`, both ways.** The specification
   `premiumAt` (`Spec/CrowdPremium.lean`) states the rule in the program's order: the field (0 reads
   as 500), the zero certificate, the gain key (`point_value_cmp` against the entry notional moved
   by 300 bps), the free lead, the second certificate, the closure's call, the lead and excess
   tests, the refusal at `z1 ≥ 2^55`, the premium `floor(z1² / D) − floor(z0² / D)` with `D =
   divisor × max(F, 1)` and its conversion to `u64` (refused at `2^64` or more). Refusals are
   `ExecutionBoundsExceeded`, code 36.
   - `crowd_premium_quote_e6_at` (:1002), for every shift below 128 and every nonzero divisor: an
     early answer is `Ok (0, 0)` without calling the closure; otherwise the extracted function is
     the closure's call at the own side's base followed by a continuation that returns on every
     answer of the call and reads as `premiumAt` with that answer (field `premium_at_any`). Field
     `premium_at`, kept: for every answer `c` of the call, when it returns, the function returns and
     reads as `premiumAt` with `c`.
   - `crowd_premium_quote_e6` (:953), for every input: `Ok (0, 0)` on its exempt paths (a field of
     10,000 or more, a secure reference, no side block outside an empty Live book), the closure
     never called (`premium_exempt`); otherwise it is `crowd_premium_quote_e6_at` at the side block
     (or the empty block of an empty Live book) with the constants `NET_HOT_OPPOSING_CREDIT_SHIFT`
     and `NET_PREMIUM_WIDTH_DIVISOR` read from the extraction, 0 and 2, and the two statements above
     follow (`premium_any`, `premium`).

105. **The closure `own_after`.** The Rust takes `own_after: impl FnOnce(u128) -> Result<u128,
   EngineError>`. The extraction takes a type `T0`, an instance `inst` of `core.ops.function.FnOnce
   T0 U128 (Result U128 EngineError)` and a value `own_after : T0`, and calls `inst.call_once
   own_after x`. Every statement quantifies over the three: any type, any instance, any value. The
   statements `premium_at_any` and `premium_any` carry **no hypothesis on the closure**: they say
   what the function is in terms of the call, so a call that fails makes the function fail with the
   same error and a call that does not return makes the function not return, and a call that answers
   `Ok v` or `Err e` gives `premiumAt` with that answer. The older fields `premium_at` and `premium`
   take as premise that the call answers some `c` when it is reached (one premise each, about the
   closure's call, not about any engine function); they are kept for the theorems written on them.
   The theorems that read the closure's answer (`extracted_at_after` and those built on it) take
   "the call at the own side's base answers `Ok v`" as a premise and hold for every `v`: a case of
   the analysis, not an assumed answer. What the program's closures answer (the base an Open or an
   Increase books) is not stated (section 6).

106. **Readers and constants.** The answer `(premium, base after)` is read as `(premium.val,
   base.val)` (`Interface.CrowdPremium.rd`); the closure's answer as its value or its error's code.
   The code of an `EngineError` is that of section 5 for the other interfaces: `Custom(c)` is `c`,
   the five `ProgramError` variants are `2^32` to `2^32 + 4`. The program's
   `ColadaError::ExecutionBoundsExceeded.into` is, on the extraction, `Custom` of its discriminant,
   code 36. The constants `NET_FLOOR_DEFAULT_BPS` (500), `NET_CAP_BPS` (3,000), `NET_SIDE_GAIN_BPS`
   (300), `NET_HOT_OPPOSING_CREDIT_SHIFT` (0) and `NET_PREMIUM_WIDTH_DIVISOR` (2) are the
   extraction's; the specification writes them as numbers and the proofs check each against the
   extraction.

107. **Two callees, read through the overlay's own models.** The gain key calls `point_value_cmp`
   (:807): its extracted text is proven equal to `compare (base × point × 10,000) (quote × bps ×
   2^64)` on every input (with the 4-tuple `cmp` of section 3), and the premium's proofs use that
   lemma. `crowd_premium_quote_e6` calls `empty_live_book` (:433): the model (no funded loss, no
   position, status Live) is proven equal to its extracted text. Neither row is the overlay's;
   neither answer is assumed.

108. **The headline theorems on the extraction (`Headline/CrowdPremium.lean`).** On any `Model`
   with `Refines`, and on the extraction through the private overlay: no premium on the exempt paths
   and on an early return (`extracted_exempt`, `extracted_at_early`), when the lead does not grow
   (`extracted_at_no_growth`) and when the lead after is worth at most the free lead
   (`extracted_at_within_free`); every premium charged is `floor(z1² / D) − floor(z0² / D)` and the
   base returned is the closure's (`extracted_at_formula`); a refusal exactly when the lead and its
   excess grow and `z1 ≥ 2^55` or the premium is `2^64` or more, with code 36
   (`extracted_at_refused`); monotone in the closure's answer, refusal included
   (`extracted_at_mono`); telescoping over landed calls (`Landed`: a call with its arguments, its
   closure and its answer `Ok (p, b)`; `extracted_fills_telescope`: chained at a fixed `D`, the
   premiums sum to at least `floor(z_end² / D) − floor(z_start² / D)`, and to exactly that when the
   excess only grows; one step differs from the area `(z_end² − z_start²) / D` by less than one
   atom, `stepCost_area`). These hold for every shift below 128 and every nonzero divisor. The entry
   point's theorems use the shipped 0 and 2: `extracted_exempt`, `extracted_premium`,
   `extracted_closure_fails`, the private overlay, which makes a landed call of
   `crowd_premium_quote_e6` a landed call of `crowd_premium_quote_e6_at` at 0 and 2, so that the
   telescoping applies to the entry point (at 0 the other side counts in full, `credit_shift_zero`;
   at 2, `D = 2 × max(F, 1)`, `width_divisor_two`).

109. **Axiom check of items 103 to 108.** prints the axioms of the 174 theorems of the chain: 117
   of the overlay modules `Limb`, `Limb2`, `Share`, `DivWide`, `Cmp`, `AtTail`, `AtMid`, `At`,
   `AtTop`, `Top`, `AtAny`, `Inst`, `Head`, and 57 of `Headline/CrowdPremium.lean`. 165 rest on
   `propext`, `Classical.choice` and `Quot.sound` or a subset of them, 9 on none; no other axiom. No
   `sorry`, `admit`, declared axiom, `native_decide` or `implemented_by` in the overlay's files.

110. **The Mimir price normalisation at 5b65de6c.** The statements of
   `Interface/RouteMimir.lean` (`pow10_u128`, `normalize_mimir_price_x64` and
   `normalize_mimir_price_x64_ceil` return, on every input, and read as `pow10`, `normalizeMimir`
   and `normalizeMimirCeil`) are proven on the extraction of the program's source at 5b65de6c taken
   as item 1 says. The proofs are those of item 47 for this extraction; the step that read the hand
   model of the range now evaluates the extracted negation and `RangeInclusive::new`. No hypothesis
   on another function's answer; the two library models of item 3. Headline theorems
   (`Headline/RouteMimir.lean`): the exponent refusal, the floor and the ceiling of the exact
   quotient, and the bound of `pow10_u128` (`10^n` up to `n = 38`, `Overflow` from 39), on the
   specifications and on every model with `Refines`, with witnesses closed by evaluation and
   negative controls; axioms `propext`, `Classical.choice`, `Quot.sound` only.

111. **The translator and the extractions.** Charon and Aeneas (toolchain `bin-nightly-20261125`)
   are not verified. No extraction is new: the overlay reuses four, read only, whose LLBC files
   embed the release text of the files these functions are in (each embedded engine file compared
   with the blob of 5b65de6c):

   | Extraction (Lean) | LLBC | Bytes | sha256/16 | Embedded engine files | Rows |
   |---|---|---:|---|---|---|
   | | | 6,026,015 | 7b36c44d1c617ca9 | 5 of 5 byte-identical | the 19 of `oracle/evidence.rs` |
   | | | 4,493,935 | 67ca18f370db7c03 | 6 of 6 byte-identical | `oracle/caps.rs` `div_limbs`; `oracle/admission.rs` `feed_depth_row(s)` |
   | | | 2,749,099 | 91ee54fe2cdde774 | 9 of 11 byte-identical (`accounting/terminal.rs` among them), `state/mod.rs` identical before its test module, `state/accounts.rs` differs | the 3 of `accounting/terminal.rs` |
   | with the layer | | 4,246,924; 4,317,183 | ac0d38aca0b951cf; c57562aeca2506b3 | first: `accounting/close.rs` byte-identical, `state/accounts.rs` and `accounting/solvency.rs` differ; second: 12 of 12 byte-identical | the 5 of `accounting/close.rs` |

   The private overlay adds no extracted code for these rows; it holds the proofs. The layout
   row is read through the split of the extracted `layout_row` into `layout_rowF`, `dualF`, `tailF`
   and `updF`, equal to the extraction by `rfl` (`layout_row_fold`).
112. **Older extractions where the release text did not change.** Two of the extractions read a file
   that differs from 5b65de6c; the rows rest on declarations that do not depend on it, checked by a
   closure over exact names of the extracted definitions:
   - `terminal_fee_quote_e6`, `terminal_claim_exceeds`, `terminal_next_bad_debt` reach, in the
     private overlay, six definitions (themselves and the closure of the first), none of
     `state/accounts.rs`.
   - `live_close_liability` is the re-extraction's, proven equal by `rfl` to the, then by the
     every-input lemma. The four other close helpers are the declarations: they reach 27 definitions
     there, none of the seven the release changes; the comparison found the other declarations
     `plan_live_close` reaches the same text as the re-extraction or different in `Source:`
     positions only, apart from the library functions the overlay models by hand where the release
     template leaves them opaque (item 4).
113. **Hand models of library functions.** The chain theorems reach these models of the extractions'
   `FunsExternal` files (axiom check, field 7 of the `refines` rows):

   | Chain | Hand models reached |
   |---|---|
   | | `RangeInclusive::contains`, `Option::and_then`, `Option::is_none_or`, `Result::is_err`, `Result::ok` |
   | | `TryFrom<u128> for u64` |
   | | `slice::Iter::rposition` (with its helpers `LibModel.{items, back, search}` of the conversion extraction), `TryFrom<u128> for u64`, `PartialEq` for `Ordering`, `RangeInclusive::contains`, `Result::and_then`, `Result::map_or` |
   | | none |
   | | `u64::checked_shl`, `Option::and_then`, `Option::ok_or_else`, `Result::is_err`, `Result::ok` |
   | | `u64::checked_shl`, `PartialEq` for `Option`, `Option::and_then`, `Option::is_none_or`, `Result::is_err`, `Result::ok` |
   | | `PartialEq` for `Option`, `Option::and_then`, `Option::is_none_or`, `Result::is_err`, `Result::ok` |
   | | `Option::and_then`, `Option::is_none_or`, `Result::is_err`, `Result::ok` |
   | | `eq` and `ne` of a slice with an array (`listEqBy`), `RangeInclusive::contains`, `PartialEq` for `Option`, `Option::and_then`, `Option::is_none_or`, `Option::ok_or_else`, `Result::is_err`, `Result::ok` |

   No engine body is modelled by hand: every function of the engine these chains reach is its
   extraction.
114. **Readers.** The statements read the extracted values through: `Interface.OracleEvidence.bytes`
   (a byte slice as the list of its values); the extractions' error readings
   (`InvalidInstructionData` as 2^32 + 1, `InvalidAccountData` as 2^32 + 2); `limbs` (the five limbs
   of `div_limbs`); `rowsOf` (the start of each of the geometry's ten rows, for the ring and module
   rows); `geomOf` (every field of the geometry: rows, members, `w`, converter, sysvar flag,
   externals, for `layout_row`); the (the market solvency, the position and the live liability
   candidate of the close helpers, as `Interface.LiveClose`).
115. **The width of `usize`.** Aeneas models `usize` with `System.Platform.numBits` bits (32 or
   64); `Usize.max` is `2^numBits − 1`. The overflow cases of `feed_depth_row(s)`, the ring rows,
   `layout_module` and `layout_row` are stated against `Usize.max` and proven for both widths.
116. **Choices in the statements.** A panic of the specification reads as Aeneas's failure:
   `Interface.RingRows.RefinesX` maps an index panic to `arrayOutOfBounds`, an integer overflow to
   `integerOverflow`, a slice range outside its slice to `panic`;
   `Interface.EvidenceHelpers.RefinesB`
   and `RefinesP` map `none` to `arrayOutOfBounds`; `div_limbs` fails with `divisionByZero`. On a
   refusal, the values the `&mut` arguments of `contributor_ring_slot_row`,
   `classic_live_depth_row`,
   `layout_module` and `layout_row` hold afterwards are not stated (their callers stop on a
   refusal).
117. **The axiom check.** The axiom check on ten islands, one per chain: 12 to 63 modules and
   773 to 5,548 owned declarations each, none reaching an axiom other than `propext`,
   `Classical.choice` and `Quot.sound`, no loaded module that differs from its source. `#print
   axioms` of every theorem of the overlay and of the seven `Spec` files (one file per chain): 136
   theorems, `propext`, `Classical.choice`, `Quot.sound` or a subset. No `sorry`, `admit`, declared
   axiom, `native_decide` or `implemented_by`.

118. **The release text and its extractions.** The 30 helpers are new at 5b65de6c. Each statement
   is proven on an extraction of the release text: the LLBC each extraction comes from embeds only
   engine files that are, byte for byte, the blobs of 5b65de6c (`lib.rs`, `state/mod.rs`,
   `error.rs`, and `state/accounts.rs` with `secure.rs`, `state/cross.rs`, `state/matcher.rs` or
   `state/orders.rs`). Where the extraction of the release text calls a reader or uses a type that
   an earlier extraction of the same text already holds, it uses that one; the helpers of the
   release extraction are proven equal, by unfolding every definition, to the helpers of the
   extraction the earlier proofs used. In the three decoders' chains, that extraction is proven
   equal, on every input, to a statement-by-statement model of each decoder; in
   the chain of `solvency_scalars_ok`, the extracted `JointObservationVNext::is_zero` is proven
   equal to the test "every field is zero". No step of a chain is a hand-written body without such
   a proven equality.
119. **What a helper statement says.** `Interface.SolvencyHelpers`,
   `Interface.PositionHelpers`, `Interface.CrossHelpers`, `Interface.MatcherHelpers` and
   `Interface.OrderHelpers` state, for every input, that the helper returns (no panic) and that its
   boolean is the specification's boolean. The record types are abstract in `Model`, read through
   `fields`, `view` or the arguments' values; in the overlay the readings copy each field of the
   extracted record (the scalar itself in `Interface.SolvencyCodec.Fields` and
   `Interface.PositionCodec.Fields`; its value, an `i64` as its signed value, in the cross
   allocation and order records). `Interface.MatcherHelpers` reads the `i64` closed time as its
   64 bits as a natural number: the helpers only compare it with zero. `Interface.OrderHelpers`
   states the three order helpers for both values of `limit`, and not only for the value `encode`
   passes.
120. **What a decoder statement says.** `Interface.SolvencyDecoders` states, for every byte string
   (and every `long_entry_max` for `decode_loss_or_side`), that the decoder returns and that its
   Rust `Result` reads as the specification's answer (section 5, item 2), the decoded parts through
   readings that the statement requires to be injective (`secure_inj`, `capacity_inj`,
   `funded_inj`, `side_inj`; proven for the overlay's readings), so that equal readings are equal
   parts. Every error is `InvalidAccountData`.
121. **`pending_invalid` and its error.** `pending_invalid` reads the `u64` at byte 272 only for a
   pending close with a status from 2 to 5. Its statement covers every input: on an account shorter
   than 280 bytes the reader `u64_at` returns `custom(VNextAccountLength)`, `EngineError::Custom` of
   the discriminant 40, and `pending_invalid` returns that error; the statement does not assume the
   account long enough.
122. **Rust `core` functions in the chains.** Seven chains reach bodies that the extraction
   supplies for Rust `core` functions (section 3): the three decoders (`slice::Iter::all`, and
   `Option<&T>::copied` for `decode_closeout_capacity`), `solvency_scalars_ok` and
   `solvency_secure_ok` (`RangeInclusive::contains`), `position_open_ok` (`TryFrom<i128> for u64`,
   `i64::unsigned_abs`) and `pending_invalid` (`Option::and_then`, `Option::ok_or_else`,
   `Result::ok`, through `u64_at` and `array`). Each of these bodies is proven equal, as a function,
   to the shared model of the same function in `Shared/RustCore` (the helper of `Iterator::all` by
   induction on the list, `Iterator::all` by unfolding both definitions and that equality, the
   others by unfolding both definitions); these seven rows carry the mark "core models". The other
   23 reach only definitions of the Aeneas library and of the extraction.

123. **The translator.** Charon and Aeneas, not verified. The texts are extractions imported read
   only:
   - of the release 5b65de6c (engine tree 35112c97): the private overlay (`increase_entry_price`,
     `candidate_increase_position_at`) and the private overlay (the planners, with the re-extracted
     `PositionVNext::encode`);
   - of files byte-identical to those of 5b65de6c: the private overlay (the program's
     `PositionVNext::validate_intrinsic` and `MarketSolvencyVNext::validate_intrinsic`, with their
     helpers `position_*_ok` and `solvency_*_ok`);
   - the private overlay (`candidate_open_allocation`, the same text as the re-extraction of
     5b65de6c);
   - of other commits, for functions whose census status at 5b65de6c is "same": the private overlay
     (`candidate_decrease_position`, `apply_live_decrease_position_plan`); the private overlay
     (program candidate edba36ea, engine tree d8a4d29f:
     `candidate_refresh_closeout_capacity_vnext`); the private overlay
     (`MarketSolvencyVNext::encode` and the 35 declarations it uses, each identical, comments aside,
     the extraction of the program's source at 14ee7551, engine tree f805e572).

124. **Copies word for word.** Where an extraction leaves an encoder `opaque`, the function's text
   is copied into a layer where the name resolves to the translated encoder. Each copy is compared
   with its source token for token (lines, sha256/16) or declaration by declaration:
   - `PositionVNext`: the validator, 925 lines, `3a581e32b0b6d91b`; the encoder (12 declarations),
     761 lines, `cbe40021db92b4eb`; the library models of the layer (`RangeInclusive::contains`,
     the `ok_or` / `branch` helpers), 33 lines, `d1f8244340b13b6e`;
     `candidate_increase_position_at`, 268 lines, `c8a4ec880f2b912e`;
     `candidate_decrease_position`, 170 lines, `7f1298c78f85436a`;
     `apply_live_decrease_position_plan`, 37 lines, `4f5b0e42bdb5de58`; the encoder layer between
     its two copies, 1,721 lines, `41e0bfb5f4cf2696`; the three proof files of the decrease plan,
     172 / 144 / 118 lines. A compiled comparison of the plan copies with their sources lists, as
     the only differences, the encoder constant, the callee, `_proof_N` auxiliaries and the names
     of auxiliary matchers (Lean shares a structurally equal matcher under another name).
   - `MarketSolvencyVNext`: 58 declarations, each identical to its source (5,888 lines, none
     differing): the encoder and 35 declarations of the private overlay, the 13 declarations of the
     program's `validate_intrinsic`, two closure types, and the 7 bodies that the private overlay
     supplies (item 127; the hand model of `validate_intrinsic` renamed `H.…`, item 125). The text
     of the refresh and of the two freezes: the 42 declarations of the private overlay (1,148
     lines), identical; its `opaque` declaration of the encoder is the one declaration left out, the
     name resolving through an `export` to the translated encoder. The proofs of the encoder's
     answer (16 files) and of the refresh and the freezes (10 files), and the second extraction of
     the validator (13 declarations, 372 lines), are their sources with names renamed to the copies
     (namespace prefixes, the hand model's `H.` name, the repository's `Headline.QuoteCallers` for a
     copy of the same text); one proof differs: `vi_eq` (the validator's answer), proven through the
     private overlay instead of `rfl` on the hand model.

125. **Hand-written bodies, each with its proven equality.**
   - the private overlay (the hand model in the chain of `plan_live_decrease`) = the program's
     extraction.
   - `state.accounts.MarketSolvencyVNext.validate_intrinsic` of the private overlay = the program's
     extraction, and the private overlay's encoder = the program base's extraction
     (`rfl` with all definitions unfolded): first two
     conjuncts of the private overlay, `encodes_to_cited`, `funding_accrual_cited`, `accept_cited`.
   - the private overlay (the same hand model, copied): in no statement and in no chain; the proofs
     of the encoder's answer reach it through the private overlay (the program's extraction equals
     it on every account).

126. **Specifications written by hand, inside the statements.** `positionIntrinsic` (the checks of
   `PositionVNext::validate_intrinsic` as a formula; the translated validator returns `Ok()` exactly
   when it holds: the private overlay) and `feeOk` define the encoder's acceptance of a position.
   and `joValid` define the encoder's acceptance of a solvency account; the program's validator
   returns `Ok()` exactly when `solvencyIntrinsic` holds, and the encoder's answer on every account
   is the private overlay. `progIntrinsic` / `encValid` / `encAnswer` (the solvency functions) are
   defined from the program's extraction of the validator and an image of the layout. The rest are
   the repository's `Spec` files.

127. **Rust `core` models and Aeneas helpers.** The chains reach bodies supplied by each extraction
   for functions the translator does not translate: `TryFrom` (u64 from i128 / u128, i64 from u64,
   i16 from i128), `unsigned_abs`, `checked_div_euclid`, `checked_rem_euclid`, `signum`,
   `checked_shl`, `saturating_abs`, `From<u64> for i128`, `RangeInclusive::contains`,
   `Option::ok_or_else` / `and_then` / `clone` / `eq`, `Result::and_then` / `map_or`,
   `Ordering::eq`, `Iterator::all` / `rposition` on slices, and the helpers `okOrBack`,
   `branchBack`, `scanUntil`, `LibModel.{items, search, back}` (per function: the forms patch). None
   is proven equal to a shared model yet. The copies made for the layers (`contains` of the two
   position layers, `Iterator::all`) are the source's text; the two copies of `contains` are proven
   equal by `rfl` to those of the private overlay.

128. **Opaque declarations.** No constant reached by the statement or by the proof of any of the
   thirteen theorems is opaque (two walks from each theorem: from its type with definitions unfolded
   and proofs not entered, and through types and values of everything reached)., `at_answer` and
   `refines` reach the opaque through their model, which is why `increase_entry_price` and
   `candidate_increase_position_at` are stated anew.

129. **Axioms.** A kernel-level walk (types and values of every constant reached, the stored axiom
   table of each library module) finds only `propext`, `Classical.choice` and `Quot.sound`: for
   each of the 64 theorems walked one by one, and for every owned declaration of the seven import
   islands (3,946, 3,982, 6,193, 3,103, 1,603, 1,610 and 4,400 declarations; 0 reaching another
   axiom). For 26 and 40 declarations of two islands, in five repository modules
   (`Interface.ConvertWide`, `Headline.ConvertWide`, `Interface.QuoteCallers`, `Interface.Freeze`,
   `Headline.Freeze`), the walk reaches standard axioms that the module's stored table does not
   list. No `sorry`, `admit`, declared axiom, `native_decide` or `implemented_by` in the overlay
   files of these theorems.

130. **Not established here.** The equalities of item 127; the wrapper's price path into
   `candidate_increase_position_at` (a premium callback of the wrapper program, outside the
   engine); that the texts taken from other commits (item 123) are what a new extraction of
   5b65de6c would produce (the census compares the Rust text, not the translation); the
   translator, the Lean kernel and compiler.

131. **The feed depth and the live cap with the live depth composed
   (`Interface/OracleFeedDepthDomain.lean`).** `Domain x`: the account has 651 to 10,485,760 bytes
   and its row counts (bytes 649 and 650) add up to at most 10, the domain of `RefinesLiveDepth`
   (`Interface/OracleEvidence.lean`). `Refines` states `classic_live_depth`, `feed_depth_usd` and
   `live_cap` on the domain, with no premise on an answer of `classic_live_depth`: they return
   `classicLiveDepth` of the account, `feedDepthUsd` of it and `liveCap` of it. `Refines.of_callee`
   derives it from the statements of `Interface/OracleFeedDepth.lean` (for every answer of the
   callee) and the callee's statement on the domain. `FailsOutside` states that the three functions
   fail on at most 650 bytes and on more than 650 bytes with row counts adding up to more than 10.
   The instance is on the program's own text: the extraction of `oracle::admission` with
   `classic_live_depth` taken from the program candidate 88c321dd (its `oracle/admission.rs`,
   `oracle/evidence.rs`, `oracle/caps.rs`, `error.rs`, `oracle/mod.rs` and `lib.rs` have the same
   git blobs as at 5b65de6c), with the caller theorems of the existing instance and the proof of
   `classic_live_depth` on the extraction of `oracle::evidence` copied onto it with its namespace
   renamed and built unchanged. The supplied bodies of Rust core functions of that extraction
   (`FunsExternal.lean`) are used as they are; their equality to the shared models of section 3 is
   not proven here. Witness `domain_zeros651` (651 zero bytes), negative control
   `not_domain_rows11`; on these 651 zero bytes the live depth of the specification refuses with
   `InvalidAccountData` (`classicLiveDepth_zeros651`), and so do the program's `feed_depth_usd` and
   `live_cap` (the overlay's `feed_depth_zeros651`, `live_cap_zeros651`). On an account of 2,506
   bytes with one row (`liveOne`, evaluated by kernel reduction, `decide +kernel`), the live depth
   is accepted with value 2^16, `feed_depth_usd` at minimum end slot 0 accepts `(2^16, 1)` quoted in
   6 decimals and `live_cap` accepts 16,384 (`classicLiveDepth_liveOne`, `feed_depth_liveOne`,
   `live_cap_liveOne`; on the extraction, the overlay's theorems of the same names). After an
   accepted live depth the configuration and, with the snapshot flag, the converter snapshot's lower
   bound are inside the data (`config_inside`, `lower_inside`; `config_inside_of_answer`,
   `lower_inside_of_answer` for a model stated on the domain and failing outside it; the overlay's
   `config_inside`, `lower_inside` on the extraction). The hypotheses of the other theorems hold on
   variants of that account, closed by evaluation: ring version 0 (`not_ready_witness`,
   `first_row_witness`), a configuration in 7 decimals (`decimals_witness`), a value and completed
   depth of 2^127 (`overflow_witness`), and an account of 5,251 bytes with one feed row and one
   converter row in 9 decimals (`Headline/OracleFeedDepthSnapshot.lean`: `nine_witness` accepts
   `(65, 1)` at a lower bound of 1 in Q64, `lower_inside_witness`, `lower_inside_of_answer_witness`;
   `Headline/OracleFeedDepthSnapshotZero.lean`: `conversion_witness` refuses at a lower bound of 0);
   the overlay states the program's answers on each of them. On every account, with no length or
   row-count premise, the program's `feed_depth_usd` and `live_cap` fail with an index out of bounds
   where `classic_live_depth` does (at most 650 bytes, or row counts adding up to more than 10) and
   otherwise return `feedDepthUsd` and `liveCap` of `classicLiveDepth` of the account
   (`RefinesTotal` of `Interface/OracleEvidenceTotal.lean` against `classicLiveDepthTotal` of
   `Spec/OracleEvidenceTotal.lean`): the overlay's, from the every-input statement of
   `classic_live_depth` proven on the extraction of `oracle::evidence` copied onto this extraction
   with its names renamed and built unchanged. `#print axioms` on the 14 declarations of the chain,
   the 56 of `Headline/OracleFeedDepthDomain.lean`, the 10 of the two snapshot files and 36 of the
   overlay: `propext`, `Classical.choice` and `Quot.sound` only.

132. **The translator.** Charon and Aeneas (toolchain bin-nightly-20261125), not verified. Five
extractions of the release 5b65de6c (`git archive 5b65de6c programs`, engine tree 35112c97), made by
this contribution, none with an opaque function:
   - crossj: the eight cross moves with both account encoders (LLBC 1,975,372 bytes, sha256/16
     `24c6ad2030584330`);
   - codecj: the two order decoders and encoders (1,260,120 bytes, `021fd139e3ed2718`);
   - expj: `exposure::feed_oi_adjust_funded` (498,103 bytes; no supplied body);
   - ringj: `accounting::ring::advance_trader_ring` (951,942 bytes, `91af85825e7bd662`; no supplied
     body);
   - decj: `accounting::position::candidate_decrease_position` with `PositionVNext::encode` and
     `validate_intrinsic` (2,057,944 bytes, `32d38e3cda8e5827`). Each Lean output is used as
     generated; the only edits: imports and `open` of the type declarations of an earlier extraction
     whose text is the same (compared block by block), `read_discriminant` qualified, and, in decj,
     the two calls of `Option::ok_or` / `Try::branch` that Aeneas emits with a backward function
     sent to the library models of them.

133. **Equal to the extractions the earlier proofs use.** Each release function is proven equal to
the function the earlier proofs are about by `rfl` with every definition unfolded (the kernel
compares the two definitions, so differences of names and auxiliary helpers do not matter,
differences of behaviour would): the cross moves and encoders to the earlier extraction of
`state::cross` (10 equalities), the decoders to the earlier extraction of the order codec (2), the
exposure adjustment and the trader ring to the earlier extractions (edba36ea), the decrease to its
copy. The earlier proofs are built here from their sources, read only.

134. **Supplied bodies in the chains: Rust `core` functions only.** No hand-written body of a
project function is reached by any of the thirteen statements or their proofs (kernel walks in check
files). The supplied bodies reached are Rust `core` library functions, each the copy of its
extraction, and each copy is proven equal to the shared model of the same function
(`Shared/RustCore`), in the
private overlay. The shared models' own conditions (characterisation, comparison with `rustc`) are
those of section 3 (the shared models of Rust `core`):
   - cross rows: `RangeInclusive::contains`;
   - order decoders: `PartialEq<[u8; N]> for [u8]` (`eq`, `ne`) and `Iter::any`, with their helpers
     `listEqBy`, `scanUntil`;
   - decrease: `TryFrom<u64> for i64`, `TryFrom<i128> for u64`, `i64::unsigned_abs`, `i64::signum`,
     `i128::checked_div_euclid`, `i128::checked_rem_euclid`, `RangeInclusive::contains`,
     `Option::ok_or_else`, `Option::and_then`, and the `Option::ok_or` / `Try::branch` helpers with
     backward functions;
   - exposure adjustment and trader ring: none.

135. **Opaque declarations.** None of the project is reached by any statement or proof; the opaque
constants reached are Lean's and Aeneas's own (`Aeneas.Std` `wrapped` internals, `Lean.opaqueId`,
`String.Internal.append`, `System.Platform.getNumBits`). The opaque encoders of the earlier
extractions are not reached.

136. **Axioms.** Every theorem of the overlay rests on `propext`, `Classical.choice`, `Quot.sound`
only (kernel walk and `#print axioms`); no `sorry`, no declared axiom, no `native_decide`, no
`implemented_by`.

137. **What the statements say and do not say.** The cross rows give the returned accounts (the
moves return accounts; the bytes an encoder writes are the encoder rows' statements). The decoder
rows state acceptance through the byte layouts `frontierBytes` / `positionBytes`. The decrease row's
acceptance test `valid` is the encoder's own answer, proven from its translated body (the fee rate
check and `validate_intrinsic`). The ring row fixes the returned bucket (`withSide_unique`); it says
nothing about callers.

138. **The secure reference step and the open breaker on every input (`Spec/SecureStepTotal.lean`,
   `Interface/SecureStepTotal.lean`).** `stepAtTotal`, `stepTotal`, `breakerSidesTotal` and
   `breakerTotal` follow the Rust's order of evaluation on unbounded integers and name each stop: an
   overflow of a checked `u128` multiplication or addition, or `Ord::clamp` with its lower bound
   above its upper bound (`StepStop`, read as the translation's `integerOverflow` and
   `assertionFailure` by `stopError`). Inside the premises of `Interface.SecureStep.Refines` they
   equal `Spec/SecureCandidateM.lean` (`stepAtTotal_of_le`, `breakerSidesTotal_of_lt`), and
   `refines_of_total` recovers `Refines` from the four statements on every input. Proven on the
   extraction of program tree 006d4f53. Hand bodies: the two Rust core functions the extraction
   supplies, `u128::abs_diff` (used by the breaker) and `RangeInclusive::contains` (used by the
   step), as the existing statement of these functions already uses them; `clamp` is the
   translator's library.

139. **The stored secure reference is inside the premises (`Interface/SecureReferenceBound.lean`).**
   A solvency account's secure reference passes `SolvencyOk` only with a price at most `P_MAX_Q32`
   (`solvencyOk_secure_le`); the decoder returns only such references and the encoder writes only
   such references (`decode_secure_le`, `encode_secure_le`, from `Interface.SolvencyCodec` and
   `Interface.AccountChecks`); the step from such a reference, at every rate below `2^55`, keeps it
   at most `P_MAX_Q32` (`step_le`, `step_at_le`); and such a price is below `2^114`
   (`breaker_premise`), the breaker's premise. On the extractions: the private overlay on the
   solvency codec model (program tree 14ee7551, whose `state/accounts.rs` and `secure.rs` are those
   of 5b65de6c, used as they are), and the private overlay on the private overlay
   (`secure_reference_step` calls the step at the rate 200, and `secure_breaker_allows_open` calls
   the sides function with both sides guarded). The two extractions define the same Rust core
   function `RangeInclusive::contains` and cannot be imported together: the composition is the
   repository theorem `decoded_in_domain`, stated for any two models that satisfy the two
   interfaces, each instantiated separately. The callers are in the wrapper program, which is not
   extracted: read in its source at 5b65de6c, it passes the reference decoded from the solvency
   account to `secure_reference_step` and the stepped reference to `secure_breaker_allows_open`; no
   theorem here is about the wrapper.

140. **`funded_signed_floor` on every input and the quotients its caller passes
   (`Spec/FundedSignedFloorTotal.lean`, `Interface/FundedSignedFloorTotal.lean`).**
   `fundedSignedFloorTotal` names the two stops (the checked addition `quotient + remainder` above
   `u128::MAX`, the negation of `i128::MIN`) and reads the result through the `as` cast (`asI128`);
   it equals the existing specification below `2^127 - 1` (`fundedSignedFloorTotal_of_lt`). Proven
   on the extraction of program tree 006d4f53 (the function calls only the translator's library).
   `callers_in_domain` bounds, on integers, the two quotients that `funded_net_and_capped` computes
   (the price move `|size| * |exit - entry| / entry` and the funding move from the two halves of the
   index difference) for every size up to the funded cap, positive `u64` entry price, `u64` exit
   price and `i128` indices: the expressions are those of the caller's proven statement, matched by
   reading, not composed into one theorem with the extracted caller.

141. **The beta-limit readers on every input (`Interface/ExposureReadTotal.lean`).** `Stops` states
   `read_beta_limit_raw` and `beta_limit_quote_e6` on a slice that ends at or before `offset + 2`:
   the first byte read past the end stops (`arrayOutOfBounds`); `readBetaTotal` and `betaLimitTotal`
   give the answer on every input. Proven on the extraction of program tree d8a4d29f (the two
   readers call only the translator's library, `TryFrom<u128> for u64`, for another function).

142. **The episode reader on every input (`Interface/EpisodeReadTotal.lean`).** `read_array` stops
   with an overflow when `offset + 32` is above `usize::MAX` (`Stops`, `readArrayTotal`). Proven on
   the extraction of program tree d8a4d29f (no hand body in the closure).

143. **The matcher byte writers on every input (`Interface/MatcherPutTotal.lean`).** `putTotal`
   gives `put` on every input: an overflow when `offset + value.len` is above `usize::MAX`, the
   range index stop (`panic`) when that end is past the output, otherwise the output with the
   value's bytes at the offset and every other byte kept. `PutStops` states the two stops;
   `NumOutcome` and `WritersTotal` state the six fixed-width writers, whose bytes are the
   little-endian bytes of the value (the two's complement bits for `i32` and `i64`). Proven on the
   extraction of program tree 8f7606dd: the seven functions call only the translator's library
   (range index, `copy_from_slice`, `to_le_bytes`); the hand bodies of the private overlay in the
   closure serve other functions of those instances. The release profile checks integer overflow
   (`overflow-checks = true`), so the translation's overflow stop is the Rust panic.

144. **`validate_lifecycle` on every input (`Shared/Spec/TerminalProofTotal.lean`,
   `Shared/Interface/TerminalProofTotal.lean`).** `lifecycleStop` is the first read past the end of
   its slice in the order of the Rust's `||` chain, each read made only when every earlier test
   passed (`arrayOutOfBounds` for a byte, `panic` for the range `runtime[360..362]`), and
   `validateLifecycleTotal` that stop or else `validateLifecycle`; it equals `validateLifecycle`
   with at least 10, 364 and 227 bytes (`validateLifecycleTotal_of_le`), and
   `validate_lifecycle_of_total` recovers the statement inside the premise. Proven on the extraction
   of colada-shared at edba36ea. Hand body: the comparison `runtime[360..362] != [6, 3]` uses the
   extraction's supplied body of Rust core `PartialEq<[U; N]> for [T]`, as the existing statement
   already does.

145. **The interface of the premium with the closure (`Interface/CrowdPremiumClosure.lean`).** A
   model is a model of `Interface.CrowdPremium` with a closure type, its `FnOnce` instance, the
   closure built from its captures (`increase`, `buy`, `notional`, `point`, `read`) and the value it
   assigns to `merged_entry`. `Refines` states `Interface.CrowdPremium.Refines` of the premium, that
   the closure returns on every capture and every base and reads as
   `Spec.CrowdPremiumClosure.ownAfter` (its answer, or its error's code), and that the value
   assigned is `Spec.CrowdPremiumClosure.mergedAfter`. The instance takes the premium's extraction
   in the private overlay with its instance and the hand model of section 4, item 7.

146. **The closure's specification (`Spec/CrowdPremiumClosure.lean`).** `ownAfter` follows the Rust:
   for an Open, `own + floor(notional × 2^64 / point)`, refused with 29 (`InvalidOraclePrice`) at a
   point of 0 and with 12 (`Overflow`) at `2^128` or more; for an Increase, `InvalidAccountData`
   when the read fails, then 12 when `|size| + notional` leaves `u64`, the refusal of
   `increase_entry_price`, `InvalidAccountData` at an entry price of 0, 13 (`Underflow`) when the
   source position's base exceeds the own side's base, 29 at a merged price of 0 and 12 at `2^128`
   or more (`ownAfter_open`, `ownAfter_increase`, `ownAfter_error`). `mergedAfter` is
   `increase_entry_price`'s answer for an Increase and 0 for an Open. The translated closure of
   section 4, item 7 answers `ownAfter` and carries back `mergedAfter` from a `merged_entry` of 0 on
   every capture and every base: a fresh Open returns (witness and control
   `call_once_open_witness`); for an Increase whose position account is present
   (`map.position.unwrap`), the two translated reads return and give `none` exactly when the account
   holds fewer than 176 bytes (`read_i64_iff`, `read_u64_iff`, `readPair_none_iff`), and the closure
   answers with the pair they read (`call_once_increase_account`). Loaded together (section 4, item
   7), the hand model and the translation return on every capture and every base, their answers read
   the same and the values they leave in `merged_entry` are equal, the hand model given the pair the
   translated reads return.

147. **The premium with the closure (`Headline/CrowdPremiumClosure.lean`,
   `Headline/CrowdPremiumBooked.lean`).** On any model with `Refines` of item 145, and on the
   extraction through the private overlay: `crowd_premium_quote_e6` returns on every input and reads
   as `Spec.CrowdPremium.premium` with `ownAfter` (`premium_closure`); off the exempt paths and the
   early returns its base is the booked base and its premium `floor(z1² / D) − floor(z0² / D)` there
   (`extracted_open_booked`, `extracted_increase_booked`). On any model of `Interface.CrowdPremium`
   and for every closure, each premium function is one statement, the bind over the closure's call
   (`premium_bind`, `premium_at_bind`), so the conditional fields of
   `Interface.CrowdPremium.Refines` are not needed for these rows.

148. **The early returns and the flag.** `early_certified`: below a field of 10,000 an early
   return happens only with `certified`. `ownAfter_certified_bound`: on a fresh Open and on the
   Increase of a buy, the base the closure adds is worth at most `notional` at the point (one atom
   of rounding included). `early_sound_certified`: with `certified = !increase || buy`, the flag
   the wrapper passes (:3408, read from the source), an early return answers what the full
   computation would. On the specifications.

149. **Where the premium goes (`Headline/CrowdPremiumConservation.lean`).** `Moves C`: between two
   accepted fee calls whose pool costs differ by `C`, the protocol and creator atoms are the same,
   the quote charged grows by `C`, the debit by at least 0 and at most `d(C)` atoms, the backing by
   the same atoms as the debit, the bucket's free atoms decrease by them, and nothing else changes.
   Stated for `poolFee`, `openWithFee` and `increaseWithFee` and on any model with
   `Interface.OpenFee.Refines`; on the extraction through the fee instance of section 5 (the item on
   the Open fee), extracted from the program source f1d121a7, in the private overlay. The text at
   5b65de6c
   of `candidate_open_pool_fee`, its two callers, their engine callees and the structures they read
   is byte-identical to f1d121a7's (sha256 per item); the translator was not run on the release text
   for them. The repository file is loaded there through a copy that differs by one import, because
   the fee instance is built on copies of the fee modules that cannot be imported next to the
   repository's.

150. **The live liability candidate (`Headline/CrowdPremiumChain.lean`).** `Agrees q s`: the
   premium's solvency reading `q` and the live liability's `s` have the same side aggregates, gross
   floor base and empty-book test. Hypothesis of `premium_open_chain` and `premium_increase_chain`:
   every side aggregate's long floor base is at most the gross floor base, an invariant of the
   account not proven here. The wrapper's own comparison (:3298-3307) is read from the source. On
   the specifications; on any model with `Interface.LiveLiability.Refines`, for the candidate the
   model's function returns (`premium_open_chain_answer`, `premium_increase_chain_answer`, through
   `openLive_same`, `resize_same`: a candidate is returned only for an account and positions of the
   same market); on the extraction of the two candidates at 5b65de6c through the live liability's
   instance at that commit, the premium being its specification there (the premium's extraction and
   the live liability's declare the same root instance and are not loaded together).

151. **The position (`Headline/CrowdPremiumPosition.lean`).** `increaseAt_merged` on the
   specification; `increase_at_merged_answer` on any model with `Interface.IncreaseAt.RefinesExact`;
   the private overlay on the extraction of `increase_entry_price` and
   `candidate_increase_position_at` at 5b65de6c through its instance : with the merged entry price
   the extracted `increase_entry_price` returns on the position's absolute size and entry price, the
   absolute added size, their sum, the price and the side, the call answers `increaseAt` at 0, as
   the call at 0 does (the same refusal code, or candidates with the same written fields and the
   position's other fields). That the execution price is the point price the closure used, and that
   the closure read the position it increases, are read from the wrapper's source.

152. **Axiom check.** Five axiom listings of the private overlay, one per environment (the
   premium's, the fee extraction's, the increase extraction's, the wrapper translation's loaded
   with the premium's, and the live liability's), print the axioms of 203 theorem entries, 183
   distinct: every theorem of the ten repository files and of the overlay
   modules `Clo`, `Inst`, `Rows`, `Free`, `Fee`, `Pos`, `OCP/Clo`, `OCP/Hand`, `Live`. All rest on
   `propext`, `Classical.choice` and `Quot.sound` or a subset of them; no other axiom, no `sorryAx`.
   No `sorry`, `admit`, declared axiom, `native_decide` or `implemented_by` in these files.

153. **The every-input statements of `oracle/evidence.rs`** (`Interface/OracleEvidenceTotal.lean`)
     are
   proven on the extraction of `oracle/evidence.rs` from the program tree 88c321dd, whose
   `oracle/evidence.rs` is the file of 5b65de6c byte for byte. The proofs add no hand model: the
   failures outside the domains are read from the translator's library definitions (checked
   `usize` addition and multiplication, slice and array element reads, slice range indexing). They
   compose the proofs inside the domains, which reach the hand-written bodies of that extraction
   (reader combinators, `Option` and slice comparisons, `u64::checked_shl`, `u64::count_ones`),
   the ones listed for `oracle::evidence` in section 4; these marks of the rows are unchanged.
   `layout` and `classic_live_depth` are proven on a second copy of the same extraction, whose error
   code and geometry reading have the same bodies as the first copy's (proven equal function by
   function). No hypothesis, no opaque function.

154. **`Stop` and `usize`.** A `Stop` of `Spec/OracleEvidenceTotal.lean` names the translator's
     failure
   (`index`: `arrayOutOfBounds`, `range`: `panic`, `overflow`: `integerOverflow`); the instance
   reads
   `usize::MAX` as the extraction's `Usize.max` (the 64-bit target, `2^64 − 1`).

155. **The readers of `oracle/liveness.rs`** (`Interface/LivenessTotal.lean`) are proven on the
   extractions of 8f7606dd (`u16_at`, `u64_at`, `i64_at`; `u128_at`, `zero`), whose text of these
   functions is the text at 5b65de6c. `zero` reaches the hand model of `Iterator::all` of that
   extraction (section 3), unchanged.

156. **The callers of `validate_degraded` and `carried_shape`.** The statement that `classify` uses
   `validate_degraded` only on slices of 512 bytes is proven on the extraction of d8a4d29f, whose
   text from `carried_shape` to `classify` is the text at 5b65de6c; it reaches the hand models of
   that extraction listed for `oracle::liveness` (`Result::unwrap_or_else`, `[T] == [U; N]`,
   `RangeInclusive::contains`, the array iterator, `Iterator::all`). The statement for
   `carried_shape` uses a copy of the extracted text of `validate_degraded` in which the call
   `carried_shape s` is a parameter, proven equal to the extracted function by `rfl`. "Only caller"
   is read in the source of 5b65de6c: over every `.rs` file of the program, `validate_degraded(`
   appears once outside its definition (`liveness.rs:174`) and `carried_shape(` once
   (`liveness.rs:154`); both are private functions of `oracle::liveness`.

157. **How a function stops, and how an extraction is read against it (`Spec/Stop.lean`,
   `Interface/Stop.lean`).** `RealSpec.Stop` names three ways a function of the engine stops
   without returning: `integerOverflow` (a checked arithmetic operation outside its type),
   `arrayOutOfBounds` (an element index at or past the end of a slice or an array) and `panic` (a
   range index outside a slice). `Interface.Outcome f x s` reads the extracted result `x` against
   a total answer `s`: when `s` is a value `v`, `x` returns a value that `f` reads as `v`; when `s`
   is a stop, `x` fails with the translation's error of the same name. That the translation fails
   this way at these operations is proven, not assumed: the private overlay states it from the
   bodies of the translator's library (checked addition, multiplication and subtraction of every
   scalar type; element reads and writes of slices and arrays; range indices of slices), and each
   statement below is proven on the extracted body. The total specifications take the largest
   `usize` as a parameter `usizeMax`; the statements on the extractions instantiate it with the
   translation's `Usize.max`, whose width the translation leaves to the platform (32 or 64 bits):
   they hold for both.

158. **The composite functions on every input (`Spec/OracleCompositeTotal.lean`,
   `Interface/OracleCompositeTotal.lean`).** `rowTotal`, `ringAtTotal`, `readAtTotal`,
   `membershipLenTotal` and `factsTotal` answer the stop outside the premises of the existing
   specification and agree with it inside (`…Total_of_…`, `…Total_stop`). `Stops` states
   `Layout::row`, `Layout::ring_at`, `membership_len`, `a32`, `u16a`, `u64a`, `u128a` and `facts`
   outside the premises of `Interface.OracleComposite.Refines`: the overflow where an offset passes
   `usize::MAX` (the readers add `at + n` before they read), the index failure where a read passes
   the end. Each `…_total` theorem joins `Stops` and `Refines` into one statement for every input.
   `Stops` is proven on the extraction of `oracle::composite` from the program candidate 88c321dd,
   whose `oracle/composite.rs` has the git blob of 5b65de6c (b27358e1), and the `…_total`
   theorems are instantiated with that extraction's instance of `Refines` (in the private overlay).
   The supplied bodies of Rust core functions of that extraction
   (`FunsExternal.lean`) are used as they are; their equality to the shared models of section 3 is
   not proven here. Witnesses `membershipLenTotal_empty` (the existing specification answers 4 on
   the empty descriptor, the total one the index stop), `membershipLenTotal_zeros`,
   `factsTotal_empty`.

159. **The frontier readers and checks on every input (`Spec/OracleFrontierTotal.lean`,
   `Interface/OracleFrontierTotal.lean`, `Spec/OracleFrontierWitnessTotal.lean`,
   `Interface/OracleFrontierWitnessTotal.lean`).** `u16Total`, `u32Total`, `u64Total`,
   `validateF1Total`, `validateO1Total` and `validateWitnessTotal` answer, below the lengths of
   the existing specification, what the Rust does: the first read past the end stops it (an
   element index with `arrayOutOfBounds`, a range `&d[a..b]` with `panic`, the addition `a + 8` of
   `u64a` above `usize::MAX` with `integerOverflow`), unless a rule checked before that read
   refuses; inside, the existing specification (`…Total_of_le`). For `validate_witness` the
   premise is on the snapshot (302 bytes): the three checks of the witness come first, then the
   revision read `s[96..104]`, the revision and index checks, and the index read `s[294..302]`.
   `Stops` states `u16a`, `u32a`, `u64a`, `validate_f1` and `validate_o1` on the other inputs and
   `WitnessStops` states `validate_witness`; each `…_total` theorem joins them to
   `Interface.OracleFrontier.Refines`. Proven on the extraction of `oracle::frontier` from
   88c321dd, whose `oracle/frontier.rs` has the git blob of 5b65de6c (2011d968), with that
   extraction's instance of `Refines` (in the private overlay). Its supplied bodies
   (`FunsExternal.lean`, among
   them the equality of a slice with an array and `slice::Iter::all`) are used as they are.
   Witnesses `u16Total_empty`, `validateF1Total_empty` (the existing specification answers
   `count` on the empty snapshot through its default zero reads, the total one the index stop at
   byte 187), `validateF1Total_zeros200`, `validateO1Total_empty`, `validateWitnessTotal_empty`
   (on the empty snapshot the existing specification answers `witness-index`, the total one the
   range stop of the revision read), `validateWitnessTotal_zeros200`,
   `validateWitnessTotal_header`, `validateWitnessTotal_zeros302`.

160. **`zero` and `canonical_ticker` on every input (`Interface/OracleAdmitTotal.lean`).**
   `zeroTotal` stops with `integerOverflow` when `offset + len` is above `usize::MAX`;
   `tickerOkTotal` is `tickerOk` from 325 bytes on and, below, the outcome of the code's reads in
   order (`panic` at `data[12..16]` under 16 bytes, `false` for the kinds other than 1, for kind 1
   `arrayOutOfBounds` at `data[313]` up to 313 bytes, then `panic` at the first range past the end
   or `false`). `Stops` states the two functions there; each `…_total` theorem joins it to
   `Interface.OracleAdmit.Refines`. Proven on the extraction of `oracle::admission` of 8f7606dd,
   census status "same" (`oracle/admission.rs` has the blob 1e12cfd2 at 88c321dd and 5b65de6c),
   with that extraction's instance (in the private overlay). Its supplied bodies
   (`FunsExternal.lean`) are used as they are. Witnesses `zeroTotal_overflow`,
   `tickerOkTotal_empty`.

161. **`U256::bit` on every index (`Interface/U256Total.lean`).** `Interface.U256.Refines` states
   `bit` below 256 and that it fails from 256 on; `Stops` names the failure, `arrayOutOfBounds`
   at the read of the limb `i / 64`, and `bit_total` joins the two against `bitTotal`. Proven on
   the extraction of `num::u256` of 8f7606dd, census status "same", with that extraction's instance
   (in the private overlay); no supplied body is reached. Witnesses
   `bitTotal_255`, `bitTotal_256`.

162. **The ring plan writer and the bucket appliers on every plan
   (`Interface/RingPlanTotal.lean`, `Interface/RingDecreaseTotal.lean`).** `RingStops` states
   `apply_trader_ring_plan`, and `BucketStops` the ring applier of the bucket steps, on the plans
   outside `Fits` (enabled, with an issue index of 50 or more): `arrayOutOfBounds` at the write of
   the issue cell. The `…_total` theorems state `apply_trader_ring_plan`,
   `apply_live_close_full_bucket_plan`, `apply_live_decrease_bucket_plan`
   (`accounting/close.rs:554`)
   and `apply_terminal_finalize_bucket_plan_vnext` on every input; `decrease_total` adds to
   `BucketStops` the refusal of `Refines` (`InvalidArgument`, `2^32`, when
   `RealSpec.CloseExit.remaining` refuses the decrease, whatever the plans) and the answer of
   `Headline.BucketRing.decrease_answer` inside `Fits`. Proven on the extractions of section 5,
   items 52 and 55 (in the private overlay, on the instances of those items),
   against copies of `Interface/RingPlanTotal.lean` and `Interface/RingDecreaseTotal.lean` that
   differ only in their imports: the instances of those items
   are stated on the overlay's copies of `Interface/RingClaim.lean`, `Interface/BucketRing.lean`
   and `Headline/BucketRing.lean`, which differ from the repository's files only in the module
   prefix of their imports, and a module cannot import a file and its copy. The
   repository files themselves are built and checked separately. The supplied bodies of the
   extraction it builds on (`FunsExternal.lean`)
   are used as they are; its module also declares one opaque constant, the default of
   `rposition`, which the appliers do not reference. Witnesses `applyPlanTotal_index50`,
   `decrease_total_witness`.

163. **`crowd_premium_quote_e6_at` on every credit shift and width divisor
   (`Spec/CrowdPremiumTotal.lean`, `Interface/CrowdPremiumTotal.lean`).** The function is stated
   by `Interface.CrowdPremium.Refines` for a shift below 128 and a nonzero divisor.
   `Spec.CrowdPremiumTotal.Stop` has the two ways it stops, `integerOverflow` and
   `divisionByZero` (`RealSpec.Stop` has no division), with its own `Outcome`. `premiumAtTotal`
   answers the overflow of `other >> shift` where a shift of 128 or more is evaluated (the zero
   certificate's test, reached when `certified` and the notional is below the floor, and the other
   side's count of a side in profit: `shiftStops`), the division by zero at `u64::MAX / divisor`
   where the width is computed (`afterTotal`), and `premiumAt`'s answer elsewhere
   (`premiumAtTotal_of_lt`; `premiumAtTotal_shift`: without those two evaluations the answer does
   not depend on the shift). `Stops` states the function outside the domain; `premium_at_total`
   joins it to `Refines`. As in `Refines`, `c` is the closure's answer at the own side's base,
   required only when the call is reached. Proven on the crowd premium extraction of the program
   text 5b65de6c (engine tree 35112c97; in the private overlay, on the instance of section 5, item
   104); its supplied
   bodies (`FunsExternal.lean`: the comparison of tuples, `TryFrom<u128> for u64`, the equality of
   `Ordering`) are used as they are. The one caller, `crowd_premium_quote_e6`, makes the call
   with the shipped shift 0 and divisor 2, inside the domain (proven in the private overlay).
   Witnesses `shipped_in_domain`,
   `premiumAtTotal_shift128` and `premiumAtTotal_divisor0` with their negative controls
   `premiumAtTotal_shift128_ne` and `premiumAtTotal_divisor0_ne` (`premiumAt` answers a value
   there), `premiumAtTotal_shift_witness`.

   The premise `high < divisor` of `div_wide_digit` is kept: its one caller, `div_wide`, does not
   call it when `high` is 0, stops with `divisionByZero` before the call when the divisor is 0,
   and otherwise calls it on `high % divisor` (proven in the private overlay).
   Witness `div_wide_digit_witness`.

   `#print axioms`, read from the kernel's environment, on every declaration of the modules added
   for items 157 to 163 and of their proofs in the private overlay (160 theorems): `propext`,
   `Classical.choice` and
   `Quot.sound` only.

### 6. Not covered

- The wrapper and matcher programs, account decoding by the programs, signer checks and CPI.
- The SBF compilation (rustc, LLVM) and the Solana runtime.
- The engine functions that are not extracted or not proven (`COVERAGE.md`).
- Whether a specification is the right rule. The specifications were written from the Rust and its
  documentation comments; a specification that copies a mistake of the code is still proven equal
  to it.
- The specifications of `effective_total_spread_bps`, `inventory_widening_bps` and
  `concentration_caps_admissible` (`Spec/Quote.lean`, `Spec/Policy.lean`), which exist at 8f7606dd
  and not at c28dc4d3 and after. The 8 other functions whose source at c28dc4d3 differs from
  8f7606dd are proven at 006d4f53, on an extraction that is the same at d8a4d29f.
- The bytes the two `cross` account encoders return (section 4).
- At d8a4d29f, in `accounting::{close, liquidation, terminal, solvency, position}` (77 functions:
  the 75 of 65ad1449, each extracted alone with `--start-from`, and the two new functions of
  `solvency`, extracted together): 5 functions that Aeneas refuses (`plan_live_close_full`,
  `plan_live_close`, `plan_live_decrease`, `plan_terminal_collect_vnext`,
  `plan_terminal_finalize_vnext`), none for which Aeneas passes the 2.5 GB cap any more (the 12 of
  the census translate one at a time with `-sequential` and opaque encoders, item 36), and none
  translated but not proven. 72 are proven. At the program source f1d121a7 the five translate, in
  the forms the program holds there, and are proven (section 5, items 93 to 98).
- The four `num::u256` limb loops as the program writes them, over `iter_mut().enumerate()`: the
  statements of `Interface/U256Ops.lean`, `Interface/LiveLiability.lean`,
  `Interface/ConvertWide.lean` and `Interface/ConvertCallers.lean` are proven on their form over
  `0..4` (section 4, item 6). At the program source f1d121a7 the program itself holds these loops in
  that form (section 5, item 93).
- The two loops of `checked_bucket_claim_total` and `apply_trader_ring_plan` as the program writes
  them: their theorems (section 5, items 52 and 55) are about the form of section 4, item 7.
  `checked_secure_fill`, opaque in the extraction of `degraded_close_price` at 65ad1449, is proven
  at d8a4d29f (section 5, item 48). At the program source f1d121a7 the program itself holds these
  loops in that form (section 5, item 93).
- The answers of the opaque functions of section 5, item 49: the account encoders (assumed to return
  where stated there). The solvency encoder in the funding accrual, in the observation-only terminal
  entry and in the joint-observation acceptance is composed with the proof of it (section 5, items
  57 to 59).
- The program's wrapper code around the net test: `Spec/WrapperNetGate.lean` is a hand
  specification of its net test (the floor read, the skip and the two calls), not a proof about
  that code.
- In `colada-shared` (section 7): every function other than `hashes::feed_policy_hash`,
  `terminal_proof::validate_lifecycle`, `retirement_proof::flat` and its helper
  `retirement_proof::zero`.

- The ring plans that the bucket appliers receive: they come from the five planners that Aeneas
  refuses, and the statements of `Interface/BucketRing.lean` (section 5, item 55) take them as
  given; a plan whose issue index is outside the ring makes the applier stop at the write of the
  issue cell (section 5, item 162, for the four appliers). At f1d121a7 the five
  planners are proven and make their ring plans with `plan_trader_ring` (item 52); a planner and the
  appliers are not stated together.

- The statements of `Interface/ExpireRewards.lean`, `Interface/SettlerExpiry.lean`,
  `Interface/Incident.lean` and `Interface/BucketApply.lean` as written there still take the
  answers of the margin encoder, of `atoms_debit_ceil_wide` and of the ring applier as hypotheses;
  `Interface/ExpireExact.lean`, `Interface/MarginEncoder.lean` and `Interface/BucketRing.lean`
  restate them without (section 5, items 53 to 55).

- That the forms of section 4, item 9 answer what the bodies of
  `MarketSolvencyVNext::validate_intrinsic`, `PositionVNext::validate_intrinsic` and
  `MarketSolvencyVNext::decode` answer: read, and tested on 10 million inputs per body with no
  difference, not proven. The extraction of the program does not translate these three bodies (the
  2.5 GB cap); the program is unchanged.


- `layout` of `oracle::evidence` on more than 10 rows in all, and `classic_live_depth` on an
  account whose bytes 649 and 650 add up to more than 10: `Interface/OracleEvidence.lean` states
  nothing there.

- `route::activation_depth_quote_e6` as the program writes it: its statements
  (`Interface/RouteActivation.lean`) are proven on a form of section 4, whose equality with the
  source is argued, not proven.

- The statements of `Interface/OracleFeedDepth.lean` hold for every answer of
  `classic_live_depth` and say nothing on an input where it does not return; the statements on
  every account are those of section 5 (new item). The supplied bodies of Rust core functions of
  the extraction they use (equality of arrays and slices, `u64::checked_shl`, `u128::pow`,
  `RangeInclusive::contains`, `Option::and_then`, `Option::ok_or_else`, `Result::is_err`,
  `Result::ok`) are taken as they are; their equality to the shared models of section 3 is not
  composed in these statements.
- `Headline.OracleFeedDepth.feed_depth_short` takes an answer `Ok` of `classic_live_depth` on data
  of at most 650 bytes; the program's function fails on such data, so the theorem states nothing
  about the program.
- `Headline.OracleFeedDepth.feed_depth_config_missing` and
  `Headline.OracleFeedDepth.feed_depth_lower_missing` take an answer `Ok` of `classic_live_depth`
  with a configuration, or with the snapshot flag a lower bound, outside the data; for the program
  an answer `Ok` puts both inside the data
  (`Headline.OracleFeedDepthDomain.config_inside_of_answer`,
  `Headline.OracleFeedDepthDomain.lower_inside_of_answer`), so the two theorems state nothing
  about the program.
- The loop of the ring reader `read_u64_array` over `iter_mut().enumerate()` at d8a4d29f only:
  at 5b65de6c the loop is translated and the hand model of section 4 (item 18) is proven equal
  to it on every input.

- The answer of `PositionVNext::encode` in the decrease at f1d121a7: on the extraction
  in the private overlay opaque, and assumed to return on the resized position (section 5, item 96);
  on the extraction with the encoder translated, stated, with `validate_intrinsic` the model of
  section 4, item 8 (section 5, item 101).

- The wrapper's binding tests of the bucket and of the position before
  `plan_terminal_finalize_vnext` (`terminal_finalize_plan_from_accounts`, colada-wrapper
  `instructions/collateral_vnext.rs`), and the wrapper's arguments of the five planners (vault
  atoms, prices, funding index, decimals, issue slot, expected nonce, closed pool, the candidate
  of `plan_live_close`): the statements hold for every value of them.

- The forms of the five planners at f1d121a7 against their bodies at d8a4d29f: the
  program repository's tests, not a proof (section 5, item 93).

- The form of `plan_live_close` with the override `match` inline: proven equal to
  the program's form at f1d121a7 on a copy of the source with that one edit (section 5, item
  100); the program does not hold it there.

- `crowd_premium_quote_e6_at` at a shift of 128 or more or a zero divisor (its shift
  `>>` and its division by the divisor can panic there): not stated. `crowd_premium_quote_e6`
  passes the constants 0 and 2, so the entry point is stated on every input (section 5, items 104
  and 108).

- `div_wide_digit` with `high` at least the divisor: not stated; `div_wide` never
  calls it so (section 5, item 103).

- The program's closure `own_after` is stated on a hand-written model (section 4, item 28); its
  translation, with eight declarations given definitions, is proven equal to that model on every
  input but is not passed to the premium's extraction. The flag `certified = !increase || buy` is
  read from the wrapper's source. The engine's statements hold for every closure and every flag
  (section 5, items 105, 147, 148).

- Read from the wrapper's source, not stated: that it passes `S + C` as the pool cost
  and refuses past `u64` (:3601-3603), refuses an order fill with a premium (:3598-3600), passes
  the premium to the session authorization (:2585), checks the backing without the premium
  (:3337-3345), and uses the point price as the execution price when no secure step applies
  (:3253-3278, :4152-4160). That no instruction pays the premium out is a statement on the whole
  program, not made (section 5, item 149).

- The account invariant `long floor base ≤ gross floor base` is a hypothesis of the
  chaining with the live liability (section 5, item 150).

- The previous rule's acceptance of an Open is taken as the inequality
  `A1 × p × 10,000 ≤ B × h × 2^64`, read from that rule's text (`premium_accepted_free`).

- Telescoping is stated over landed calls chained at a fixed width `D` (each starts at
  the excess the previous one ended at): the chaining is its premise; that the program's successive
  Opens meet it is not stated. SPEC §4.3 items 1 to 5 (one debit, conservation, the position and
  solvency candidate unchanged by the premium, no path paying it out) and SPEC §1.3 ("accepted
  today = free", against the frozen rule) are not stated here.
- The headline theorem `exact` of `Headline/PointValueCmp.lean` states the returned comparison only;
  no statement about the intermediate limbs or carries is made (the docstring says so since commit
  32e1dbc).
- For seven of the 30 helpers of `state/` at 5b65de6c (section 5, item 122), the Rust `core`
  functions in their chains are trusted as far as the shared models of `Shared/RustCore` are (what
  those models leave open is stated with them).
- The readings of the extracted records used by the helper and decoder statements (section 5,
  items 119 and 120) are definitions; that they read each field at its place is checked by
  inspection and, for the decoders, by injectivity, not against a second independent reading.
- The Aeneas library's own definitions of Rust `core` items that these chains reach (slice
  indexing, `from_le_bytes`, array equality, `?` on `Result`, `Default` and `PartialEq` for
  scalars) are part of the translator's library (section 2).
- That inlining the promoted constant of route.rs:39 keeps the
  meaning of the program (section 2, the option
  `--inline-anon-consts`) is read from the Rust: the value is the same constant, and its
  one use is a borrow inside the function; no proof relates the two forms of the LLBC.
- The answer of `accounting::solvency::div_wide_digit` (`accounting/solvency.rs:869` at 5b65de6c)
  when `high` is at least a nonzero divisor: its one caller, `div_wide`, never calls it there
  (section 5, item 163).

### 7. colada-shared

Every theorem about a function of `colada-shared` (`Shared/`, `modules/shared.txt`) is proven on a
model extracted automatically from the Rust by an unverified translator (Charon and Aeneas, nightly
2026-11-25), at the program candidate edba36ea, one extraction per function (`--start-from`).
Library functions without an Aeneas model are modelled by hand from the Rust documentation:
`<[T] as PartialEq<[U; N]>>::eq` and `ne`, called by `terminal_proof::validate_lifecycle` and
`retirement_proof::flat`, and `Iterator::all` on `slice::Iter`, called by `retirement_proof::zero`,
with the models of the engine's state codec word for word; the default method `Iterator::all`,
called by `flat` on `(392..584).step_by(24)`, from its documentation. `step_by` on a `usize` range
is the Aeneas library's model, with its specifications. `solana_sha256_hasher::hashv`,
`solana_hash::Hash::to_bytes` and the type `solana_hash::Hash` are
opaque: the theorems hold whatever they return, except `binds`, whose hypothesis on them is false
for SHA-256 (item 1). No theorem is about the compiled program.

Choices in the `Shared/Interface/` statements:

1. `Shared/Interface/Hashes.lean`: `feed_policy_hash` returns `to_bytes` of `hashv` on six parts
   whose bytes are stated, in order, whatever the opaque `hashv` and `to_bytes` return: the row is
   under a stated hypothesis on the digest, which is opaque. `Shared/Headline/HashesPreimage.lean`
   states, with no hypothesis on the digest: parts with the same concatenated bytes, computed with
   generations of the same length, come from the same five inputs (`inputs_eq_of_preimage_eq`);
   two equal results come from the same five inputs, or the digest gives the same 32 bytes for two
   different concatenated parts (`inputs_eq_or_collision`). The length premise is needed: a
   generation byte moved into the configuration gives the same preimage
   (`preimage_eq_of_generation_split`). `binds` (`Shared/Headline/Hashes.lean`) takes one
   hypothesis on the digest: two digests with the same bytes come from parts with the same
   concatenated bytes. That hypothesis is false for any digest of 32 bytes that returns on every
   input, as SHA-256 does: there are more parts than arrays of 32 bytes
   (`not_injective_of_total`, by counting the 256^33 single parts of 33 bytes). `binds` is a
   statement about an injective model; it states nothing about the program and is not counted among
   the theorems that hold with no hypothesis. `#print axioms` on the 15 declarations: `propext`,
   `Classical.choice` and `Quot.sound` only.

2. `Shared/Interface/TerminalProof.lean`: `validate_lifecycle` equals its specification on data of
   at least 10 market bytes, 364 runtime bytes and 227 view bytes. On shorter data the Rust indexes
   out of range and panics; there the statement says that an `Ok` answer means the test passed. A
   `ProgramError` is read as the `u64` code of `From<ProgramError> for u64`
   (solana-program-error 3.0.1): `Custom(n)` as `n`.
3. `Shared/Interface/RetirementProof.lean`: `flat` and `zero` equal their specifications on any
   data, with no domain: `zero` reads with `get`, and `flat` reads by index after its length tests.
   `Shared/Props/RetirementProof.lean` says what the specifications state about the bytes.
