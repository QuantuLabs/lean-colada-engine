# Lean Colada Engine

**The per-row classification of the census is being read again.** At the release commit 5b65de6c
(engine tree 35112c97) the engine has 543 functions. The earlier counting counts 470 of them as
proven (section "At the release commit 5b65de6c (engine tree 35112c97): the engine census"). A
stricter rule applies since 1/12: a row is plain only when one cited theorem is about the function's
own extracted definition, holds for every input (or for a stated domain whose callers are proven to
respect it), gives both the returned value and the failure, takes no premise on the answer of
another function, has no body written by hand in its chain, and has hypotheses that hold for at
least one input. Under that rule, 44 of the 470 are confirmed so far; the others are being read
again, and each will move to the column its theorem supports: under a stated hypothesis, on a
hand-written model, on bodies written by hand for functions of Rust's core library ("core models"),
for a stated domain, or one way only.

Lean 4 theorems about the Rust crate `colada-engine` (directory `programs/engine` of the Colada
program repository) at the program candidate d8a4d29f (`d8a4d29f9e1f19c6e69d090b26b43cedf4dc05a2`).
The theorems were written at earlier sources of the same crate: commit 8f7606dd
(`8f7606dda0e255b804a37aa4ad0f7568ea43128b`), the candidate c28dc4d3
(`c28dc4d3f8e3b15e4e35db6fd1820a27d345cb2a`, the open cost and the pool fee charged on an Open),
and the program candidates 006d4f53 (`006d4f533b453f9d9acf7658219fcfd88329e598`), 3131d3ec
(`3131d3eccedf21fedf23729532f6ce15a8d29587`) and 65ad1449
(`65ad1449864cc1b7dcab14495c34314134577219`). At 65ad1449, and again at d8a4d29f, every extraction
was taken again and compared with the one its theorems are about; at d8a4d29f, every theorem about
an extracted function is about its extraction there, or about an extraction whose code is the same.
The sections "At the program candidate 65ad1449" and "At the program candidate d8a4d29f" say what
was checked there, and which functions are proven and stated there; the sections on 006d4f53 and
3131d3ec say what changed at those sources.

The directory `Shared/` holds the same layers for three functions of the Rust crate `colada-shared`
(directory `programs/shared`) at the program candidate edba36ea
(`edba36ea65316b7f8f934ab976bb977a4e824379`): section "colada-shared at the program candidate
edba36ea".

The engine's rounding is proven on a model extracted automatically from the Rust by an unverified
translator (Charon and Aeneas, nightly 2026-11-25). For each counted function, a theorem relates the
extracted function to a hand-written specification; the census says row by row whether that theorem
holds for every input or for a stated domain, under a stated hypothesis, on a hand-written model of
a body, or one way only. The properties are proven on the specifications and carry over to the
extracted functions through these statements: the overlay checks the Lean translation against the
stated contract.

## Layout

| Directory | Contents |
|---|---|
| `Spec/`, `ColadaEngine/Spec/` | Hand-written specifications of the engine's functions, in plain Lean (`Nat`, `Int`, `Bool`, `Except`). |
| `Props/`, `ColadaEngine/Proofs/` | Properties proven on the specifications. |
| `Interface/` | For each island, a structure `Model` that lists the extracted functions with the signatures Aeneas gives them, and a `Prop` structure `Refines` whose fields state what each function returns. No extracted body. |
| `Headline/` | The headline theorems. Each one takes `Refines m` as a hypothesis and states a property of the functions of `m`. |
| `Shared/Spec/`, `Shared/Props/`, `Shared/Interface/`, `Shared/Headline/` | The same layers for `colada-shared` at edba36ea. |
| `TRUST.md` | What the theorems rely on. |
| `Shared/RustCore/` | One model for each Rust `core` function that the extractions call and that the Aeneas library does not define (75 functions), with a theorem that characterises it for every input. `TRUST.md`, section 3, lists them. |
| `tests/rustcore/` | Results of the Rust standard library for these models (28,836 calls, `rustc` 1.98.0), the Rust programs that produce them (`gen.rs`, `gen_adt.rs`) and the Lean programs that compare them with the models (`Compare.lean`, `CompareAdt.lean`). |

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
| `oracle::route` | 20 | 19 | 18 (a) | 2 | 18 |
| `oracle::caps` | 16 | 15 | 3 | 13 | 3 |
| `oracle::admission` | 11 | 10 | 9 | 2 | 9 |
| `oracle::liveness` | 14 | 14 | 10 | 4 | 10 |
| `oracle::{stored, frontier, composite, evidence}` | 57 | 42 | 0 | 57 | 0 |
| `exposure` | 10 | 10 | 10 | 0 | 0 |
| `secure` | 6 | 6 | 4 | 2 | 0 |
| `convert` | 13 | 13 | 4 | 9 | 4 |
| `session` | 18 | 18 | 18 | 0 | 12 |
| `cross` | 8 | 8 | 8 | 0 | 8 |
| `accounting::pool` | 7 | 7 | 7 | 0 | 0 |
| `accounting::terminal` | 17 | 1 | 1 | 16 | 1 |
| `accounting::{close, liquidation, position, ring, solvency}`, `accounting` | 75 | 0 | 0 | 75 | 0 |
| `state::accounts` | 58 | 25 | 17 (b) | 41 | 16 |
| `state::orders` | 16 | 10 | 10 | 6 | 10 |
| `state::cross` | 9 | 7 | 5 | 4 | 5 |
| `state::matcher` | 25 | 18 | 18 | 7 | 18 |
| `state::feed_oi` | 3 | 3 | 2 | 1 | 0 |
| `state::{episode, reward}` | 10 | 8 | 0 | 10 | 0 |
| `num::{u256, bytes, q64}`, `error` | 20 | 19 | 12 | 8 | 12 |
| **Total** | **468** | **308** | **211** | **257** | **133** |

(a) 9 of the 18 hold whatever the two opaque functions `caps::overlap` and
`caps::sampled_floor_usdc` return. (b) 16, plus `free_user_atoms_total`, proven with
`accounting::pool`. (c) The cells of the column "Stated here" add up to 136; the total printed at
8f7606dd is 133, and the three statements that make the difference are not identified.

The column "Stated here" counts the statements made on the extraction of 8f7606dd. The sections
below give the statements made at later sources; at 65ad1449 they add the 10 `exposure`
functions, the 7 `accounting::pool` functions, the 2 proven `state::feed_oi` functions,
`free_user_atoms_total` and the 6 other `session` functions, all proven at 8f7606dd, and the 28
`quote` functions whose extraction at 006d4f53 did not change (15 of
`quote::{spread, premium, execution}`, 13 of `quote::{policy, guard}`).

The candidate c28dc4d3 adds 5 translated functions, of which 4 are proven (`open_cost_quote_e6`,
`candidate_open_pool_fee` and its 2 callers) and 4 are stated here (`open_cost_quote_e6`,
`candidate_open_pool_fee`, and its 2 callers in `Interface/PoolFeeCallers.lean`).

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
  006d4f53 are stated in `Interface/Policy.lean` and `Interface/QuoteExecution.lean` (section "At
  the program candidate 65ad1449").
- Six functions of the `pnl` island are stated here (`Interface/Pnl.lean`):
  `num::i128::div_i128_floor`, `funding::funding_pnl_for_signed_size_values`,
  `pnl::funded_signed_floor`, `pnl::funded_net_and_capped`, `pnl::price_pnl_for_quote_notional`
  and `pnl::close_owner_delta`, with headline theorems (`Headline/Pnl.lean`).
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
- Charon and Aeneas were run again at 65ad1449 with the 32 commands of the extractions that the
  proofs use, and each output was compared with the file the proofs use, after the same
  post-processing, source line numbers aside. 17 are identical. 11 differ in nothing but the
  variant 131 in `Types.lean`, with an identical `Funs.lean`: `funding`, `margin`, `exposure`,
  `session`, `error`, `accounting::pool`, the open cost and pool fee of c28dc4d3, `step_side`,
  `quote` and `pnl` at 006d4f53, and `accounting::ring` at 3131d3ec. The proofs now use the
  65ad1449 files of these 11, and they build on them.
- The Charon output of `cross` is identical apart from `ColadaError`. Aeneas on its moves passed
  the 2.5 GB memory cap (the moves together, and each move alone; the pattern given to keep the two
  encoders opaque did not match them), so at 65ad1449 the theorems on the 8 functions of `cross`
  (`Headline/Cross.lean`) were about their extraction at 8f7606dd. They are about their extraction
  at d8a4d29f since (next section).
- Seven functions on the exit paths are proven on their own extraction at 65ad1449 (16 functions
  taken with `--start-from`), and stated here (`Interface/Incentive.lean`,
  `Interface/CloseExit.lean`) with headline theorems (`Headline/Incentive.lean`,
  `Headline/CloseExit.lean`): `apply_forced_close_incentive_vnext` (liquidation and protective
  settlement), `apply_terminal_liquidation_incentive_vnext`,
  `apply_terminal_settlement_incentive_vnext`, `close_only_valuation_live_vnext`,
  `route_closed_terminal_surplus_vnext`, `decrease_remaining_allocated_atoms` and
  `degraded_close_price`. The secure fill `secure::checked_secure_fill`, which
  `degraded_close_price`
  calls, is kept opaque (its body calls the `U256` division): the statements of
  `degraded_close_price` take its answer as a hypothesis.
- The 9 other functions of that extraction, which apply a live close or a terminal collect or
  finalize plan to the margin, bucket, position and solvency accounts, are proven for every input
  and stated in `Interface/ExitApply.lean`: each returns the input account with the fields of the
  plan written, and never fails (`TRUST.md`, section 5, item 23).
- `validate_protective_settlement_timeout_vnext` (`accounting::liquidation`, liquidation.rs:138) is
  proven on its own extraction at 65ad1449 and stated in `Interface/ProtectiveTimeout.lean` against
  `Spec/ProtectiveTimeout.lean`, with headline theorems (`Headline/ProtectiveTimeout.lean`). Its
  extraction needs one new hand model, `Option::is_none_or` (`TRUST.md`, section 3).
- The 7 functions of `accounting::pool` with `free_user_atoms_total`, and the 10 functions of
  `exposure` with the two funded readers of `state::feed_oi`, proven at 8f7606dd, are stated here
  (`Interface/Pool.lean`, `Interface/Exposure.lean`), with headline theorems (`Headline/Pool.lean`,
  `Headline/Exposure.lean`).
- The 6 `session` functions proven at 8f7606dd that `Interface/Session.lean` does not state
  (`net_return_bps`, `effective_terminal_value`, `negative_pnl_abs`, `duration_is_long_lived`,
  `nonnegative`, `legit_status_code`) are stated in `Interface/SessionArith.lean`. The 28 `quote`
  functions proven again at 006d4f53 whose extraction did not change are stated in
  `Interface/Policy.lean` (the 11 admission rules of `quote::policy` and the 2 guard-order
  functions of `quote::guard`) and `Interface/QuoteExecution.lean` (the 15 others: modes,
  lifecycle, notional, funding remainder, observation span, cached close revision and resize rules
  of `quote::execution`, the two pricing constructors, the oracle deviation test, and four helpers
  of `quote::premium` and `quote::spread`). Their headline theorems are in
  `Headline/SessionArith.lean`, `Headline/Policy.lean` and `Headline/QuoteExecution.lean`.
- Taken one function at a time with `--start-from`, the five modules
  `accounting::{close, liquidation, terminal, solvency, position}` give:

  | Rust module | Functions | Translated | Refused | Above the memory cap | Proven |
  |---|---:|---:|---:|---:|---:|
  | `accounting::close` | 10 | 6 | 3 | 1 | 4 |
  | `accounting::liquidation` | 14 | 13 | 0 | 1 | 5 |
  | `accounting::terminal` | 17 | 11 | 2 | 4 | 9 |
  | `accounting::solvency` | 28 | 24 | 0 | 4 | 2 |
  | `accounting::position` | 6 | 4 | 0 | 2 | 3 |
  | **Total** | **75** | **58** | **5** | **12** | **23** |

  Proven: the 16 functions of the exit extraction above (close 4, liquidation 4, terminal 8),
  `validate_protective_settlement_timeout_vnext` (liquidation), `oracle_free_exit_timeout_reached`
  (terminal), `step_side` and `net_exposure_within_limit`
  (solvency), and `candidate_open_pool_fee` with its two callers (position). Refused (Aeneas
  reports an internal error): `plan_live_close_full`, `plan_live_close`, `plan_live_decrease`,
  `plan_terminal_collect_vnext` and `plan_terminal_finalize_vnext`.
- Taken whole, `accounting::ring` is translated at 65ad1449 with `checked_bucket_claim_total` and
  `apply_trader_ring_plan` kept opaque and the `FnOnce` rename of the post-processing (`TRUST.md`,
  section 2). No theorem uses this extraction yet.
- The two limit rules of the program's wrapper around the net test, a limit of 10,000 bps or more
  skips it and a limit of 0 is read as 1,000 bps, are a hand specification of wrapper code that is
  not extracted (`open_finalize`; `gate65` in `Spec/WrapperNetGate.lean`, `gateX65` in
  `Headline/WrapperNetGate.lean`, composed with the extracted net test).

In all, 237 functions are proven at 65ad1449: the 164 proven at 8f7606dd whose extraction did not
change, the 4 of c28dc4d3, the 49 proven again or added at 006d4f53 (`secure` 4, `quote` 38,
`pnl` 4, `step_side` and the two episode readers), the 2 of 3131d3ec, and the net test, the 16
functions of the exit extraction and the protective settlement timeout at 65ad1449. 229 of them
are proven on extractions whose code is that of 65ad1449, and the 8 functions of `cross` on their
extraction at 8f7606dd, whose Charon output at 65ad1449 is the same apart from `ColadaError`. 232
of the 237 are stated here, in `Interface/`.

### At the program candidate d8a4d29f

The engine of d8a4d29f differs from 65ad1449 in two files. `accounting/solvency.rs` adds the
constants `NET_FLOOR_DEFAULT_BPS` (500), `NET_CAP_BPS` (3,000) and `NET_SIDE_GAIN_BPS` (300), with a
compile-time check of their order, before `net_exposure_within_limit` (which moves from line 774 to
782, its body unchanged), and the functions `point_value_cmp` and `net_exposure_above_floor_allowed`
after it; `accounting/tests.rs` adds tests.

- Charon and Aeneas were run again at d8a4d29f with the commands of the 34 extractions taken at
  65ad1449, and Charon alone on `cross`. Each output is, byte for byte, the 65ad1449 output of the
  same command, apart from three source-line comments in the extraction of
  `net_exposure_within_limit`; the Charon output of `cross` is identical without source positions.
  The proofs build on the d8a4d29f files.
- `cross` was extracted again at d8a4d29f, with the two account encoders it calls
  (`CrossBucketVNext::encode`, `CrossAllocationVNext::encode`) kept opaque: Aeneas translates the 8
  functions with no refused body, at a peak of 122 MB. The 13 definitions of that extraction (the 8
  functions, three derived `Clone` and `PartialEq` implementations, and the `ColadaError`
  conversion) are, source line comments aside, those of the extraction at 8f7606dd; its
  `Types.lean` adds the variant 131. The proofs of the 8 functions build on it, and the theorems of
  `Headline/Cross.lean` are about their extraction at d8a4d29f. The two encoders are opaque
  constants: the statements hold whatever they return (`TRUST.md`, section 4).
- `accounting::solvency::point_value_cmp` (solvency.rs:822) and `net_exposure_above_floor_allowed`
  (:839) are translated, with the three constants, from their own extraction (`--start-from` on the
  two functions, the three constants and `ColadaError`), with no refused body and two hand models of
  library functions (`Ord` for arrays and `PartialEq` for `Ordering`, `TRUST.md`, section 3). Both
  are proven for every input against `Spec/NetFloorM.lean`, and stated here
  (`Interface/NetFloor.lean`), with headline theorems (`Headline/NetFloor.lean`).
- `point_value_cmp` computes `base · point · 10000` and `quote · bps · 2^64` as four 64-bit limbs
  each, from 128-bit products, and compares the limbs in order. The proof shows that no 128-bit step
  wraps, for every 128-bit base and 64-bit point, quote and bps, and that the answer is the
  comparison of the two integers.
- `net_exposure_above_floor_allowed` answers true exactly when the trade's side is within
  `NET_CAP_BPS` of the backing after the trade (the test of `net_exposure_within_limit` at 3,000
  bps)
  and the trade's own side, before the trade, is not held. A buy is held when the longs have an
  entry notional and their base is worth more at the point than that notional plus
  `NET_SIDE_GAIN_BPS` (3 %); a sell is held when the shorts have an entry notional and their base is
  worth less at the point than that notional minus 3 %. At equality the side is not held; a side
  without entry notional, and a market without side aggregates before the trade, are not held.
- The program's wrapper (`open_finalize`) now reads a stored floor of 0 as `NET_FLOOR_DEFAULT_BPS`
  (500 bps), and, when `net_exposure_within_limit` answers false at the floor, calls
  `net_exposure_above_floor_allowed` on the aggregates before the trade; the open is refused when
  both answer false. `Spec/WrapperNetGate.lean` is a hand specification of that code, which is not
  extracted, and `Headline/WrapperNetGate.lean` composes it with the two extracted functions. An
  open that `net_exposure_within_limit` accepts at the floor goes on, as at 65ad1449; at a floor of
  3,000 bps or more the test answers as at 65ad1449 on every input; an accepted open, with a stored
  floor below 10,000 bps, has its lead within the larger of the floor and 3,000 bps of the backing.
- The close rewards of `accounting::liquidation`, `candidate_accrue_close_reward_vnext`
  (liquidation.rs:23), `candidate_claim_close_reward_vnext` (:51) and
  `candidate_forfeit_close_reward_vnext` (:118), are translated from their own extraction at
  d8a4d29f (`--start-from` on the three functions and on `spend_funded_loss` and
  `apply_live_close_full_solvency_plan` of `accounting::solvency`), with no refused body and no hand
  model. The three are proven for every input against `Spec/CloseReward.lean`, and stated here
  (`Interface/CloseReward.lean`), with headline theorems (`Headline/CloseReward.lean`): a claim
  pays at most the payable claims and at most the recognized raw atoms, which are at most the
  vault, and each of the three loses exactly the payout; a forfeit leaves the payable claims and
  the recognized raw atoms as they were; no call writes a field outside the ones it is stated to
  write.
- `spend_funded_loss` (solvency.rs:530) and `apply_live_close_full_solvency_plan` (:277) of
  `accounting::solvency`, from the same extraction: the first is proven for every input against
  `Spec/SolvencyClose.lean`, the second equal to the record update its Rust writes. Both are stated
  here (`Interface/SolvencyClose.lean`), with headline theorems (`Headline/SolvencyClose.lean`): an
  accepted spend takes a gross credit of at most the remaining allowance and of at most the
  position's entry notional, with a loss of at most the position's allocated atoms, so the
  allowance never goes below 0; the close plan writes the observation, the four funding fields,
  the six live liability fields, the revision and the funded loss, and no other field.
- `candidate_reclassify_frozen_settler_rewards` (liquidation.rs:423) of `accounting::liquidation`,
  from its own extraction at d8a4d29f (with `candidate_expire_settler_rewards`,
  `liquidation_reward_cap_atoms`, `closeout_capacity_sufficient_vnext` and
  `candidate_enter_non_oracle_incident_vnext`; the margin encoder `MarketMarginVNext::encode` and
  three `U256` conversions kept opaque). It is proven against `Spec/SettlerExpiry.lean` on every
  input on which the margin encoder returns, and stated here (`Interface/SettlerExpiry.lean`), with
  headline theorems (`Headline/SettlerExpiry.lean`): a successful reclassification hands the creator
  exactly the pending settler reward atoms, never more, leaves none pending, moves the epoch and the
  revision by one, and writes no other field of the margin. With the margin encoder translated
  (`TRUST.md`, section 5, item 54), these statements hold on every input, with no hypothesis on the
  encoder (`Headline/MarginEncoder.lean`).
- `liquidation_reward_cap_atoms` (liquidation.rs:481) and `closeout_capacity_sufficient_vnext`
  (:289) of `accounting::liquidation`, from the same extraction. Both are proven against
  `Spec/CloseoutCap.lean` on every input on which the wide conversion they call
  (`atoms_payout_floor_wide`, `quote_e6_floor_wide`, kept opaque) returns, and stated here
  (`Interface/CloseoutCap.lean`), with headline theorems (`Headline/CloseoutCap.lean`): the reward
  cap is the conversion of 50,000,000 quote units at the collateral's upper price narrowed to 64
  bits (`u64::MAX` when it does not fit), or the conversion's error; the capacity check answers
  true only with a ready certificate accepted at the margin's revision and at the solvency
  revision just before the present one, with a live valuation, whose maximum covers the required
  quote, and when the converted backing less the bad debt covers it too; its only refusal is
  `CloseoutCapacityUnavailable` (117).
- `apply_live_close_full_bucket_plan` (close.rs:402), `apply_live_decrease_bucket_plan` (:477),
  `apply_terminal_finalize_bucket_plan_vnext` (terminal.rs:586) and
  `candidate_enter_terminal_margin_vnext` (terminal.rs:39), from their own extraction at d8a4d29f
  (`--start-from` on the four; the ring applier `accounting::ring::apply_trader_ring_plan`, the
  margin encoder and the wide conversions kept opaque). The three bucket appliers are proven equal
  to the record updates their Rust writes, and the terminal entry against `Spec/BucketApply.lean` on
  every input on which the margin encoder returns; all four are stated here
  (`Interface/BucketApply.lean`), with headline theorems (`Headline/BucketApply.lean`): when the
  ring applier returns on both rings, a full close leaves the trader bucket no allocated atom and no
  open unsettled position; a decrease leaves it at most the position's allocated atoms (the amount
  `decrease_remaining_allocated_atoms` keeps) and is refused with `InvalidArgument` for a reduction
  of zero or of at least the position's size; a terminal finalize changes neither its free nor its
  allocated atoms; none of the three writes a field of the bucket other than the ones it is stated
  to write. A market enters its terminal state only from `Active`, `CloseOnly` or `SafetyOnly`, and
  is then `Settled` with its revision plus one. With the ring applier and the margin encoder
  translated (item 55), `Headline/BucketRing.lean` states these with no hypothesis on either, for
  ring plans that are disabled or whose issue index is below 50: the two rings written are those
  `Interface.RingClaim.applyPlan` gives on the bucket's rings and the plans, and a plan whose issue index is outside the ring makes the applier stop at the write of the issue
  cell (`Interface/RingPlanTotal.lean`, `Interface/RingDecreaseTotal.lean`).
- `candidate_enter_non_oracle_incident_vnext` (liquidation.rs:160) of `accounting::liquidation`,
  from the extraction of `candidate_reclassify_frozen_settler_rewards` above. It is proven against
  `Spec/Incident.lean` on every input on which the margin encoder returns, and stated here
  (`Interface/Incident.lean`), with headline theorems (`Headline/Incident.lean`): after a successful
  call the market is `CloseOnly` or `SafetyOnly` with its incident active, and no field of the
  margin but its lifecycle, incident flag, incident stamps and revision changes; a new incident is
  entered only on an `Active` market with no incident entered before, at the expected revision, and
  with the solvency account's closeout capacity certificate that makes it eligible; a call at
  another revision is refused with `StateVersionMismatch` (35). With the margin encoder translated
  (item 54), these statements hold on every input, with no hypothesis on the encoder
  (`Headline/MarginEncoder.lean`).
- `observation_is_identity_shape` (solvency.rs:4), `validate_live_liability_candidate` (:41),
  `u192_lt` (:343), `validate_aggregate_shape` (:388), `validate_close_full_solvency_plan_at`
  (:221) and the two checks of a full close, `validate_live_close_full_solvency_plan` (:192) and
  `validate_degraded_close_full_solvency_plan` (:202), of `accounting::solvency`, from an extraction
  taken with `--start-from` on the two checks of a full
  close,
  `validate_live_close_full_solvency_plan` and `validate_degraded_close_full_solvency_plan`. They
  are proven against `Spec/SolvencyCheck.lean` on every input, and stated here
  (`Interface/SolvencyCheck.lean`), with headline theorems (`Headline/SolvencyCheck.lean`): an
  observation passes the identity-shape check exactly when it has the identity shape; a live
  liability candidate passes its check only with an entry notional of at most `2^44`, an
  obligation count 0 exactly when the notional is and at most the notional, a floor base of at
  most the notional times `2^64`, a funding product of 0 or below the notional times `2^127`, and
  an open positive liability upper bound 0 exactly when the count is; `u192_lt` is the order of
  the two 192-bit numbers; a full close passes the live check only on a `Live` solvency account
  in the `Inactive` terminal phase, not frozen and with its four keys set, with both observations
  of the identity shape, the plan's live liability passing its check, the funding candidate at
  the expected funding revision, accrued at the observation's acceptance slot and not before the
  account's, with a remainder within ±8999, and with the plan's next solvency revision the
  account's plus one; a plan with another next solvency revision is refused; the degraded check
  refuses with `StateVersionMismatch` an observation that is not equal to the account's last joint
  observation on every field but its hash, its represented funding revision and its accepted feed
  OI revision, and is otherwise the same check at the issue slot.
- `terminal_finalize_economic_position` (terminal.rs:637) of `accounting::terminal`, from its own
  extraction at d8a4d29f (`--start-from` on it, with the account encoders kept opaque, so the
  position encoder `PositionVNext::encode` it calls first is a Lean `opaque` constant). It is proven
  against `Spec/TerminalFinalize.lean` on every position whose encoding returns, and stated here
  (`Interface/TerminalFinalize.lean`), with headline theorems (`Headline/TerminalFinalize.lean`): a
  position that comes out of a terminal finalize has an entry notional of 0 and is otherwise the
  position that went in; in a pending episode, a position that is neither collected nor finalized,
  or a finalized position that still carries a size, a price, a notional, a remainder, a funding
  checkpoint, atoms, a gross credit or a transition nonce, is refused with
  `OperationSequenceMismatch`; outside a pending episode, a position with an entry notional is
  refused with `InvalidAccountData`; an error of the encoder is returned as it is. With the position
  encoder translated (item 56), `Headline/TerminalFinalizeEnc.lean` states these on every position:
  a position whose locked fee is not 0 or 100 to 5,000 bps, or which `validate_intrinsic` refuses,
  is refused with `InvalidAccountData`.
- `validate_position_shape` (solvency.rs:355), `u192_mul_u64_u128` (:335), `u192_checked_add`
  (:295), `u192_checked_sub` (:312) and `position_contribution` (:376) of `accounting::solvency`,
  from an extraction at d8a4d29f taken with `--start-from` on these five. They are proven on
  every input, the check, the sum, the difference and the contribution against
  `Spec/PositionShape.lean`, and
  stated here (`Interface/PositionShape.lean`), with headline theorems
  (`Headline/PositionShape.lean`): the check, which a decrease, an increase, a terminal entry and
  the solvency contribution of a position make first, accepts a position exactly when it is
  `Open`, with a size that is neither 0 nor `i64::MIN`, an entry price, an entry notional equal
  to the absolute value of the size, no pnl remainder, a funding checkpoint other than
  `i128::MIN`, a funding remainder at least 0 and below the absolute value of the size, no
  terminal gross credit and a locked fee rate from 100 to 5,000 bps, and refuses every other
  position with `InvalidAccountData`; `u192_mul_u64_u128` returns the 192-bit number `lhs · rhs`
  on every input (the product never wraps); `u192_checked_add` returns the sum of two 192-bit
  numbers below `2^192` and refuses a larger sum with `Overflow`; `u192_checked_sub` returns the
  difference when the first number is at least the second and refuses otherwise with
  `Underflow`; on a position the check
  accepts, `position_contribution` returns the floor base `⌊|size| · 2^64 / entry price⌋`, the
  notional `|size|` and the funding product `|size| · |funding checkpoint| + funding remainder`,
  without overflow, and it refuses every other position with `InvalidAccountData`.
- Taken one at a time at d8a4d29f with `-sequential`, and with the account encoders, the wide
  conversions, the `U256` operations and the `q64` products kept opaque, the 12 functions of the
  five modules for which Aeneas passed the 2.5 GB cap in the census translate, with no refused body
  (Aeneas at most 696 MB, for `candidate_accept_joint_observation_secure_vnext`). All 12 are proven:
  `terminal_finalize_economic_position`, `solvency_encodes_to`,
  `validate_live_inactive_unlatched_solvency` and the nine accounting functions below.
- In the census of the five modules above, `accounting::solvency` now has 30 functions: 30
  translated, 0 refused, 0 above the memory cap and 30 proven (`step_side`,
  `net_exposure_within_limit`, the two new functions, `spend_funded_loss`,
  `apply_live_close_full_solvency_plan`, the seven functions of `Spec/SolvencyCheck.lean`,
  `validate_position_shape`, `u192_mul_u64_u128`, `u192_checked_add`, `u192_checked_sub`,
  `position_contribution`, the eight functions of the live liability, `solvency_encodes_to`,
  `validate_live_inactive_unlatched_solvency`, `candidate_funding_accrual_vnext` and
  `candidate_accept_joint_observation_secure_vnext`). The five modules total 77 functions: 72
  translated, 5 refused, 0 above the cap, 72 proven (with the three close
  rewards, the two solvency functions of the close, the seven functions of
  `Spec/SolvencyCheck.lean`, `validate_position_shape`, `u192_mul_u64_u128`, `u192_checked_add`,
  `u192_checked_sub`, `position_contribution`, the eight functions of the live liability,
  `candidate_open_allocation`, `candidate_expire_settler_rewards`, `solvency_encodes_to`,
  `validate_live_inactive_unlatched_solvency`,
  `candidate_reclassify_frozen_settler_rewards`,
  `liquidation_reward_cap_atoms`, `closeout_capacity_sufficient_vnext`,
  `candidate_enter_non_oracle_incident_vnext`, the three bucket appliers,
  `candidate_enter_terminal_margin_vnext`, `terminal_finalize_economic_position` and the nine
  accounting functions below). The other 28 functions of `solvency` have the
  source of 65ad1449 and were not taken again one at a time.

- The eight `num::u256` and `num::q64` functions that `Interface/U256.lean` leaves out
  (`checked_add`, `checked_sub`, `checked_mul_u64`, `checked_mul_u128`, `div_rem_bounded`,
  `div_ceil_bounded`, `mul_q64_floor`, `mul_q64_ceil`) are proven at d8a4d29f on every input, on
  an extraction whose four `iter_mut().enumerate()` limb loops are written over `0..4` (the hand
  model of `TRUST.md`, section 4, item 6), and stated in `Interface/U256Ops.lean`: each returns
  the exact result (the sum, the difference, the product, the quotient and the remainder, the
  quotient rounded up, the `q64` product rounded down or up) or refuses with a named error
  (`U256Overflow`, `U256Underflow`, `ZeroDenominator`, `ZeroPrice`, `InvalidNarrowing`), never a
  wrapped value.
- The live liability of `accounting::solvency` is proven at d8a4d29f on every input, on an
  extraction whose `num::u256` limb loops are written over `0..4` (the same hand model), against
  `Spec/LiveLiability.lean`, and stated here (`Interface/LiveLiability.lean`):
  `aggregate_from_solvency`, `live_upper`, `compute_live_upper`, `select_live_upper` and the four
  candidates `candidate_observe_live_liability`, `candidate_open_live_liability`,
  `candidate_remove_live_liability` and `candidate_resize_live_liability`. `live_upper` computes
  the numerator `(price base + count) · price + price notional · 2^64 + |funding index| · entry
  notional + funding product` in `U256`, where it never overflows, and returns it divided by
  `2^64` and rounded up; past `u64::MAX` it returns `u64::MAX` when it saturates and
  `ExecutionBoundsExceeded` when it does not. With the headline theorems
  (`Headline/LiveLiability.lean`): the value it returns, times `2^64`, is at least the numerator
  unless it saturates; a candidate opened on an account without a funded loss allowance stays
  under the parent cap and bounds its own live liability; and a removal never raises the upper
  bound or an aggregate of the observed account.
- `candidate_open_allocation` of `accounting::position` and the vault ledger check it makes,
  `validate_vault_ledger`, are proven at d8a4d29f on every input, on the same extraction, against
  `Spec/OpenAllocation.lean`, and stated here (`Interface/OpenAllocation.lean`). With the headline
  theorems (`Headline/OpenAllocation.lean`): an allocation never exceeds the free atoms; the atoms
  it allocates are the ones asked, at least 1, at most the bucket's free atoms and at most the
  market's free atoms (the recognized raw atoms minus the seed, allocated user, backing and
  payable claim atoms); they leave the bucket's free atoms for its allocation and the market's
  free atoms for its allocated user atoms, and every other field of the margin and of the bucket
  is kept.
- `candidate_expire_settler_rewards` of `accounting::liquidation` and the free atoms it reads,
  `MarketMarginVNext::free_user_atoms_total`, are proven at d8a4d29f, on the extraction `Exit3`,
  against `Spec/ExpireRewards.lean`, on every input on which the margin encoder and the wide
  conversion `atoms_debit_ceil_wide` (kept opaque) return, and stated here
  (`Interface/ExpireRewards.lean`). With the headline theorems (`Headline/ExpireRewards.lean`): an
  expiry never pays the market creator more than the pending settler rewards; the rest of them moves
  from the payable claim atoms to the backing atoms, no settler reward atoms stay pending, the
  market's free atoms do not change, and every other field of the margin is kept. With the
  conversion and the margin encoder translated (item 53), `Headline/ExpireExact.lean` states these
  with no hypothesis on either.
- `solvency_encodes_to` of `accounting::solvency` is proven at d8a4d29f, on its own extraction
  (`--start-from` on it, `-sequential`, the solvency encoder kept opaque), against
  `Spec/SolvencyEncodes.lean`, on every account on which the encoder returns, and stated here
  (`Interface/SolvencyEncodes.lean`). With the headline theorems (`Headline/SolvencyEncodes.lean`):
  when the encoder writes bytes, the function answers whether they are the bytes given; when the
  encoder refuses, the function refuses with an error of the same code.
- `validate_live_inactive_unlatched_solvency` of `accounting::solvency` is proven at d8a4d29f, on
  its own extraction (`--start-from` on it, `-sequential`, the solvency encoder kept opaque),
  against `Spec/ValidateLive.lean`, on every account on which the encoder returns, and stated here
  (`Interface/ValidateLive.lean`). With the headline theorem (`Headline/ValidateLive.lean`): an
  account that the check accepts is live and inactive, its funding is not frozen, none of its
  four keys is zero, its last joint observation has the identity shape, and the bytes returned are
  the encoder's.

- The nine `convert` functions that go through `U256` (`compose_confidence_bps`,
  `quote_e6_floor_wide`, `atom_ratio_wide`, `atoms_debit_ceil_wide`, `atoms_payout_floor_wide`,
  `credited_quote_e6_wide`, `cap_quote_wide`, `open_pre_haircut_requirement` and
  `final_debit_partition`) and the two secure fills `secure::secure_fill` and
  `secure::checked_secure_fill` are proven at d8a4d29f on every input, on one extraction
  (`--start-from` on the eleven and on four of their callers, `-sequential`, the account encoders
  kept opaque) of the source whose `num::u256` limb loops are written over `0..4` (the hand model of
  `TRUST.md`, section 4, item 6), against `Spec/ConvertWideM.lean` and `Spec/SecureFillM.lean`, and
  stated here (`Interface/ConvertWide.lean`), with headline theorems (`Headline/ConvertWide.lean`):
  a debit is the exact amount rounded up, a payout and a quote value the exact amount rounded down,
  never a wrapped value; each refusal comes with its condition (`InvalidDecimals` outside 6 to 9
  decimals, `ZeroPrice` for a zero price, `OutOfEnvelope` from `quote · scale ≥ 2^192` on); the open
  requirement is twice the initial margin, with its atoms rounded up; the final debit partition adds
  up to the loss; a checked fill is bounded by the oracle price, the reference and the quote, and
  the plain fill answers as the checked one when it succeeds and saturates otherwise.
- Four statements that took the answer of a conversion or of the fill as a hypothesis are restated
  without it (`Interface/ConvertCallers.lean`, `Headline/ConvertCallers.lean`), on the extraction
  above, where the four callers call the conversions and the fill proven there (`TRUST.md`, section
  5, item 48). `degraded_close_price`: before, for a given answer of `checked_secure_fill`; after,
  with a reference, the close price with the fill when the checked fill answers and without it when
  it refuses. `liquidation_reward_cap_atoms`: before, for an answer of `atoms_payout_floor_wide`;
  after, 50,000,000 quote units converted at the upper price and rounded down, `u64::MAX` when that
  does not fit, and `InvalidCollateralProfile` (72) outside 6 to 9 decimals.
  `closeout_capacity_sufficient_vnext`: before, for an answer of `quote_e6_floor_wide`; after, the
  check with the backing's quote value rounded down, `⌊backing · p_lo · 10^6 / (s · 2^64)⌋`.
  `candidate_open_pool_fee`: before, whatever the conversions return; after, the debit is the charge
  converted at the lower price bound and rounded up, and the protocol and creator atoms are their
  shares of the trader fee converted at the upper bound and rounded down.
- The nine accounting functions that the census left translated and not proven are proven at
  d8a4d29f, each against a hand specification (`Spec/<name>M.lean`), on its extraction of the 12
  above; the freeze wrapper and the acceptance on the extraction of the freeze core and of the
  funding accrual, with the declarations their own extraction adds (`TRUST.md`, section 5, item
  49). Each is stated here (`Interface/<name>.lean`) with headline theorems
  (`Headline/<name>.lean`); the account encoders are opaque in these extractions, and the
  statements hold whatever they return, or, where the function reads their answer before anything
  else, on every input on which they return (`TRUST.md`, section 6).
- `candidate_decrease_position` (position.rs:346, `Decrease`): a decrease moves the size by the
  reduction toward 0 and never reaches or crosses 0; it keeps the funding basis (size times
  checkpoint plus remainder) at the new size, with a remainder at least 0 and below the new
  absolute size; the entry notional is the new absolute size and the revision grows by 1; a
  reduction of 0 or of at least the absolute size is refused with `InvalidArgument`.
- `apply_live_decrease_position_plan` (close.rs:505, `DecreasePlan`), which calls
  `decrease_remaining_allocated_atoms`: what a decrease releases and never exceeds. The
  candidate's allocation and the released share `⌊allocated · reduce / |size|⌋` add up to the
  position's allocation; the released share is at most the pro-rata share of the reduction; the
  candidate keeps at least the pro-rata share of the remaining size, and part of a non-zero
  allocation; the candidate is the decrease above, at the plan's revision.
- `candidate_increase_position` (position.rs:263, `Increase`): what an increase allocates: the
  position's allocated atoms plus the added atoms, below `2^64`. The entry price is the
  size-weighted price, between the old entry price and the execution price, rounded up for a long
  and down for a short; the funding basis grows by `delta · index`; no other field is written.
  The three `U256` operations it calls are opaque in its extraction: the statements hold when
  they return what `Interface/U256Ops.lean` proves of them (`U256Exact`).
- `candidate_funding_accrual_vnext` (solvency.rs:59, `FundingAccrual`): the accrual conserves
  funding: `index · 9000 + remainder` grows by exactly the funding rate of the premium times the
  slots from the last accrual slot to the target, and the remainder stays within ±8999; the funding
  has the sign of the premium, is 0 inside the 0.05 % deadband and is at most the rate cap times the
  elapsed slots; the revision grows by 1 exactly when the state changes. With the solvency encoder
  translated (item 57), `Headline/FundingAccrualEnc.lean` states the accrual on every account: it
  returns, and an account the encoder refuses is refused with `InvalidAccountData`.
- `candidate_accept_joint_observation_secure_vnext` (solvency.rs:130, `Accept`): an answer that is
  not a refusal requires secure references both set or both unset, a live and inactive account, not
  frozen, with its four keys set, a live liability candidate of its shape, two observations of the
  identity shape and a funding candidate that passes its tests; the function writes nothing exactly
  for an `Observe` whose candidate encodes to the account's bytes, and otherwise commits the
  candidate with the solvency revision plus one, below `2^64`. With the solvency encoder translated
  (item 59), `Headline/AcceptEnc.lean` states the acceptance on every input: it returns, an account
  the encoder refuses is refused with `InvalidAccountData`, and a commit is returned exactly when
  the encoder accepts it.
- `candidate_enter_terminal_observation_only_vnext` (terminal.rs:4, `TerminalEntry`): the entry
  checks a live account with its four terminal fields 0 and an observation of its funding revision;
  the candidate is not live, holds the terminal observation, has its nonce and its revision plus 1,
  and is not entered again. With the solvency encoder translated (item 58),
  `Headline/TerminalEntryEnc.lean` states the entry on every account: it returns, an account the
  encoder refuses is refused with `InvalidAccountData`, and a candidate is returned exactly when the
  encoder accepts it.
- `candidate_refresh_closeout_capacity_vnext` (liquidation.rs:220, `CloseoutRefresh`): the
  certificate a refresh writes is ready exactly when the margin has no bad debt, and absorbs the
  converted backing, capped at `u64::MAX`, less the bad debt and floored at 0; a second refresh at
  the same revisions returns its candidate unchanged. With the conversion it calls
  (`Headline/QuoteCallers.lean`), the certificate absorbs `min(⌊backing · pLo · 10^6 / (scale ·
  2^64)⌋, u64::MAX)` less the bad debt, floored at 0.
- `candidate_freeze_terminal_coverage_core_vnext` (terminal.rs:332, `FreezeCore`) and
  `candidate_freeze_terminal_coverage_vnext` (terminal.rs:285, `Freeze`): what the terminal freeze
  covers. The terminal asset is the backing's quote value at the lower price, narrowed to 64 bits
  and capped at the terminal positive quote total; the coverage is at most `2^64`, `2^64` for a
  total of 0, otherwise the asset over the total in Q64 rounded down, and `2^64` for a nonzero total
  exactly when the asset is the whole total; the phase becomes `ClaimsReady` and no other field
  changes. The wrapper refuses with `OperationSequenceMismatch` a bucket with allocated atoms or an
  open unsettled position, and a position with a size, an entry price or notional, a funding
  checkpoint or remainder or allocated atoms, or that is neither initialized with nothing written
  nor collected or finalized. With the conversion they call (`Headline/QuoteCallers.lean`), the
  terminal asset is `min(narrow(⌊backing · pLo · 10^6 / (scale · 2^64)⌋), total)`.

In all, 305 functions are proven at d8a4d29f in the published main (6bf0e76): the 237 of 65ad1449,
the two new functions of `accounting::solvency`, the three close rewards of
`accounting::liquidation`, `spend_funded_loss`, `apply_live_close_full_solvency_plan`, the seven
functions of `Spec/SolvencyCheck.lean`, `validate_position_shape`, `u192_mul_u64_u128`,
`u192_checked_add`, `u192_checked_sub` and `position_contribution` of `accounting::solvency`,
`candidate_reclassify_frozen_settler_rewards`, `liquidation_reward_cap_atoms`,
`closeout_capacity_sufficient_vnext` and `candidate_enter_non_oracle_incident_vnext` of
`accounting::liquidation`, and the three bucket appliers and `candidate_enter_terminal_margin_vnext`
of `accounting::{close, terminal}`, and `terminal_finalize_economic_position` of
`accounting::terminal`, the eight `num::u256` and `num::q64` functions above, the eight functions of
the live liability of `accounting::solvency`, `candidate_open_allocation` of `accounting::position`,
`candidate_expire_settler_rewards` of `accounting::liquidation`, `solvency_encodes_to` and
`validate_live_inactive_unlatched_solvency` of `accounting::solvency`, the nine `convert` functions
that go through `U256` and the two secure fills, and the nine accounting functions above, each on an
extraction whose code is that of d8a4d29f (for the sixteen functions of `num` and of the live
liability and the eleven conversions and fills, apart from the limb loops of the hand model). All
305 are stated here, in `Interface/`.

Of the 11 proven functions whose source at the candidate c28dc4d3 differs from 8f7606dd (all in
`quote`), 8 have at d8a4d29f the source of c28dc4d3 and are proven at 006d4f53 on an extraction that
is the same at d8a4d29f: `quote_execution_parent_v1`, `inventory_transition_parent_v1`,
`max_abs_execution_closeout_price_parent_v1`, `degraded_quote` (whose own source is unchanged, but
which calls the others), `execution_guard_for_status_and_oracle`, `derive_inventory_premium_q32`,
`apply_signed_q32_premium` and `apply_spread`. The other 3, `effective_total_spread_bps`,
`inventory_widening_bps` and `concentration_caps_admissible`, no longer exist at c28dc4d3 and after:
their specifications in `Spec/Quote.lean` and `Spec/Policy.lean` describe 8f7606dd only.

### At the release commit 5b65de6c (engine tree 35112c97): the engine census

The census below is the text census of the program's engine at the release commit 5b65de6c (engine
tree 35112c97): every `fn` with a body outside test code, 543 functions, methods and trait
implementations included, found by the same reading of the source as the census of 475 functions at
d8a4d29f (the engine of edba36ea). Of those 475, 4 are no longer in the program at 5b65de6c and
leave the census (named below); 72 functions are new there: 12 written for the crowd premium and the
merged entry price of an Increase (accounting/solvency.rs, accounting/position.rs), and 60 helper
functions that the forms of TRUST.md, section 4, put into the program (functions a body was split
into so that the translators take it). "Proven", as the earlier counting counts it: the overlay
links a theorem to the function that relates its extraction to its specification, on a model
extracted automatically from the Rust by an unverified translator from the program's own text
(neither the function nor a function it calls is rewritten, and no function of the engine is
replaced by a body written by hand in Lean), and no statement about it takes as a hypothesis the
answer of a function kept `opaque`; that theorem may be about a field of the result only, hold for a
stated domain, take as a premise the answer of another function, or rest on bodies written by hand
for functions of Rust's core library: the row rule applied since 1/12 (start of this README) is
stricter, and the rows it confirms so far are counted there apart; the text is the program's release
text at 5b65de6c: edba36ea with the forms of TRUST.md, section 4, written into the program by three
commits (f1d121a7, 14ee7551, 88c321dd) and the crowd premium (e272e536, its accounting/solvency.rs
and accounting/position.rs), merged, every file a branch changed being in the merge as that branch
wrote it; a function counts when its own file at 5b65de6c is, byte for byte, a file an extraction
read or its file at a tree a re-extraction was made from (edba36ea, f1d121a7, 14ee7551, 88c321dd),
and every declaration of an extraction its proof relies on (functions, their callees, types) has, in
the source of 5b65de6c, the text it was translated from; "to prove again on the release tree":
proven, but on a text that 5b65de6c changes: there, its file is the crowd premium's, or a
declaration its proof relies on has another text there; not counted as proven at 5b65de6c; "on a
hand model of a body": the extraction calls a body written by hand in Lean for a function of the
engine (the function itself or one it calls) instead of its extraction (TRUST.md, section 4); "under
a declared hypothesis": every statement about the function takes as a hypothesis the answer of a
function kept `opaque` in its extraction; "stated one way only": the statement says what a
successful call returns, and not when the call fails; "stated, not proven": its `Refines` statement
is in `Interface/` and no proof of it is merged; "inside the proof of a caller": no theorem of its
own, but its extraction is part of the extraction of a function proven on the program's text at
5b65de6c, whose proof covers it where it is called; not counted as proven. The count is computed
from the census, the functions each merged contribution lists, and the axiom check of the overlay,
which names for each function the overlay theorem that links its extraction to its `Refines`
statement and reads the hypotheses of those statements (TRUST.md, section 1); it is not added by
hand.

| Rust module | Functions | Proven | To prove again on the release tree | On a hand model of a body | Under a declared hypothesis | Stated one way only | Stated, not proven | Inside the proof of a caller | Not yet proven |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `accounting::close` | 15 | 7 | 3 | 0 | 0 | 0 | 0 | 0 | 5 |
| `accounting::liquidation` | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `accounting` (`mod.rs`) | 12 | 12 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `accounting::pool` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `accounting::position` | 7 | 5 | 1 | 0 | 1 | 0 | 0 | 0 | 0 |
| `accounting::ring` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `accounting::solvency` | 38 | 36 | 0 | 0 | 2 | 0 | 0 | 0 | 0 |
| `accounting::terminal` | 20 | 16 | 1 | 0 | 0 | 0 | 0 | 3 | 0 |
| `convert` | 13 | 13 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `cross` | 8 | 8 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `error` | 7 | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `exposure` | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `funding` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `margin` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `num::bytes` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `num::i128` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `num::q64` | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `num::u256` | 13 | 13 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `oracle::admission` | 13 | 9 | 0 | 0 | 2 | 0 | 0 | 0 | 2 |
| `oracle::caps` | 17 | 16 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| `oracle::composite` | 17 | 17 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `oracle::evidence` | 31 | 12 | 0 | 0 | 0 | 0 | 0 | 19 | 0 |
| `oracle::frontier` | 15 | 15 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `oracle::liveness` | 14 | 14 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `oracle::route` | 20 | 17 | 0 | 3 | 0 | 0 | 0 | 0 | 0 |
| `oracle::stored` | 13 | 13 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `pnl` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `quote::execution` | 16 | 16 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `quote::guard` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `quote::policy` | 11 | 11 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `quote::premium` | 5 | 5 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `quote::spread` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `secure` | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `session` | 18 | 18 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `state::accounts` | 72 | 58 | 0 | 0 | 0 | 0 | 0 | 14 | 0 |
| `state::cross` | 14 | 9 | 0 | 0 | 0 | 0 | 0 | 5 | 0 |
| `state::episode` | 6 | 6 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `state::feed_oi` | 3 | 3 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `state::matcher` | 33 | 25 | 0 | 0 | 0 | 0 | 0 | 8 | 0 |
| `state::orders` | 19 | 16 | 0 | 0 | 0 | 0 | 0 | 3 | 0 |
| `state::reward` | 4 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| **Total** | **543** | **470** | **5** | **3** | **5** | **0** | **0** | **53** | **7** |

In all, 470 of the 543 functions are proven on the program's own text at 5b65de6c; 5 more are proven
on a text that 5b65de6c changes and are to prove again on the release tree, 3 on a hand model of a
body, 5 under a declared hypothesis; 53 are proven only inside the proof of a function that calls
them; 7 are not yet proven. Of the 471 functions of the census of d8a4d29f that are in the program
at 5b65de6c, 460 are proven there; of the 72 new functions, 10 are proven (`empty_live_book`,
`wide_product`, `div_wide_digit`, `div_wide`, `q64_ratio_floor`, `square_over`, `point_value`,
`backing_share`, `crowd_premium_quote_e6`, `crowd_premium_quote_e6_at`). Of the counted functions,
178 were added on 30/11 or later (sections "At the program candidate d8a4d29f: functions added on
30/11" and "At the release commit 5b65de6c: the functions it changed or added"). 11 of the 305,
stated one way only before, now have their refusals stated too: `candidate_open_pool_fee`,
`candidate_open_allocation_with_pool_fee`, `candidate_increase_allocation_with_pool_fee`,
`candidate_cross_principal`, `candidate_cross_fund`, `candidate_cross_reserve_order`,
`candidate_cross_cancel_order`, `candidate_cross_consume_order`, `candidate_cross_decrease`,
`candidate_cross_pending_return`, `candidate_cross_sweep`. 6 of the 305, under a declared hypothesis
before, are now proven with no hypothesis on another function's answer:
`candidate_enter_non_oracle_incident_vnext`, `candidate_reclassify_frozen_settler_rewards`,
`candidate_expire_settler_rewards`, `candidate_accept_joint_observation_secure_vnext`,
`candidate_enter_terminal_margin_vnext`, `terminal_finalize_economic_position`. The 305 of the
published main 6bf0e76 counted as proven the functions stated one way only, those under a declared
hypothesis and those on a rewritten form or a hand model; counted as at d8a4d29f, they are 242 (30
more on a rewritten form, 14 on a hand model of a body, 8 under a declared hypothesis, 11 stated one
way only).

No longer in the program at 5b65de6c, out of the census (their theorems stay, about the text of
edba36ea): `candidate_increase_position` (removed: its callers call
`candidate_increase_position_at(…, 0)`), `net_exposure_within_limit` (now `#[cfg(test)]`, a
frozen-rule reference of a test), `wide` (removed with `net_exposure_within_limit`, in which it was
nested), `net_exposure_above_floor_allowed` (now `#[cfg(test)]`, a frozen-rule reference of a test).

New at 5b65de6c, by status: proven: `empty_live_book`, `wide_product`, `div_wide_digit`, `div_wide`,
`q64_ratio_floor`, `square_over`, `point_value`, `backing_share`, `crowd_premium_quote_e6`,
`crowd_premium_quote_e6_at`; to prove (no proof merged yet): `owner_delta_loss_and_gross_credit`,
`live_close_liability`, `remaining_positive_upper`, `live_positive_atoms_required`,
`live_close_fee_quote_e6`, `increase_entry_price`, `candidate_increase_position_at`,
`feed_depth_rows`, `feed_depth_row`; inside the proof of a caller, by the functions whose proof
covers them: `CrossAllocationVNext::decode`, `CrossAllocationVNext::encode`:
`CrossAllocationVNext::ready_invalid`, `CrossAllocationVNext::active_invalid`,
`CrossAllocationVNext::reserved_invalid`, `CrossAllocationVNext::pending_return_invalid`,
`CrossAllocationVNext::swept_invalid`; `MarketSolvencyVNext::decode`: `decode_secure_reference`,
`decode_closeout_capacity`, `decode_loss_or_side`; `MarketSolvencyVNext::decode`,
`MarketSolvencyVNext::validate_intrinsic`: `solvency_scalars_ok`, `solvency_uninitialized_ok`,
`solvency_funded_ok`, `solvency_side_ok`, `solvency_secure_ok`, `solvency_capacity_ok`,
`solvency_phase_ok`; `OrderIntentVNext::decode`, `OrderIntentVNext::encode`:
`OrderIntentVNext::nonce_domain_invalid`, `OrderIntentVNext::limit_reservation_invalid`,
`OrderIntentVNext::close_trigger_invalid`; `PositionAuthorizationLocatorVNext::decode`,
`PositionVNext::decode`: `closed_without_pending`, `pending_invalid`, `status2_invalid`,
`status3_invalid`, `status45_invalid`, `open_closed_invalid`, `ts_without_slot`,
`slot_without_terminal`; `PositionVNext::validate_intrinsic`: `position_episode_flag_ok`,
`position_episode_ok`, `position_forced_ok`, `position_open_ok`; `clamp_sampled_via`,
`sampled_floor_usdc`: `div_limbs`; `classic_live_depth`: `classic_live_depth_row`;
`classic_live_depth`, `dual_decision`, `dual_descriptor`, `layout`: `dual_shape`;
`classic_live_depth`, `layout`: `layout_row`, `flag_above_one`, `layout_module`;
`contributor_ring_slot`: `contributor_ring_slot_row`; `evidence`: `ev_native_quiet_bad`,
`ev_point_bad`, `ev_sampled_bad`, `ev_quiet_bad`, `ev_floor_missing`, `ev_floor_unbacked`,
`ev_band_unsupported`, `ev_support_bad`, `ev_span_unsupported`, `ev_band_above`;
`plan_terminal_finalize_vnext`: `terminal_fee_quote_e6`, `terminal_claim_exceeds`,
`terminal_next_bad_debt`; `snapshot_matches`: `sm_converter_point`, `sm_floor_differs`,
`sm_sampled_differs`.

The functions proven under a declared hypothesis, by the opaque function whose answer they take as a
hypothesis: `kept opaque in that extraction: `MarketSolvencyVNext::encode` gives `ok y``:
`solvency_encodes_to`; `state::accounts::PositionVNext::encode`: `candidate_increase_position_at`;
`the solvency encoder`: `solvency_encodes_to`.

To prove again on the release tree (proven on a text that 5b65de6c changes: there, their file is the
crowd premium's, accounting/solvency.rs or accounting/position.rs, or a declaration their proof
relies on has another text; not counted as proven at 5b65de6c): `plan_live_close_full`,
`plan_live_close`, `plan_live_decrease`, `plan_terminal_collect_vnext`, `increase_entry_price`.

Proven on a hand model of a body, by model: hand model of the promoted constant `-18..=18` of
`normalize_mimir_price_x64` (TRUST.md section 4, item 1): `normalize_mimir_price_x64`,
`normalize_mimir_price_x64_ceil`, `pow10_u128`.

Not yet proven: 7 functions, and 53 new helpers are proven only inside the proof of a function that
calls them; the list is in "What is not covered". The five planners are proven at the program source
f1d121a7, on the forms the program holds there ("At the program source f1d121a7: the five exit
planners").


### At the release commit 5b65de6c (engine tree 35112c97): the functions it changed or added

Each block below was written with the proof it describes, on the program's release text; the census
above
counts them. Statements and hypotheses are in `TRUST.md` (sections 3 to 6).

#### `accounting::solvency` at the release commit 5b65de6c

- `accounting::solvency` on the program's release text 5b65de6c. Nine Aeneas extractions of the
  release tree, each
  LLBC holding only engine files byte-identical to 5b65de6c:
  - three give the same Lean text as the extractions the rows were proven on (empty `diff`,
    `Source:` positions included): the theorems hold as they are for
    `observation_is_identity_shape`, `u192_lt`, `validate_aggregate_shape`,
    `validate_live_liability_candidate`, `validate_close_full_solvency_plan_at`,
    `validate_live_close_full_solvency_plan`, `validate_degraded_close_full_solvency_plan`,
    `validate_position_shape`, `u192_mul_u64_u128`, `u192_checked_add`, `u192_checked_sub`,
    `position_contribution` and `solvency_encodes_to`;
  - five differ from the proven text in `Source:` positions, and for the live liability in the new
    `empty_live_book`, in `aggregate_from_solvency` that calls it and in the place of one equality
    instance: for each, the functions of the program's extraction are proven equal (`rfl`, checked
    by the kernel) to the functions the overlay proved (compared as text), and the overlay's
    theorems are carried over in the private overlay: `aggregate_from_solvency`,
    `compute_live_upper`, `live_upper`, `select_live_upper`, `candidate_observe_live_liability`,
    `candidate_open_live_liability`, `candidate_remove_live_liability`,
    `candidate_resize_live_liability`, `spend_funded_loss`, `apply_live_close_full_solvency_plan`,
    `step_side`, `candidate_funding_accrual_vnext`, `validate_live_inactive_unlatched_solvency` and
    `candidate_accept_joint_observation_secure_vnext`;
  - one, of `point_value_cmp` alone, translates its new body (the comparison computed in 64-bit
    limbs with
    `wide_product`): it equals the existing specification `pointValueCmp` on every input.
- `aggregate_from_solvency` changed at 5b65de6c: without side aggregates it now asks
  `empty_live_book`. Its
  specification is unchanged (`fromSolvency`): the replay proves the new text equal to the proven
  one.
- `empty_live_book` (solvency.rs:433), new at 5b65de6c: it answers on every account, `true` exactly
  on a Live book
  without funded loss allowance and without position obligation (`Spec/EmptyLiveBook.lean`,
  `Interface/EmptyLiveBook.lean`, `Headline/EmptyLiveBook.lean`).
- Axioms of every theorem above and of the overlay's theorems they rest on: `propext`,
  `Classical.choice`, `Quot.sound` only (some use fewer), by the integration's kernel-level audit on
  8 islands and `#print axioms` on 35 theorems.

#### The rows of `accounting/position.rs`, `close.rs` and `terminal.rs` on the release tree 5b65de6c

- Lean Colada Engine, the rows of `accounting/position.rs`, `close.rs` and `terminal.rs`
  re-extracted from the program's source (`git archive 5b65de6c programs`), with the overlay's own
  commands, each LLBC holding only engine files byte-identical to that commit:
  - four rows rest on extractions whose text the release does not change: the two callers of the
    Open pool fee and `candidate_open_allocation` (`Source:` positions included) and
    `candidate_open_pool_fee`; the theorems hold as they are;
  - `candidate_decrease_position` differs from the proven extraction only in the line numbers of its
    comments (`increase_entry_price` now stands above it); its 17 definitions, compiled from the
    program's text, are proven equal by `rfl` to the ones the overlay proved, and the private
    overlay is restated with the program's function; the census's other extractions of the function
    hold the same text, line numbers apart;
  - the four planners differ from the extractions in one declaration: the empty-Live-book test of
    `aggregate_from_solvency`, now a call of the new `empty_live_book`. The declarations that depend
    on it are compiled from the program's text, each proven equal by `rfl` to the (for the closure:
    the new body, `empty_live_book` unfolded, is the three conditions it replaces), and the theorems
    are restated with the program's planners: the private overlay (`plan_live_close`,
    `plan_live_close_full`), the private overlay (the encoder opaque or translated), the private
    overlay (`plan_terminal_collect_vnext`);
  - the Increase: 5b65de6c replaces `candidate_increase_position` by
    `candidate_increase_position_at`, which takes a merged entry price, and the new
    `increase_entry_price`, which computes it when it is 0. Both are proven equal, on every input,
    to hand-written specifications (`Spec/IncreaseAt.lean`): `increase_entry_price` to `entryPrice`
    (`next · entry · price` over `old · price + delta · entry`, rounded up for a buy and down
    otherwise, with its refusals in order), `candidate_increase_position_at` to `increaseAt`. At a
    merged entry price of 0, `increaseAt` is the former specification `RealSpec.IncreaseM.increase`
    on every input (`increaseAt_zero`), so the former row's headline theorems hold of
    `candidate_increase_position_at(…, 0)` (`Headline.IncreaseAt.refines_zero`, `exact_zero`); at a
    merged entry price that is not 0, an increase the former specification accepts gives the same
    candidate at that entry price (`increaseAt_given`, `Headline.IncreaseAt.given`). The three
    `U256` operations are proven to answer as stated; `PositionVNext::encode` stays opaque, the
    statements holding for every answer of the encoder, as before.
- Axioms of every theorem above and of the overlay theorems they rest on, by the integration's
  kernel-level audit: `propext`, `Classical.choice`, `Quot.sound` only.
- New in the repository (files only added): `Spec/IncreaseAt.lean`, `Interface/IncreaseAt.lean`,
  `Headline/IncreaseAt.lean`.

#### Further functions on the release text 5b65de6c

- `oracle::route`, the Mimir price normalisation (`normalize_mimir_price_x64`, route.rs:33;
  `normalize_mimir_price_x64_ceil`, route.rs:61; `pow10_u128`, route.rs:83), extracted again from
  the program's source at 5b65de6c, every engine file the extraction read being byte-identical to
  that commit (6 of 6):
  - Rust promotes the range `-MIMIR_PRICE_EXPONENT_ABS_MAX..=MIMIR_PRICE_EXPONENT_ABS_MAX` of
    route.rs:39 to a constant whose body negates `MIMIR_PRICE_EXPONENT_ABS_MAX` without its overflow
    check (the check stays in the function); Aeneas does not translate that negation, and the
    earlier extraction replaced the constant by a hand model of the range (TRUST.md section 4,
    item 1). This extraction is taken with Charon's option `--inline-anon-consts`, which places the
    constant's body at its one use: the negation and the function's overflow check become one
    checked
    negation, followed by `RangeInclusive::new` of the Aeneas library. Aeneas translates every body;
    no hand model of engine code is left.
  - Apart from that step, the extraction is the same Lean text as the one the earlier proofs were
    made on (two comment line numbers of `error.rs` apart); the proofs are replayed on it, and only
    the proof step that read the range changes: the range is now computed from the extracted text
    (`-18..=18`, not exhausted). The three functions are equal, on every input, to the
    specifications of `Spec/RouteMimirM.lean` (`pow10`, `normalizeMimir`, `normalizeMimirCeil`), as
    `Interface/RouteMimir.lean` states, with headline theorems (`Headline/RouteMimir.lean`).
- Axioms of every theorem of the chain and of the headline theorems, by `#print axioms`: `propext`,
  `Classical.choice`, `Quot.sound` only. The chain reaches two hand models of library functions,
  `RangeInclusive::contains` and `Option::ok_or_else` (TRUST.md section 3, the row "`oracle::route`,
  Mimir normalisation"), and no hand model of engine code.

The encoders are put back into the chains. Each copy below is the extracted text, word for word,
compared token for token with its source (`TRUST.md`).

- `PositionVNext::encode`: the re-extraction of the encoder at 5b65de6c (12 declarations) with the
  program's extraction of `PositionVNext::validate_intrinsic` (6 declarations), in two layers, over
  the position types of the increase (`increase_entry_price`, `candidate_increase_position_at`) and
  over those of the decrease plan (`candidate_decrease_position`,
  `apply_live_decrease_position_plan`). The copies of these functions in the layers call the
  translated encoder. Its answer on every position: the 416 bytes of the layout when
  `validate_locked_fee_bps` and `validate_intrinsic` accept the position, `InvalidAccountData`
  otherwise.
- `MarketSolvencyVNext::encode`, the four functions of `accounting/solvency.rs`: the encoder of
  their extraction is the program base's extraction (equal by `rfl`); the hand model of
  `validate_intrinsic` it calls is proven equal, on every account, to the program's extraction;
  both equalities are conjuncts of each function's theorem.
- `MarketSolvencyVNext::encode`, the refresh and the two freezes: the extraction of the encoder
  with the 35 declarations of the same extraction that it calls or its proofs name (the 36
  identical, comments aside, to the extraction of the program's source at 14ee7551) and the
  program's extraction of `validate_intrinsic` (13 declarations) are copied over the types of the
  refresh's extraction. The text of the refresh and of the two freezes is copied without its
  `opaque` encoder, the name resolving to the translated encoder. Its answer on every account: the
  768 bytes of the layout when `validate_intrinsic` and `validate_common` of the last joint
  observation accept the account, `InvalidAccountData` otherwise.
- `plan_live_decrease`: the chain with the translated encoder ends on a hand-written
  `validate_intrinsic`; its equality to the program's extraction is proven and is the first
  conjunct of the function's theorem.
- `candidate_open_allocation` is cited by its own theorem on the release extraction, instead of a
  caller's.
- `increase_entry_price` is stated on a model whose encoder is the translated one, so that no
  definition the statement unfolds is opaque.

- Each theorem's subject is the release extraction itself (five extractions: the cross moves, the
  order decoders, the
  decrease, the exposure adjustment, the trader ring). Each is tied to the extraction the existing
  proofs use by a
  proof that the two functions are the same once every definition is unfolded, so the earlier proofs
  carry over.
- `candidate_decrease_position`: the overlay proved the same statement on its copy of the function;
  the equality above shows that copy and the release extraction are the same function.
- The order encoders' answers (`OrderFrontierVNext::encode`, `PositionOrdersVNext::encode`, every
  value: the bytes of
  the layout, or `InvalidAccountData`) are derived from their translated bodies along the way.
- The ring reader `read_u64_array` and the three decoders of the owner bucket
  (`OwnerBucketTraderVNext::decode`, `decode_cross`, `decode_with_role`) are proven at 5b65de6c
  on the loop of `read_u64_array` as Aeneas translates it (`for (index, value) in
  out.iter_mut().enumerate()`, with its backward functions), against the shared models of
  iteration over mutable borrows of `Shared/RustCore/IterMut.lean`. The loop model written by
  hand for the earlier extraction is proven equal to the translated function on every input
  slice and offset, so the statements of `Interface/BucketCodec.lean` proven on it hold for the
  translated functions: on every input, the ring of 50 values or `InvalidAccountData` for the
  reader, the fields or `InvalidAccountData` for the decoders. Proven on a model extracted
  automatically from the Rust by an unverified translator.

### At the release commit 5b65de6c (engine tree 35112c97): the crowd premium of `accounting::solvency`

The crowd premium, which prices an Open or Increase that makes its side's net lead grow beyond a
free lead, is proven on the release text: its nine functions of `accounting/solvency.rs` at
5b65de6c are extracted from that file (Charon read `lib.rs`, `accounting/mod.rs`,
`accounting/solvency.rs`, `error.rs`, `state/mod.rs`, `state/accounts.rs` and `secure.rs`, each
byte for byte the blob of 5b65de6c; the extraction carries their text) and each is proven equal to
a hand specification in plain Lean (`Spec/CrowdPremium.lean`), refusals included. Aeneas translates
every body (Charon 299 MB, Aeneas 291 MB; no body refused, nothing kept opaque); run again on the
saved extraction, it gives the same Lean text.

- The limb arithmetic: `wide_product` (:857) is `a × b` as its two 64-bit limbs, on every input;
  `div_wide` (:907) is the quotient of `high × 2^64 + low` by a nonzero divisor and panics with a
  division by zero on a zero divisor; `div_wide_digit` (:869), the two 32-bit quotient digits of
  Knuth's algorithm D, is that quotient whenever `high` is below the divisor, the only way
  `div_wide` calls it (its two correction loops terminate and keep `q × d1 + rest = u` and
  `T < (q + 1) × v`); `q64_ratio_floor` (:917) is `floor(n × 2^64 / d)`, none for `d = 0`, on
  every input; `square_over` (:923) is `floor(z² / w)` of the low 64 bits of `z`, and panics with
  a division by zero at `w = 0`; `point_value` (:930) is `floor(x × p / 2^64)` on every input;
  `backing_share` (:939) is stated on every input, as the Rust computes it (its two
  `wrapping_mul`, and the overflow panic of its sum), and is `floor(B × bps / 10,000)` whenever
  that is below `2^64`, so for every `bps` up to 10,000 (`TRUST.md`, section 5, item 103).
- `crowd_premium_quote_e6_at` (:1002), generic over its closure `own_after`, its credit shift and
  its width divisor, on every input with a shift below 128 and a nonzero divisor: an early return
  answers `Ok (0, 0)` without calling the closure; otherwise the function is the closure's call at
  the own side's base followed by a continuation that returns on every answer of the call and
  answers `premiumAt` of `Spec/CrowdPremium.lean` with it (the zero certificate, the gain key, the
  free lead, the second certificate, the closure, the lead and excess tests, the refusal at `2^55`,
  the premium and its conversion to u64). The closure is any value of any type with a `FnOnce`
  instance, with no hypothesis on it: when its call fails, the function fails with the same error;
  when the call does not return, neither does the function (`TRUST.md`, section 5, items 104 and
  105). Outside that domain it is stated too (`Interface/CrowdPremiumTotal.lean`): an overflow stop
  at `other >> shift` where a shift of 128 or more is read, a division by zero at the width for a
  zero divisor, the answer of the domain elsewhere.
- `crowd_premium_quote_e6` (:953): `Ok (0, 0)` on its exempt paths (a field of 10,000 or more, a
  secure reference, no side block outside an empty Live book) whatever the closure is; otherwise
  `crowd_premium_quote_e6_at` at the shipped shift 0 and divisor 2, read from the extraction, so the
  statement above holds on every input. Its callee `empty_live_book` (no funded loss, no position,
  status Live) is read through the overlay's own model, proven equal to its extracted text
  (`TRUST.md`, section 5, item 107).
- The gain key reads `point_value_cmp` (:807), proven here from its extracted text as a lemma (`base
  × point × 10,000` against `quote × bps × 2^64`, every input); its row is not the overlay's.

The specification is `Spec/CrowdPremium.lean`, the statements `Refines` of
`Interface/CrowdPremium.lean`, the theorems `Headline/CrowdPremium.lean`; in the overlay: `Limb`,
`Limb2`, `Share`, `DivWide`, `Cmp` (limb arithmetic), `AtTail`, `AtMid`, `At`, `AtTop`, `AtAny`
(`crowd_premium_quote_e6_at`), `Top` (`crowd_premium_quote_e6`), the instance `Inst` and the
headline theorems on the extraction `Head`. Axioms: `propext`, `Classical.choice`, `Quot.sound`
only, on the 174 theorems of the chain. Three library functions are modelled by hand (`TRUST.md`
section 3).

The nine new functions (`wide_product`, `div_wide_digit`, `div_wide`, `q64_ratio_floor`, `square_over`,
`point_value`, `backing_share`, `crowd_premium_quote_e6`, `crowd_premium_quote_e6_at`) are proven on
the release text; the census gives the column of each.


### At the release commit 5b65de6c (engine tree 35112c97): the helper functions of `accounting::{close, terminal}` and `oracle::{admission, caps, evidence}`

Thirty small functions that the same-outcome rewrites of the release introduced each have a
statement of their own, on every input, and a proof of their own: a specification written by hand
in plain Lean (what the function returns, each refusal with its code, each panic), the theorem that
the function as extracted from the program's text at 5b65de6c refines it, and a kernel-level axiom
audit (standard axioms only). Until now each was proven only inside the proof of the function that
calls it. Proven on a model extracted automatically from the Rust by an unverified translator; the
extractions are earlier ones whose files carry the release text (no new extraction; `TRUST.md`,
section 5, items 111 and 112). A refusal reads as its error code (`InvalidInstructionData` 2^32 + 1,
`InvalidAccountData` 2^32 + 2); a panic reads as Aeneas's failure: an index outside an array or a
slice as `arrayOutOfBounds`, an integer overflow as `integerOverflow`, a slice range outside its
slice as `panic`, a division by zero as `divisionByZero`. "usize maximum" is `Usize.max`, whatever
the platform's width (`TRUST.md`, section 5, item 115).

- `oracle::evidence`, the fourteen condition helpers of `evidence` (:189) and `snapshot_matches`
  (:269) (`Interface/EvidenceHelpers.lean`): `dual_shape` (:165), `ev_native_quiet_bad` (:216),
  `ev_point_bad` (:221), `ev_sampled_bad` (:226), `ev_floor_missing` (:237),
  `ev_band_unsupported` (:247), `ev_support_bad` (:252) and `ev_span_unsupported` (:257) return
  their term of `Spec/OracleEvidence.lean` and never panic; `ev_quiet_bad` (:231) and
  `ev_band_above` (:262) return `quietBadAt` and `bandAboveAt` of `Spec/EvidenceHelpers.lean`,
  refusing with `InvalidInstructionData` when the bytes they read pass the end of the record;
  `ev_floor_unbacked` (:242), `sm_converter_point` (:289), `sm_floor_differs` (:294) and
  `sm_sampled_differs` (:299) return `floorUnbackedAt`, `converterPointAt`, `floorDiffersAt` and
  `sampledDiffersAt`, and panic with an index outside a slice exactly where those are `none`.
- `flag_above_one` (:349) (`Interface/MemberFlags.lean`, `Spec/MemberFlags.lean`): whether one
  of the flag bytes `68 + 65 i`, `i < k`, of a membership record is above 1, read in order, with an
  index panic at the first flag byte past the record (`flagAboveOneAt`); on a record that holds
  them it is the `.any` of `recordOk` (`flagAboveOneAt_long`).
- `contributor_ring_slot_row` (:383) and `classic_live_depth_row` (:413)
  (`Interface/RingRows.lean`, `Spec/RingRows.lean`): an index panic when the row is not one of the
  geometry's ten, an integer overflow when the row's ring end (start + 944) passes the usize
  maximum, a range panic when the account is shorter; otherwise the row's step of the evidence,
  `ringSlotStep` and `depthStep` of `Spec/OracleEvidence.lean`.
- `layout_module` (:358) (`Interface/ModuleRow.lean`, `Spec/ModuleRow.lean`): the panics of its
  16-byte descriptor (row index, `o + 16` past the usize maximum, range), an index panic for a
  temporal kind from 7 on, a refusal (`InvalidAccountData`) for a module length that is not the
  kind's, an offset and a length of which exactly one is 0, or a block that does not start at the
  cursor, an integer overflow when the cursor plus the length passes the usize maximum; otherwise
  the cursor past the block (`moduleRowAt`). Where the row starts at `rowStart`, its kind is at
  most 6 and the sum stays inside the usize maximum, this is `moduleStep` of
  `Spec/OracleEvidence.lean` (`moduleRowAt_eq_moduleStep`).
- `layout_row` (:332) (`Interface/LayoutRow.lean`, `Spec/LayoutRow.lean`), on the whole geometry
  read as numbers (`Geom` of `Spec/OracleEvidence.lean`): an index panic when the row is not one
  of the geometry's, an integer overflow when `o + 16` passes the usize maximum; then the checks of
  `rowStep` in the program's order, each refusal with its code (an account shorter than the
  descriptor, `descriptorOk`, the compact DLMM descriptor, the error of `dualDescriptor`, a dual
  descriptor outside row 0 of a one-row feed, an account shorter than the record, `recordOk`); an
  integer overflow when the record's end or the externals count passes the usize maximum;
  otherwise row `r` keeps its start and gets the member count, its record offset is the cursor,
  the sysvar flag and the external count are added, and the cursor moves past the record
  (`layoutRowAt`).
- `oracle::caps::div_limbs` (:80) (`Interface/CapsHelpers.lean`, `Spec/CapsHelpers.lean`): the
  five limbs divided from the top with the remainder carried down, for every divisor and every
  remainder (the shift of the remainder by 64 bits wraps as in the Rust, each quotient limb keeps
  its low 64 bits), and a division by zero at a zero divisor (`divLimbsAt`).
- `oracle::admission::feed_depth_row` (:95) and `feed_depth_rows` (:78)
  (`Interface/FeedDepthRows.lean`, `Spec/FeedDepthRows.lean`): an integer overflow exactly when a
  row's ring end (`ringAt r + RING_LEN`) passes the usize maximum, for the loop the first such row
  reached before a refusal; otherwise `row` and `rows` of `Spec/OracleFeedDepth.lean`
  (`rowsAt_eq_rows`).
- `accounting::terminal` (`Interface/TerminalHelpers.lean`): `terminal_fee_quote_e6` (:390),
  `terminal_claim_exceeds` (:408) and `terminal_next_bad_debt` (:418) return (never panic) and
  read as `terminalFee`, `claimExceeds` and `nextBadDebt` of `Spec/TerminalFinalizePlan.lean`.
- `accounting::close` (`Interface/CloseHelpers.lean`): `owner_delta_loss_and_gross_credit`
  (:259), `live_close_liability` (:279), `remaining_positive_upper` (:298),
  `live_positive_atoms_required` (:334) and `live_close_fee_quote_e6` (:374) return (never panic)
  and read as `lossGross`, `liability`, `remainingUpper`, `positiveRequired` and `feeQuote` of
  `Spec/LiveClose.lean`: the statements of `Interface.LiveClose.Refines` for these five functions,
  without the planners.

Each statement holds on every input: no hypothesis on the inputs and none on the answer of another
function; a function called by one of these is read through its own proven statement. The proofs
are in a private overlay, one chain theorem per group, which the axiom check reads (`TRUST.md`,
section 1). Where an earlier proof held the fact only under bounds (a row start at `rowStart`; a
cursor, an externals count, an account length, a row index, a temporal kind or a divisor below a
limit; a record holding every flag byte), the bounds are removed: the cases they excluded are the
overflow, panic and wrap cases above, proven on the extracted bodies.

### At the release commit 5b65de6c (engine tree 35112c97): the helpers of `state/`

The release text moves parts of four checks into helper functions of `state/`: the seven checks
that `MarketSolvencyVNext::validate_intrinsic` makes, the three field decoders of
`MarketSolvencyVNext::decode`, the four checks of `PositionVNext::validate_intrinsic`, the five
status checks of `CrossAllocationVNext`, the eight lifecycle helpers of
`PositionAuthorizationLocatorVNext::decode` and the three late checks of
`OrderIntentVNext::encode`. Each of the 30 helpers has its own statement: a hand specification in
plain Lean, on every input, proven equal to the extraction of the helper's own text at 5b65de6c
(each extraction embeds only engine files that are, byte for byte, the blobs of 5b65de6c), with no
hypothesis on another function's answer. Nothing was extracted again for these statements: the
extractions are those of the release text already used for the callers.

- `Spec/SolvencyHelpers.lean`: `solvency_scalars_ok` (accounts.rs:762),
  `solvency_uninitialized_ok` (:776), `solvency_funded_ok` (:798), `solvency_side_ok` (:810),
  `solvency_secure_ok` (:824), `solvency_capacity_ok` (:839) and `solvency_phase_ok` (:851), each a
  boolean of the account's fields; their conjunction, in the order of the calls, is
  `Interface.AccountChecks.SolvencyOk` (`Spec.SolvencyHelpers.solvencyOk_eq_helpers`).
- `Spec/SolvencyDecoders.lean`: `decode_secure_reference` (:692), `decode_closeout_capacity` (:707)
  and `decode_loss_or_side` (:730), on every byte string: the part decoded, `None`, or
  `InvalidAccountData` (below 672, 768 and 632 bytes, for an unknown marker, a nonzero byte where
  the layout has zeros, a `ready` byte above 1, or a nonzero `long_entry_max` without the side
  marker). The decoded parts are read through injective readings.
- `Spec/PositionHelpers.lean`: `position_episode_flag_ok` (:1007), `position_episode_ok` (:1020),
  `position_forced_ok` (:1039) and `position_open_ok` (:1054); their conjunction with the zero
  remainder test is `Interface.AccountChecks.PositionOk`
  (`Spec.PositionHelpers.positionOk_eq_helpers`).
- `Spec/CrossHelpers.lean`: `ready_invalid` (cross.rs:195), `active_invalid` (:203),
  `reserved_invalid` (:211), `pending_return_invalid` (:220) and `swept_invalid` (:226); their
  disjunction is the status check of the cross allocation codec
  (`Spec.CrossHelpers.statusRefused_eq_helpers`).
- `Spec/MatcherHelpers.lean`: `closed_without_pending` (matcher.rs:581), `pending_invalid` (:586),
  `status2_invalid` (:597), `status3_invalid` (:602), `status45_invalid` (:607),
  `open_closed_invalid` (:612), `ts_without_slot` (:617) and `slot_without_terminal` (:622).
  `pending_invalid` is stated on every input, the short account included: `Ok(false)` without a
  pending close, `Ok(true)` for a status outside 2 to 5, `Custom(40)` (`VNextAccountLength`) when
  the account is shorter than 280 bytes, and otherwise the Rust disjunction of the zero test of the
  `u64` at byte 272 and the six other checks.
- `Spec/OrderHelpers.lean`: `OrderIntentVNext::nonce_domain_invalid` (orders.rs:359),
  `limit_reservation_invalid` (:365) and `close_trigger_invalid` (:375), for both values of their
  argument `limit`; at the argument `encode` passes (the kind is 1) they are the nonce, reservation
  and trigger checks of `Spec.OrderIntentCodec` (`nonceRefused_eq_helper`,
  `reservationRefused_eq_helper`, `triggerRefused_eq_helper`).

Seven of the 30 chains reach bodies that the extraction supplies for Rust `core` functions
(`TRUST.md`, section 3): `slice::Iter::all` (the three decoders, with `Option<&T>::copied` for
`decode_closeout_capacity`), `RangeInclusive::contains` (`solvency_scalars_ok`,
`solvency_secure_ok`), `TryFrom<i128> for u64` and `i64::unsigned_abs` (`position_open_ok`), and
`Option::and_then`, `Option::ok_or_else` and `Result::ok` (`pending_invalid`, through `u64_at`).
Each of these copies is proven equal to the shared model of the same function in `Shared/RustCore`,
so these seven rows count as proven with the mark "core models"; the other 23 reach no supplied
body.

### At the release commit 5b65de6c: the crowd premium with the program's closure, and where it goes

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

### At the release commit 5b65de6c: functions stated on a length or no-overflow premise, on every input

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

### At the program candidate d8a4d29f: functions added on 30/11

Each block below was written with the proof it describes, for the functions of one Rust module or
group; the census above counts them. Statements and hypotheses are in `TRUST.md` (sections 3 to 6).

#### The accounting functions with their conversions, `U256` operations, claim ring, margin, position and solvency encoders and ring applier

- The closeout refresh and the two terminal freezes with the conversion they call:
  `candidate_refresh_closeout_capacity_vnext`, `candidate_freeze_terminal_coverage_core_vnext`
  and `candidate_freeze_terminal_coverage_vnext` were extracted again with `quote_e6_floor_wide`
  not opaque, and their proofs build on that extraction. `Interface/QuoteCallers.lean` adds to
  their statements the answer of the conversion that `Interface/ConvertWide.lean` proves, and
  `Headline/QuoteCallers.lean` states the refresh's certificate and the freezes' terminal asset with
  the value `⌊backing · pLo · 10^6 / (scale · 2^64)⌋` (`TRUST.md`, section 5, item 50).
- `candidate_increase_position` with its three `U256` operations (`checked_mul_u64`,
  `div_rem_bounded`, `div_ceil_bounded`) not opaque: `Headline/IncreaseExact.lean` states the
  increase with no hypothesis on what they answer (item 51).
- `accounting::ring`: `checked_bucket_claim_total` (ring.rs:4), `apply_trader_ring_plan`
  (ring.rs:179) and `candidate_trader_claim_payout` (ring.rs:201) are proven, on an extraction
  from a copy of the source in which the claim total's `try_fold` over the two rings and the plan
  writer's `iter_mut().enumerate()` loop are loops over `0..50` by index (`TRUST.md`, section 4,
  item 7: Aeneas does not translate the first, and the Lean it generates for the second does not
  typecheck). `plan_trader_ring` and `advance_trader_ring`, proven at 3131d3ec, are proven on the
  same extraction. They are stated here (`Interface/RingClaim.lean`), with headline theorems
  (`Headline/RingClaim.lean`; item 52).
- `candidate_expire_settler_rewards` with the conversion and the margin encoder it calls: it was
  extracted again with `atoms_debit_ceil_wide` and `MarketMarginVNext::encode` translated, and its
  proofs build on that extraction, with the proof, behind `Interface/MarginCodec.lean`, that the
  encoder returns on every margin.
  `Interface/ExpireExact.lean` adds to its statements the debit's answer and the encoder's
  totality, and `Headline/ExpireExact.lean` states the expiry with no hypothesis: with a closed
  pool and pending rewards, the backing delta is
  `min(pending, min(⌈quote · scale · 2^64 / (pLo · 10^6)⌉, u64::MAX))` (`TRUST.md`, section 5,
  item 53).
- `candidate_reclassify_frozen_settler_rewards` and `candidate_enter_non_oracle_incident_vnext`
  with the margin encoder, on the same extraction: `Headline/MarginEncoder.lean` restates their
  headline theorems with no hypothesis on the encoder (item 54).
- The three bucket appliers and `candidate_enter_terminal_margin_vnext` with the ring applier and
  the margin encoder: they were extracted again with both translated, the ring applier being the
  one proven above. `Headline/BucketRing.lean` states that, on ring plans that are disabled or
  whose issue index is below 50, each applier writes the two rings that
  `Interface.RingClaim.applyPlan` gives on the bucket's rings and the plans, and that a plan whose
  issue index is outside the ring makes it panic; and the terminal entry with no hypothesis on
  the encoder (item 55).
- `terminal_finalize_economic_position` with the position encoder it calls: it was extracted
  again with `PositionVNext::encode` translated and `validate_intrinsic` modelled by hand, the model
  proven equal to the extraction of a
  rewritten form of its body (`TRUST.md`, section 4, item 8), over the extraction of the encoder on
  which
  `Interface/PositionCodec.lean` is proven, and that proof is copied.
  `Headline/TerminalFinalizeEnc.lean` states it on every position: it returns, refuses
  with `InvalidAccountData` a position whose locked fee is not 0 or 100 to 5,000 bps or which
  `validate_intrinsic` refuses, and otherwise answers as `Spec/TerminalFinalize.lean` (item 56).
- `candidate_funding_accrual_vnext` with the solvency encoder it calls: it was extracted again
  with `MarketSolvencyVNext::encode` translated and `validate_intrinsic` modelled by hand, the model
  proven equal to the extraction of a
  rewritten form of its body (`TRUST.md`, section 4, item 8), over the extraction of the encoder on
  which
  `Interface/SolvencyCodec.lean` is proven, and that proof is copied.
  `Headline/FundingAccrualEnc.lean` states it on every account, premium and target slot: it
  returns, refuses with `InvalidAccountData` an account that `validate_intrinsic` refuses or whose
  last joint observation `validate_common` refuses, and otherwise answers as
  `Spec/FundingAccrualM.lean` (item 57).
- `candidate_enter_terminal_observation_only_vnext` with the solvency encoder it calls on the
  account and on the candidate: it was extracted again in the same way, over the same extraction
  of the encoder. `Headline/TerminalEntryEnc.lean` states it on every account and observation: it
  returns, refuses with `InvalidAccountData` an account the encoder refuses, and otherwise answers
  as `Spec/TerminalEntryM.lean`, its candidate returned exactly when the encoder accepts it
  (item 58).
- `candidate_accept_joint_observation_secure_vnext` with the solvency encoder it calls on the
  account, on the candidate and on the commit: it was extracted again in the same way, over the
  same extraction of the encoder. `Headline/AcceptEnc.lean` states it on every input: it returns,
  refuses with `InvalidAccountData` an account the encoder refuses, and otherwise answers as
  `Spec/AcceptM.lean` on the bytes the encoder writes for the account and for the candidate,
  writing nothing exactly for an `Observe` whose candidate the encoder writes to the account's
  bytes, its commit returned exactly when the encoder accepts it (item 59).
- Fifteen of these functions are proven on a rewritten form of the Rust with the same outcome, not
  yet on the program's text: the claim total, the claim payout, the ring applier and the three
  bucket appliers (the two loops of `TRUST.md`, section 4, item 7), the closeout refresh, the two
  freezes, the position increase and the expiry (the `num::u256` limb loops, item 6), and the
  terminal finalize, the funding accrual, the observation-only entry and the joint-observation
  acceptance (the two `validate_intrinsic`, item 8). They count apart until the program carries
  these forms and the extractions are made again from its own source.

#### `state::accounts`, solvency, joint observation and position codecs

- The joint observation codec of `state::accounts`: `JointObservationVNext::encode`
  (`state/accounts.rs:437`), `decode` (`:467`), `is_zero` (`:502`) and `validate_common` (`:507`),
  translated from the extraction of the solvency codec at d8a4d29f (`--start-from` on the
  solvency encoder, the joint observation codec and every function the solvency decoder calls,
  `-sequential`, the two `validate_intrinsic` kept opaque; no refused body). They are proven for
  every observation and every input, and stated here (`Interface/SolvencyCodec.lean`), with
  headline theorems (`Headline/SolvencyCodec.lean`): `is_zero` tells whether every field is zero;
  `validate_common` accepts exactly an observation whose fields are all zero or to which none of
  its 18 refusals applies (`JoFail`: a zero hash, revision, slot, price or lower bound, a lower
  bound above the upper bound, slots out of order), and refuses the others with
  `InvalidAccountData`; the encoder returns on every observation, `Ok` of 256 bytes laid out field
  by field (`JoLayout`) exactly when `validate_common` accepts it, `InvalidAccountData` otherwise;
  the decoder returns on every input, gives back the observation whose bytes it reads when
  `validate_common` accepts it, and refuses every other input with `InvalidAccountData`; decoding
  the bytes the encoder writes gives back the observation, and encoding an observation the decoder
  returns gives back the input, byte for byte.
- The solvency account codec of `state::accounts`, from the same extraction:
  `MarketSolvencyVNext::encode` (`:541`) returns on every account, `Ok` of 768 bytes laid out field
  by field (`Layout`: the magic, the version 1, each field at its offset, the joint observation's
  256 bytes at 248, each optional part behind its 8-byte marker, every other byte zero) exactly
  when `validate_intrinsic` accepts the account and `validate_common` its last joint observation,
  `InvalidAccountData` otherwise. `MarketSolvencyVNext::validate_intrinsic` (`:721`) accepts
  exactly the accounts whose fields pass its checks, taken in the order of the Rust (`SolvencyOk`),
  and refuses the others with `InvalidAccountData`: so the encoder returns `Ok` exactly when the
  fields pass `SolvencyOk` and the joint observation is all zero or passes `validate_common`.
  `MarketSolvencyVNext::decode` (`:615`) returns on every input, gives back the account whose bytes
  it reads when both validations accept it, and refuses every other input with
  `InvalidAccountData`; decoding the bytes the encoder writes gives back the account, and encoding
  the account the decoder returns gives back the input, byte for byte. Charon passes the 2.5 GB
  cap on the body of the decoder, and Aeneas on the bodies of the two `validate_intrinsic` (`:721`,
  `:948`): these three are proven on the extraction of a copy of the source on which their bodies
  are written in forms the translators take, the checks grouped into Boolean functions in the
  order of the Rust and each match on an 8-byte marker written as `if` on the same comparisons
  (`TRUST.md`, section 4). That each form answers what its Rust body answers is read, and tested
  on 10 million inputs per body with no difference; it is not proven. In the extraction of the
  program, the encoders and the position decoder call a model of `validate_intrinsic` written from
  the Rust, which is proven equal to the extraction of the copy. Stated here
  (`Interface/SolvencyCodec.lean`, `Interface/AccountChecks.lean`), with headline theorems
  (`Headline/SolvencyCodec.lean`, `Headline/AccountChecks.lean`).
- The position codec of `state::accounts`: `PositionVNext::encode` (`:849`) and `decode` (`:893`),
  translated from their own extraction at d8a4d29f (`--start-from` on the two, `-sequential`,
  `validate_intrinsic` kept opaque and modelled from the Rust, as above; no refused body). The
  encoder returns on every position, `Ok` of 416 bytes laid out field by field (`Layout`:
  `pnl_remainder` is not stored, byte 413 holds the two flags) exactly when the locked fee is 0 or
  in 100..=5000 and `validate_intrinsic` accepts the position, `InvalidAccountData` otherwise.
  `PositionVNext::validate_intrinsic` (`:948`), on the extraction of the copy above, accepts
  exactly the positions whose fields pass its checks in the order of the Rust (`PositionOk`) and
  refuses the others with `InvalidAccountData`. The decoder
  returns on every input, gives back the position whose bytes it reads (with a zero
  `pnl_remainder`) when both checks accept it, and refuses every other input with
  `InvalidAccountData`; decoding the bytes the encoder writes gives back the position, and
  encoding a position the decoder returns gives back the input, byte for byte. Stated here
  (`Interface/PositionCodec.lean`, `Interface/AccountChecks.lean`), with headline theorems
  (`Headline/PositionCodec.lean`, `Headline/AccountChecks.lean`).
- What these theorems give the statements of other functions at d8a4d29f, where the two encoders
  are kept opaque. `MarketSolvencyVNext::encode` returns on every account: the hypothesis that it
  returns on the account, made by the statements of `candidate_funding_accrual_vnext`,
  `candidate_enter_terminal_observation_only_vnext`, `solvency_encodes_to` and
  `validate_live_inactive_unlatched_solvency`, and on the account and on the candidate by those of
  `candidate_accept_joint_observation_secure_vnext`, holds for the Rust function.
  `PositionVNext::encode` returns on every position: the statements of
  `terminal_finalize_economic_position`, made on every position whose encoding returns, cover
  every position, and those of the decrease, the plan and the increase, which hold whatever the
  encoder returns, can be read with its answer (`Ok` exactly when the fee check and the validation
  pass). Both encoders are proven on the extraction of their codec, with `validate_intrinsic` the
  model proven equal to the extraction of the copy; in the other extractions they stay Lean
  `opaque` constants, and the two are not composed in Lean.

#### `state::{reward, cross, orders}` byte codecs, `state::matcher` position readers

- The byte codecs of `state::reward`, `state::cross` and `state::orders` are proven on every
  input, each on its own extraction (`-sequential`), against a byte specification written
  from the Rust (`Spec/RewardCodec.lean`, `Spec/CrossBucketCodec.lean`,
  `Spec/CrossAllocationCodec.lean`, `Spec/OrderIntentCodec.lean`, with the little-endian values
  of `Spec/CodecBytes.lean`), and stated here (`Interface/RewardCodec.lean`,
  `Interface/CrossBucketCodec.lean`, `Interface/CrossAllocationCodec.lean`,
  `Interface/OrderIntentCodec.lean`), with properties (`Props/`) and headline theorems
  (`Headline/`) of the same names: `CloseRewardVNext::encode` and `CloseRewardVNext::decode`
  (reward.rs:30, :56), with the readers `read_array` and `read_u64` (:84, :93);
  `CrossBucketVNext::encode` and `CrossBucketVNext::decode` (cross.rs:69, :99);
  `CrossAllocationVNext::encode` and `CrossAllocationVNext::decode` (cross.rs:129, :178);
  `OrderIntentVNext::encode` and `OrderIntentVNext::decode` (orders.rs:209, :314), with `put16`,
  `put_i64`, `get16` and `get_i64` (:388, :398, :408, :426). Each `encode` returns, and never
  panics, the record's bytes (192, 256, 320 or 640) when its check passes, and
  `InvalidAccountData` otherwise; each `decode` returns, and never panics, the record read at its
  offsets when the input has the record's length, magic, version and zero bytes and the record
  read passes the check of `encode`, and `InvalidAccountData` otherwise. A record is read through
  the values of its fields; an `i64` field is written as its 64 bits. The readers and writers
  return exactly when their range is inside the data, with the little-endian bytes of the value;
  they are proven as the lemmas the codec proofs use, and have no statement of their own here.
  The reward and cross bucket codecs, with `read_array` and `read_u64`, are extracted from the
  d8a4d29f source as it is. The cross allocation and order intent codecs are proven on a
  rewritten form: their extraction (with `put16`, `put_i64`, `get16` and `get_i64`, whose bodies
  are the source's) is taken from the program commit 14ee7551 (on a branch from the program
  candidate edba36ea), whose source writes the five status checks of
  `CrossAllocationVNext::encode` and the three late checks of `OrderIntentVNext::encode` as
  `#[inline]` helper functions, the same expressions in the same order (`TRUST.md`, section 4):
  from the source as it is, Charon's control-flow reconstruction copies the rest of the `||`
  chain into each status-dependent `&&` group, and Aeneas needs more than the 2.5 GB cap.
- The two position readers of `state::matcher`, `PositionAuthorizationLocatorVNext::decode`
  (matcher.rs:547) and `PositionVNext::decode` (:588), are proven on a rewritten form, on every
  input, against `Spec/MatcherPositionCodec.lean`, through the statement of
  `Interface/MatcherPositionCodec.lean`, with its properties (`Props/MatcherPositionCodec.lean`)
  and headline theorems (`Headline/MatcherPositionCodec.lean`), on one extraction of the two
  (`-sequential`). Each returns, and never panics, the answer of the specification: the locator
  (the position) read at its offsets when the input passes the checks of the Rust (for the
  locator reader, with the status it is given), and otherwise the refusal of the Rust with its
  code (`Custom(40)` to `Custom(43)`). The extraction is taken from the program commit 14ee7551,
  whose source writes the two last groups of the locator reader's lifecycle condition
  (matcher.rs:553-561) as `#[inline]` helper functions taking the values already read, the same
  expressions in the same order (`TRUST.md`, section 4): from the source as it is, Charon's
  control-flow reconstruction copies the rest of the `||` chain into each status-dependent `&&`
  group (15.8 MB of LLBC, against 1.65 MB from 14ee7551).

#### `oracle::stored`

- `oracle::stored` (13 functions: `FreshnessMode::{flag, from_authenticated_flag}`, `age_bound`,
  `age_bound_for`, `live_age_bound`, `age_ok`, `persisted_cells`, `raw_slot`, and the readers
  `u16a`, `u32a`, `u64a`, `i64a`, `u128a`) is translated from its own extraction (`--start-from
  crate::oracle::stored`, with `caps::read` and `composite::is_csp`, which it calls), with no
  refused body and three hand models of library functions (`TRUST.md`, section 3). Aeneas stops on
  the `matches!(snapshot.get(107), …)` line of `raw_slot`; the extraction is taken from a copy of
  the source where that line is written with `snapshot.len() > 107 && matches!(snapshot[107], …)`,
  which returns the same value (`TRUST.md`, section 4); taken from the unchanged source, the
  extraction has the same definitions apart from the body of `raw_slot`. The program candidate
  88c321dd carries this form: the extraction taken again from its source is the same Lean text, so
  these functions are proven on the program's own text there. The 13 functions, the closure of
  `persisted_cells` (through `core::array::from_fn`) and the constants of the file are proven for
  every input against `Spec/OracleStored.lean`, and stated here (`Interface/OracleStored.lean`),
  with properties (`Props/OracleStored.lean`) and headline theorems (`Headline/OracleStored.lean`).
  No hypothesis, no opaque function.
- An observation is accepted by `age_ok` exactly inside its bounds: the oldest component slot is
  not 0 and not after the publication slot, the publication slot is not after the current slot, and
  the current slot is at most the policy age and at most the cap of the mode past the oldest
  component slot: 2 slots in Live mode, 8 in voluntary stored mode. Live acceptance implies
  voluntary stored acceptance.
- The freshness flag byte is 0 (Live) or 128 (voluntary stored); `from_authenticated_flag` reads
  bit 7 only, and reads a flag byte back as its mode.
- `persisted_cells` refuses (`InvalidInstructionData`) exactly when no cell is present, more than 3
  are, the mask names a cell outside the present ones, the topology bit `TOPOLOGY_STORED` (0x40) is
  set with a non-zero mask, or the mask names every present cell. Accepted: with the topology bit,
  every present cell is persisted and no other; with a zero mask and no topology bit, no cell; with
  a non-zero mask, a strict, non-empty subset of the present cells. Two accepted inputs with the
  same present cells and the same answer have the same topology bit and the same mask (one encoding
  per answer).
- `raw_slot` reads the u64 at byte 112 of a snapshot that starts with `MIMIRCSP`, else at byte 140
  when byte 107 exists and is 1, 5, 6 or 7, else at byte 116; it refuses
  (`InvalidInstructionData`) exactly when the snapshot ends before those 8 bytes, so never on a
  snapshot of 148 bytes or more.
- The six evidence flags (`FLAG_QUIET`, `FLAG_SAMPLED`, `FLAG_FLOOR`, `FLAG_SUPPORT`,
  `FLAG_CONVERTER`, `FLAG_POINT`) are the bits 0 to 5 of one byte; `TOPOLOGY_STORED` is bit 6 and
  `RETAINED_EXIT_TOPOLOGY` bit 5 of the topology byte; the constant assertion
  `VOLUNTARY_STORED_MAX_AGE_SLOTS <= 8` holds.

#### `oracle::composite`, and `layout` and `classic_live_depth` of `oracle::evidence`

- `oracle::composite` (17 functions: `Layout::{row, ring_at}`, `layout`, `membership_len`, `bad`,
  the readers `a32`, `u16a`, `u64a`, `u128a`, `classify_degraded`, `component_span_ok`,
  `snapshot_age_ok`, `conversion_feed_id`, `identity`, `is_csp`, `notice_kind`, `facts`) is
  translated from its own extraction (`--start-from crate::oracle::composite`; it brings
  `stored::age_bound_for` and `stored::age_ok`, which `snapshot_age_ok` calls), with no refused body
  and twelve hand models of library functions (`TRUST.md`, section 3). Aeneas refuses three bodies
  of the program's text: `layout` and `identity` ("Arrow types are not supported yet", at
  `ok_or_else(bad)` on an `Option` of a borrow) and `classify_degraded` ("Could not match the
  contexts", at `matches!(data[319], 0 | 2)` in a match guard). The extraction is taken from the
  program's source with the four `ok_or_else(bad)` written `ok_or_else(|| bad())` and the `matches!`
  written `(data[319] == 0 || data[319] == 2)`: a form that the program candidate 88c321dd carries
  (`TRUST.md`, section 4): taken again from 88c321dd's source, the extraction is the same Lean text.
  Taken from the text of edba36ea, the extraction has the same definitions apart from those three
  bodies and the four closures the form adds. The 17 functions are proven against
  `Spec/OracleComposite.lean` and stated here (`Interface/OracleComposite.lean`), with properties
  (`Props/OracleComposite.lean`) and headline theorems (`Headline/OracleComposite.lean`): 13 on the
  text of edba36ea, and the 17 on the text of 88c321dd, which carries the form of `layout`,
  `identity`, `classify_degraded` and `conversion_feed_id` (which calls `layout`). No hypothesis, no
  opaque function.
- Domains: `layout`, `component_span_ok`, `snapshot_age_ok`, `conversion_feed_id`, `identity`,
  `is_csp` and `notice_kind` for every input; `Layout::row` and `Layout::ring_at` when the offset
  fits a `usize`; the readers when the end offset fits a `usize`; `membership_len` on descriptors of
  16 bytes or more and `facts` on snapshots that hold the bytes it reads (168 for a composite, 258
  otherwise): both index the data directly. `classify_degraded` is proven on every account except
  the accounts of at most 109 bytes that pass its header test (`MIMIRCSP`, u16 0 at 8, u16 720 at
  10), on which it panics, which is proven too: it reads byte 109 before its length test.
  Outside these domains, each of these functions is stated too
  (`Interface/OracleCompositeTotal.lean`): an overflow stop for `Layout::row`, `Layout::ring_at` and
  the readers, an index stop for `membership_len` and `facts`.
- `layout` accepts exactly an account with a byte 109 (the component count `n`) of 1 to 5, the 32
  header bytes at `598 + 160n` inside it and a header version byte (header byte 29) of 0 or 1; every
  other account is refused with `InvalidAccountData`. Version 0 has the row stride 1,145 and the
  ring
  offset 601, version 1 has 1,589 and 1,045. Component row `r < n` starts at `670 + 160n + stride·r`
  and its ring `ring` bytes later; the converter region starts where the `n` component rows end;
  converter row `k` starts `1,797 + 944k` bytes into it, its ring 400 bytes after the row.
- `classify_degraded` answers 0, 1 or 2 or refuses with `InvalidAccountData`: 0 for a header-valid
  account of at least `320 + 80n` bytes with bytes 104 and 105 equal to 0 and 4 and bytes 314 to
  319 zero; for bytes 1 and 5 with the carry condition (u16 at 316 inside the mask 0x039f, byte 318
  non-zero, byte 319 0 or 2, bytes 216 to 247 zero), 2 when byte 319 is 2, the u64 at 152 is 0 or
  one of the u128 at 168, 184, 200 is 0, else 1.
- `component_span_ok` answers `true` exactly when there is at least one component, every component
  slot (u64 at `360 + 80j`) is inside the snapshot, non-zero and between `oldest` and `published`,
  and `published − oldest ≤ max_span`; it refuses (`InvalidAccountData`) exactly when, before any
  zero slot, a component slot lies outside the snapshot.
- `snapshot_age_ok` refuses a snapshot of fewer than 144 bytes. With `P` the publication slot (u64
  at 112), `O` the oldest component slot (u64 at 136), `A` and `C` the publication and component
  ages
  of the CFC image (u16 at 120 and 122): class 0, not carried, is `true` exactly when
  `stored::age_ok` holds with the bound of the mode (`O ≠ 0`, `O ≤ P ≤ slot`, `slot − O` within the
  policy age and 2 slots live or 8 stored) and every component slot lies in `[O, P]` with
  `P − O ≤ 2`; another class, not carried, exactly when `A` and `C` are non-zero, the publication is
  live and at most `A` slots old, `0 < O ≤ P`, `slot − O ≤ C`, and every component slot lies in
  `[O, P]` with `P − O ≤ C`; carried, exactly when the class is 1, `A` and `C` are non-zero,
  `0 < O ≤ P ≤ slot` and every component slot lies in `[O, min(P, O + C)]`.
- `facts` copies 11 bytes of the snapshot in the preimage order (for a composite: bytes 164 to 167,
  the confidence and the dispersion, two zeros, byte 109, two zeros, bytes 106 and 110); it computes
  nothing. `oracle::composite` forms no price and combines no confidence or dispersion: the
  composite price, its confidence and its dispersion are read from the authenticated snapshot.
- `oracle::evidence::layout` (evidence.rs:225) and `oracle::evidence::classic_live_depth`
  (evidence.rs:272) are proven against `Spec/OracleEvidence.lean` on a rewritten form of their Rust
  (`TRUST.md`, section 4): Aeneas refuses the program's text of both bodies and of
  `dual_descriptor`, which `layout` calls. In the form, the bodies of their loops are moved into
  functions and the `matches!` of `dual_descriptor` into a function `dual_shape`, and the program
  candidate 88c321dd carries this form, with one change of text: `layout_row` tests the member flags
  of a membership record with the loop `flag_above_one` (evidence.rs:349) in place of `.any(…)`. On
  the extraction taken again from 88c321dd's source both functions are proven again, the loop
  returning the `.any` over the member flags (`flag_eq`). The extraction of `oracle::evidence` on
  that form is copied, with its namespace renamed, in the private overlay. Their statements are
  `RefinesLayout` and `RefinesLiveDepth` of `Interface/OracleEvidence.lean`, taken together as
  `Refines` in `Interface/OracleEvidenceLayout.lean`, proven by the model of the private overlay, with
  properties (`Props/OracleEvidenceLayout.lean`) and headline theorems
  (`Headline/OracleEvidenceLayout.lean`). No hypothesis, no opaque function.
- Domains: `layout` on at most 10 rows in all (`n` rows of the feed and `s` of its converter, the
  ten
  slots of the geometry) and an account of at most 10 MiB; `classic_live_depth` on an account of 651
  bytes to 10 MiB whose bytes 649 and 650 (the `n` and `s` it reads) add up to at most 10. On its
  domain each function returns, never panics, and gives the specification's answer.
- `layout` reads each of the `n + s` rows (row `r` at `1558 + 944r` for the feed's rows; the
  converter's block at `1558 + 944n`, its rows 1,797 bytes into it): the row's 16-byte descriptor,
  then its membership record, the records following one another from the end of the rows, then the
  rows' module blocks after the records. It refuses with `InvalidAccountData` a row whose descriptor
  or record fails the checks of the specification or does not fit in the account, a module block
  whose length is not the one of its row's temporal kind, or whose offset is not 0 for an empty
  block or not where the records and the blocks before it end for another, and an account that does
  not end exactly where the records and the blocks end. An accepted geometry has the `n + s` rows at
  these offsets, the converter at `1558 + 944n`, and empty slots from `n + s` to 9.
- `classic_live_depth` takes the layout of the account with `n` = byte 649 and `s` = byte 650, then
  reads the ring of each of the feed's `n` rows (544 bytes, from 400 bytes after the row's start).
  It refuses (`InvalidAccountData`) a ring index (byte 48) of 64 or more; skips a ring whose bit
  (`2^index`) is not in the mask (u64 at 294 of the account); refuses a ring whose bit was seen
  before, that does not open with `MIMIRRNG`, whose newest slot (u64 at 64) is not the u64 at 116 of
  the account, or whose value (u128 at 112) is 0; then refuses a mask of 0 or bits seen other than
  the mask. Otherwise it returns the least value of the rings read, from 1 to `2^128 − 1`. `#print
  axioms` on the 44 theorems of the private overlay (for `oracle::composite`: the 21 equalities of
  the overlay) and on the 23 of the private overlay (for `layout` and `classic_live_depth` of
  `oracle::evidence`: the two equalities of the overlay with their row and loop lemmas, the three
  theorems of its instance, the 6 headline theorems and the 4 properties they use) lists `propext`,
  `Classical.choice` and `Quot.sound` only. Builds, one module per `lake build`: 695 MB
  (`Headline.OracleEvidenceLayout`) to 2,007 MB. #### `oracle::{caps, route, admission, liveness}`
  Proven on a model extracted automatically from the Rust by an unverified translator (Charon and
  Aeneas), against hand specifications (`Spec/`), stated in `Interface/`, with headline theorems
  (`Headline/`). No hypothesis is declared and no function of these models is kept opaque. Six of
  the 21 are proven on a rewritten form of the source that the program does not carry yet, with the
  same outcome on every input (argued from the text, not proven; `TRUST.md`, section 4):
  `caps::sampled_floor_usdc`, `caps::overlap`, `route::generation`, `admission::feed_depth_usd` and
  `admission::live_cap` (extracted with `evidence::classic_live_depth` and `evidence::layout`, which
  `feed_depth_usd` calls, from the form of `oracle/evidence.rs` on which
  `Interface/OracleEvidence.lean` is proven), and `route::activation_depth_quote_e6` (the
  `num::u256` loops written over `0..4`). The 15 others are proven on the unchanged source. The
  program candidate 88c321dd carries the forms of the first five: their extractions taken again from
  its source have the same definitions (apart from `oracle::evidence::layout_row`, which tests the
  member flags with the loop `flag_above_one`), the proofs run again on them, and these five are
  proven on the program's own text there.

- `oracle::caps` (`Headline/OracleCaps.lean`, `Headline/OracleCapsSampled.lean`). The readers
  `u16a`, `u64a`, `i64a`, `u128a` return the little-endian value of their 2, 8, 8 (bit pattern) or
  16 bytes when these are inside the data, and `InvalidInstructionData` otherwise; `bad` is
  `InvalidAccountData`. The live caps apply exactly to the point mode 3 and the dual mode 5; the
  live market cap is `10 × depth`, saturating at `u128::MAX`, never below the position cap
  `3 × depth`; the secure caps are `25 ×` and `35 ×` the floor (saturating), the position cap at
  most the shared cap; `point_caps` gives the secure caps exactly with the secure lift and the
  sampled caps (at most a tenth and a quarter of the floor) otherwise. `span` returns both clocks
  as `u32` exactly when both fit and refuses otherwise; `meet` of two intervals is
  `(max start, min end)`.
- `caps::sampled_floor_usdc` returns `⌊F · L · 10^6 / (10^d · 2^64)⌋` when `d ≤ 18`, `L ≠ 0` and
  the products fit (`F · L · 10^6 < 2^256`, quotient below `2^192`), and `InvalidAccountData`
  otherwise, never panicking; at six decimals and the unit price `2^64` it is the floor itself.
- `caps::overlap` refuses, always with `InvalidAccountData`, exactly on a sampled leg set with a
  real leg without support or a common support missing, inverted or shorter than 120 s; an
  unsampled leg set is never refused; an accepted sampled leg set returns a common support of at
  least 120 s inside the interval of every leg that is not `POINT`; legs all `POINT` give `POINT`.
- `admission::feed_depth_usd` and `admission::live_cap` are stated on every account, with the live
  depth composed and no premise on an answer of `classic_live_depth`: on an account of at most 650
  bytes, or with row counts (bytes 649 and 650) adding up to more than 10, the three functions fail
  with an index out of bounds (`classic_live_depth` reads byte 649 or 650 out of range, or its
  `layout` writes row 10 of a 10-row array: a panic, not a refusal); on every other account, of
  any length, they return their specifications of the live depth `classicLiveDepth` of the account
  (`RefinesTotal` of `Interface/OracleEvidenceTotal.lean` against `classicLiveDepthTotal`; up to
  10,485,760 bytes also `Interface/OracleFeedDepthDomain.lean`). On those accounts,
  `feed_depth_usd` passes on a refusal of the live depth, refuses when a counted row's completed
  window is not ready
  (`WINDOW_NOT_READY` when that row is the first refusing row); every refusal is listed with its
  code and condition (a refusal of the live depth, the first refusing row, then a quotation in
  neither 6 nor 9 decimals with the snapshot flag, a refused conversion), and each of those
  conditions refuses with that code; a missing configuration or a missing lower bound never follows
  an accepted live depth (the layout it accepts ends at the end of the data, after both); an
  accepted 6-decimal depth is at most the live depth and at most the completed depth of every
  counted row; a 9-decimal (SOL-quoted) depth is the conversion through the snapshot's lower bound.
  `live_cap` is `min(d · multiple / 10^4, 5 · 10^10)` (2,500 bps for one counted row, else 10,000),
  so never above `5 · 10^10`; it refuses exactly on a refusal of `feed_depth_usd` at minimum end
  slot 0 (same code) or, with `InvalidAccountData`, when `d · multiple` leaves 128 bits.
- `route::generation` returns the 8 bytes at 512..520 when the account has 520 bytes or more, and
  `InvalidAccountData` otherwise. `route::activation_depth_quote_e6` refuses with `OutOfEnvelope`
  exactly when the seed, the low price or the normalized cap is zero or the collateral decimals
  are outside 6..9; otherwise it returns `min(⌊value · 5000 / 10000⌋, cap)` with `value` the
  seed's quote value at the low price, never panicking, so at most the cap and at most half the
  value, monotone in the seed and in the price.
- `oracle::liveness` (`Headline/OracleLiveness.lean`): `classify` never panics; it answers
  `Malformed(Header)` without a valid header (512 bytes, magic `MIMIRSNP`, version 0, length field
  512), `Fresh` exactly on a valid header with status byte 104 zero and zero liveness bytes
  156..188, `Malformed(LivenessVersion)` when those bytes are not zero, and otherwise the answer of
  `validate_degraded`, whose 16 rules are checked in the Rust order, a refusal `r` being
  `Malformed(r)`. A `Degraded` answer has price state 1 or 2, a nonzero condition, `0 < since ≤`
  the published slot, a carried slot not after it, a carried shape and the interval
  `0 < lower ≤ price ≤ upper`, its fields being those bytes; a `Cold` answer has a zero carried
  slot, no price, a nonzero condition and a nonzero plan hash. `t2` holds exactly on a `Degraded`
  answer without a price published at the current slot and not after the current unix time.

#### `state::accounts`, the margin and owner bucket codecs

- The margin account codec of `state::accounts`: `MarketMarginVNext::encode` (accounts.rs:328),
  `MarketMarginVNext::decode` (:359) and `MarketMarginVNext::validate_intrinsic` (:409), on the
  extraction `MmCodec` of the margin codec at edba36ea (the engine tree of d8a4d29f), copied by
  namespace, no text changed, with the hand model of `Option::and_then` (`TRUST.md`, section 3).
  They are proven for every input against `Spec/MarginCodecM.lean`: `validate_intrinsic` accepts
  exactly the margins of `validate` and refuses the others with `InvalidAccountData` or, when the
  seed, allocated user atoms, backing and claims payable do not fit `u64` together,
  `ArithmeticOverflow`; `encode` returns on every margin, the 256 bytes of `layout` when
  `validate_intrinsic` accepts it and its refusal otherwise; `decode` returns a margin exactly on
  256 bytes that pass `LayoutOk` and whose fields pass `validate`, and reads the fields at the
  offsets of `layout`. They are stated here (`Interface/MarginCodec.lean`, with
  `free_user_atoms_total`), with headline theorems (`Headline/MarginCodec.lean`).
- The owner bucket codec of `state::accounts`: `OwnerBucketTraderVNext::encode_with_role`
  (accounts.rs:1027), `encode` (:1017, role 1) and `encode_cross` (:1022, role 2),
  `decode_with_role` (:1087), `decode` (:1077, role 1) and `decode_cross` (:1082, role 2), the ring
  writer `write_u64_array` (:1348) and the ring reader `read_u64_array` (:1268), on their own
  extraction at edba36ea (from the bucket's encoders and decoders, `-sequential`, no engine function
  opaque). Aeneas translates the writer's loop over `iter().enumerate()`; the Lean it generates for
  the reader's loop over `iter_mut().enumerate()` does not typecheck against the Aeneas library, and
  the reader is a hand model of its loop (`TRUST.md`, section 4, item 18). They
  are proven for every input against `Spec/BucketCodecM.lean`: `encode_with_role` returns on every
  bucket and role, the 1,136 bytes of `layout` with the magic of the role (`bkttrv16` for role 1,
  `bktcrv16` for role 2) on a bucket that passes `Valid` (at most one open unsettled position, both
  cursors below 50 and each equal to its maturity slot modulo 50) and a role 1 or 2, and
  `InvalidAccountData` otherwise; `decode_with_role` returns a bucket exactly on 1,136 bytes that
  pass `LayoutOk` for the magic of a role 1 or 2 (the magic, version 1, the role at byte 9, four
  runs of zero bytes, the count and cursor checks), and `InvalidAccountData` otherwise. Where the
  400 bytes of a ring fit inside the slice, the reader returns the 50 little-endian values there and
  the writer writes the 8 little-endian bytes of each cell there, every other byte unchanged; where
  they do not fit, both return `InvalidAccountData`, the writer after writing the cells that fit.
  They are stated here (`Interface/BucketCodec.lean`), with headline theorems
  (`Headline/BucketCodec.lean`).

#### `state::accounts`, byte writers, readers and checks

- The byte writers, readers and checks of `state::accounts` (20 functions): `write_bytes`,
  `write_u8`, `write_u16`, `write_i16`, `write_u32`, `write_u64`, `write_i64`, `write_u128`,
  `write_i128`, `write_array32`, `write_u192`, `encode_header`, `encode_prefix`, `read_i16`,
  `read_i64`, `read_i128`, `read_u192`, `require_zero`, `decode_header` and
  `U192VNext::is_zero` are translated from their own extraction (`--start-from` on the 20,
  `-sequential`, no opaque function, no refused body; Charon 313 MB, Aeneas 88 MB) and proven
  for every input against `Spec/AccountsWrite.lean` (`TRUST.md`, section 5, item 73). A writer
  returns `Ok` with its bytes at its offset and every other byte unchanged when
  they fit inside the output, and `InvalidAccountData` with the output unchanged otherwise;
  `write_u192`, `encode_header` and `encode_prefix` write their pieces in order and stop at the
  first one that does not fit. A reader returns the little-endian value of its bytes (for
  `read_i16`, `read_i64` and `read_i128` the number whose two's complement it is) when they are
  inside the input, and `InvalidAccountData` otherwise. `require_zero` accepts a range inside the
  input whose bytes are all zero, `decode_header` an input of the given length that starts with
  the magic and the layout version 1. They are stated here (`Interface/AccountsWrite.lean`), with
  headline theorems (`Headline/AccountsWrite.lean`).

#### `oracle::frontier`

- `oracle::frontier` (15 functions: the readers `u16a`, `u32a`, `u64a`, `zero`, the rule check
  `need`, `kind_of`, the decoders `decode_f1` and `decode_o1`, the checks `validate_f1`,
  `validate_o1`, `validate_frontier`, `deep_slots_ok`, `reader_block_ok`, `has_f1` and
  `validate_witness`) is translated from its own extraction, with no refused body and hand models of
  library functions (`TRUST.md`, section 3). Aeneas refuses the body of `validate_f1` (an early
  return inside the loop over the kind codes) and the Lean it generates for the loop of `decode_f1`
  (over `kinds.iter_mut().zip(nib).take(n)`) does not typecheck; the extraction is taken from a copy
  of the source where these two loops are written in a form that returns the same answers
  (`TRUST.md`, section 4); taken from the unchanged source, the extraction has the same definitions
  apart from these two functions and the iterator instances of the second loop. The program
  candidate 88c321dd carries this form: the extraction taken again from its source is the same Lean
  text, so these functions are proven on the program's own text there. The 15 functions are proven
  against `Spec/OracleFrontier.lean` for every input, `validate_f1`, `validate_o1` and
  `validate_witness` on snapshots of at least 253, 430 and 302 bytes (the 512-byte snapshot
  `validate_frontier` passes to the first two), and the three readers inside the data; outside these
  lengths and the data, the readers, `validate_f1`, `validate_o1` and `validate_witness` are stated
  too (`Interface/OracleFrontierTotal.lean`, `Interface/OracleFrontierWitnessTotal.lean`); stated here
  (`Interface/OracleFrontier.lean`), with properties (`Props/OracleFrontier.lean`) and headline
  theorems (`Headline/OracleFrontier.lean`). No hypothesis, no opaque function in any statement.
- Each check answers the first rule that fails, in the order of the code, as a list of rules with
  their conditions (`f1Checks`, `o1Checks`, `witnessChecks`, `frontierChecks`): a check refuses
  with a rule exactly when that rule's condition is false and every earlier one holds, and accepts
  exactly when all hold (`F1Rules`, `O1Rules`, `WitnessRules`); the 25 rule names are distinct
  `&'static str` values, so the extracted answer names the failing rule exactly.
- `validate_frontier` refuses `not-fresh` exactly on a snapshot that is not 512 bytes or whose
  byte 104 is not 0; it is the chain of its rules (`frontierChecks`); on a fresh snapshot it
  accepts, by source (byte 107): on sources 5 and 6 a zero block 156..188 (on source 6 with a zero
  floor 456..472) or the F1 tag `0x81` with `validate_f1` accepting; on source 1 a zero block or
  the O1 tag `0x82` with `validate_o1` accepting; on source 7 a zero block; any other source.
- What a valid F1 block guarantees to its readers: on a snapshot that `validate_frontier` (or the
  reader dispatch `reader_block_ok`) accepts and `has_f1` recognizes, `decode_f1` never returns
  `None`: every code read has a kind, the record holds the fields at their offsets and the kinds
  of the `n` codes then zeros; `n` (byte 185) is 1 to 5 and equals byte 252; each kind is 0-7, 9,
  10 or 0x81-0x83; the eligibility code is 0 or 1; the wire age is positive; the slot lag is below
  the slot at 116 and the slot minus the lag is at most the slots at 140 and 148; the support is
  not the point support (`u32::MAX` twice); never both a prepared kind (1-3) and an execution kind
  (0x81-0x83); a quiet basis has a quiet kind (4-6), a band or close the sampled kind 9, a time lag
  a quiet or sampled kind; on source 5 no kind is 9 or 10 and some kind is not 0; on source 6 some
  kind is 9 and none is 10.
- What a valid O1 block guarantees: `decode_o1` returns the bind tag and a positive wire age, the
  counts at 185, 252 and 429 are 1, and the mask at 294 is one bit among 1, 2, 4, 8, 16; a witness
  that `validate_witness` accepts against it has an index below 5 with the mask `2^index`.
- `decode_f1` returns no record exactly when the snapshot is not 512 bytes, its tag is not `0x81`,
  or one of its first `min n 5` codes has no kind; `decode_o1` exactly when the snapshot is not
  512 bytes or its tag is not `0x82`.
- A code has no kind exactly when it is 8 or above 13; `deep_slots_ok`, `reader_block_ok` and
  `has_f1` hold exactly on their byte conditions.

#### `oracle::evidence`

- `oracle::evidence` (12 functions: `membership_len`, `dual_descriptor`, `compact_dlmm_descriptor`,
  `dual_decision`, `evidence`, `snapshot_matches`, `classic_converter_at`, `classic_converter_leg`,
  `degraded_converter`, `contributor_ring_slot`, `layout`, `classic_live_depth`) is translated from
  its own extraction (`--start-from` on each of the 12 functions), with no refused body and 16 hand
  models of library functions (`TRUST.md`, section 3). On the unchanged source, Charon's output goes
  above the 2.5 GB cap of this repository's runs (in the long refusal conditions of `evidence` and
  `snapshot_matches`, Charon copies the rest of the body once per false exit of each compound term),
  and Aeneas refuses the bodies of `dual_descriptor` ("Could not match the contexts") and of the
  three functions with a loop ("Returns inside of nested loops are not supported yet", "Early
  returns inside of loops are not supported yet"); two of them also pass `bad` to `ok_or_else`, the
  construct on which Aeneas stops in `oracle::composite` ("Arrow types are not supported yet"). The
  extraction is taken from a copy of the source with seven forms that keep the same expressions in
  the same order: a `matches!` moved into a function, the long conditions written as one test per
  `||` term with their compound terms in functions, the loop bodies in functions with the loop
  stopping at the first error, and `ok_or_else(|| bad())` (`TRUST.md`, section 4). The program
  candidate 88c321dd carries these forms, with one change of text: `layout_row` tests the member
  flags of a membership record with the loop `flag_above_one` (evidence.rs:349) in place of
  `.any(…)`. The extraction taken again from its source has the same definitions apart from
  `layout_row` and the new `flag_above_one`, with 15 hand models (no `Iterator::any`); the proofs
  run again on it, so these functions are proven on the program's own text there.
- The ten functions `membership_len`, `dual_descriptor`, `compact_dlmm_descriptor`, `dual_decision`,
  `evidence`, `snapshot_matches`, `classic_converter_at`, `classic_converter_leg`,
  `degraded_converter` and `contributor_ring_slot` are proven against `Spec/OracleEvidence.lean` on
  the domains below, and stated here (`Interface/OracleEvidence.lean`: the eight fields of
  `Refines`, `RefinesDegraded` and `RefinesRingSlot`), with properties (`Props/OracleEvidence.lean`)
  and headline theorems (`Headline/OracleEvidence.lean`). No hypothesis, no opaque function.
- `layout` and `classic_live_depth` are stated in `Interface/OracleEvidence.lean` (`RefinesLayout`:
  at most 10 rows in all, on an account of at most 10 MiB; `RefinesLiveDepth`: an account of 651
  bytes to 10 MiB whose bytes 649 and 650 add up to at most 10); this block does not cover their
  proofs.
- Domains: `dual_descriptor`, `compact_dlmm_descriptor`, `classic_converter_at`,
  `classic_converter_leg` and `degraded_converter` for every input; `membership_len` on descriptors
  of 16 bytes or more; `dual_decision` on records of 8 bytes or more; `evidence` and
  `snapshot_matches` on records of 80 bytes or more and snapshots of 472 bytes or more;
  `contributor_ring_slot` on at most 10 rows (the rows of a `Geometry`) whose rings (the 944 bytes
  from each row's start) lie inside the account. On its domain each function returns and never
  panics.
- `evidence` refuses with `InvalidAccountData` a record for which one of sixteen conditions holds:
  the counts are not `0 < effective ≤ k ≤ configured`; the oldest ring slot is 0, after the current
  slot or more than the age bound before it; bytes 46 and 47 are not zero; or one of the conditions
  on the native quiet, point, sampled and quiet flags, the floor and the support, each stated
  plainly in `Props/OracleEvidence.lean`. Otherwise it refuses a stale band (a sampled band or
  close, or a quiet band, above the confidence bound) with `OrderStalePrice` (111), and then a
  support whose start or end does not fit `u32` with `InvalidAccountData`. Every other record is
  accepted, with its floor (none when 0) and its support (the point tag `(2^32 − 1, 2^32 − 1)` for a
  point).
- `snapshot_matches` accepts exactly when none of fourteen conditions holds, and otherwise refuses
  with `InvalidAccountData`: the snapshot's revision, slot, source count, effective count, venue
  count and correlation count must be the record's; its attacker count at most the record's
  effective count; its source kind (6 sampled, 7 point) must agree with the record's flags (the
  sampled test outside a converter only); a converter's snapshot is not a point; the floor must be
  the record's when it is checked; the lower bound is not 0 and the price lies between the bounds.
- The embedded converter: `classic_converter_at` refuses an account without byte 650 or with that
  byte 0, and otherwise returns `1558 + 944 · n` (`n` = byte 649), the start of the converter block
  after the rows. `classic_converter_leg` refuses with `Account` an account without that block, its
  325-byte configuration or its 512-byte snapshot at `+1285`, and with `Price` a converter whose
  lower bound is 0 or whose snapshot price lies outside its bounds; an accepted leg carries that
  price, the cap (`2^128 − 1` for a live point, otherwise the sampled position cap of the
  converter's floor), the configuration revision, the snapshot's publish time, confidence and
  dispersion, and the economic-floor flag. `degraded_converter` refuses with `InvalidAccountData` an
  account without the block or its 512-byte snapshot, and a snapshot for which one of seventeen
  conditions holds (magic, feed, status, source, revision, its slot against the publication slot,
  the carried slot and the age bound, the window end slot, the valid-until slot, floor, quote mint,
  bounds and price); otherwise it returns the requested feed with the snapshot's revision, slot,
  valid-until slot, bounds and floor, without support.
- `contributor_ring_slot` refuses with `InvalidInstructionData` a snapshot of fewer than 302 bytes
  (no source mask, u64 at 294). It then reads the rows in order and refuses with
  `InvalidAccountData` at the first contributing row (its ring's bit, `2^i` for the ring's index `i`
  at byte 48, is in the mask) whose bit was already seen, whose ring (544 bytes from the row's start
  `+ 400`) does not open with `MIMIRRNG`, or whose newest slot (u64 at 64 of the ring) is 0 or after
  the current slot; then it refuses a mask of 0, bits seen other than the mask, or a number of bits
  seen other than the snapshot's source count (byte 252). In an accepted answer `(all, oldest)`,
  `all` is at most every row's newest slot and `oldest` at most every contributing row's newest
  slot.

`#print axioms` on the 85 names of the private overlay (for each of the ten functions: its
equalities in the overlay, the instance `refines`, `refines_degraded` or `refines_ring_slot`, and
its theorems of `Props/OracleEvidence.lean` and `Headline/OracleEvidence.lean`) lists nothing beyond
`propext`, `Classical.choice` and `Quot.sound`. Builds, one module per `lake build`: 705 MB to 1,978
MB; Aeneas: 2,142 MB.

#### `accounting`, the functions of `accounting/mod.rs`

- The 11 other functions of `accounting/mod.rs` (`validate_maintenance_liquidation_vnext`,
  `require_same_binding`, `LiveLiabilityCandidate::store` and the eight error constructors
  `profile_error`, `ledger_error`, `sequence_error`, `allocation_error`, `conservation_error`,
  `overflow_error`, `underflow_error`, `coverage_refused`) are translated from their own extraction
  (`--start-from` on the 11, with `-sequential` and the `--opaque` list of the conversions'
  extraction, from the copy of `TRUST.md`, section 4, item 6; Charon 303 MB, Aeneas 217 MB, no
  refused body). Its declarations that the conversions' extraction also holds (68, among them
  `quote_e6_floor_wide`, `U256::try_u64` and `From<MathError> for EngineError`) are the same text,
  so the proofs of `quote_e6_floor_wide` are reused; `margin_requirement_ceil`, which the check
  calls, is the text of the private overlay, whose proof is reused. Two library functions have hand
  models (`TRUST.md`, section 3). The 11 are proven for every input against
  `Spec/AccountingMod.lean`, and stated here (`Interface/AccountingMod.lean`), with headline
  theorems (`Headline/AccountingMod.lean`). No hypothesis; no function they call is opaque.
- A liquidation is admitted by `validate_maintenance_liquidation_vnext` exactly under the
  maintenance rule: the decimals have a scale (6 to 9 decimals), the low price is not 0, the
  collateral value of the allocated atoms at the low price, `⌊atoms · p_lo · 10^6 / (scale ·
  2^64)⌋`, fits in `u64`, the equity (that value plus the owner delta) fits in `i128`, the
  requirement `⌈notional · maintenance bps / 10000⌉` fits in `u64`, and the equity is at most the
  requirement. It then answers the equity and the requirement. Each refusal comes with its
  condition, in the order of the Rust: `InvalidCollateralProfile` (72) outside 6 to 9 decimals,
  `InvalidOraclePrice` (29) for a zero low price, `Overflow` (12) for a value above `u64::MAX`,
  an equity above `i128::MAX` or a requirement above `u64::MAX`, and `PositionAboveMaintenance`
  (108) for an equity above the requirement. The function never panics. The rule is monotone: an
  admitted liquidation stays admitted with fewer allocated atoms, a lower low price (not 0), a lower
  owner delta, or a larger notional or rate whose requirement still fits in `u64`.
- `require_same_binding` accepts exactly the margin that names the given market, market
  incarnation, collateral descriptor and descriptor hash, and refuses any other with
  `CollateralProfileMismatch` (73).
- `LiveLiabilityCandidate::store` returns the solvency account with the candidate's six live
  liability fields (open positive liability upper bound, obligation count, floor base, entry
  notional, funding product, side aggregates) and every other field unchanged; storing the same
  candidate again changes nothing.
- The eight error constructors return `CollateralProfileMismatch` (73), `CollateralLedgerMismatch`
  (74), `OperationSequenceMismatch` (75), `CollateralAllocationMismatch` (76),
  `CollateralConservationViolation` (77), `Overflow` (12), `Underflow` (13) and `CoverageRefused`
  (126).
- `validate_vault_ledger`, proven before with `candidate_open_allocation` on the extraction `Live`,
  is now stated on its own (`Interface/AccountingMod.lean`, `LedgerModel`), on that proof: the
  ledger check accepts exactly when the vault covers the recognized atoms and the ledger adds up,
  that is when the vault holds at least the market's recognized raw atoms and its seed, allocated
  user, backing and payable claim atoms sum to at most `u64::MAX` and to at most the recognized raw
  atoms; it then answers the market's free atoms, the recognized raw atoms minus those four. It
  refuses a vault short of the recognized atoms with `CollateralLedgerMismatch` (74), then a sum
  above `u64::MAX` with `Overflow` (12), then a sum above the recognized atoms with
  `CollateralLedgerMismatch` (74).

#### State::{feed_oi, episode, matcher} at the program candidate d8a4d29f

- `reserved_tail_is_zero` (feed_oi.rs:43) of `state::feed_oi`, from its own extraction at
  d8a4d29f (`--start-from` on it). It is proven against `Spec/FeedOiTail.lean` on every input,
  and stated here (`Interface/FeedOiTail.lean`), with headline theorems
  (`Headline/FeedOiTail.lean`): it never fails and returns `true` exactly when bytes 24 to 39 of
  the 40-byte reserved field are zero.
- The encoder and the decoder of the episode record `VNextEpisodeCarry` (episode.rs:38, :84),
  `net_pnl_quote_e6` (:118) and `read_array` (:127) of `state::episode`, from one extraction at
  d8a4d29f (`--start-from` on the four). They are proven on every input against
  `Spec/EpisodeCodec.lean`, with its properties (`Props/EpisodeCodec.lean`), and stated here
  (`Interface/EpisodeCodec.lean`), with headline theorems (`Headline/EpisodeCodec.lean`): the
  two round trips of the 256-byte record; the encoder refuses with `InvalidAccountData` exactly a
  status other than 1, 2 or 3, a flag bit outside the three flags, or an armed episode with a
  sealed slot, a sealed timestamp or a final nonce; the decoder refuses with `InvalidAccountData`
  exactly bytes that fail its header checks (256 bytes, magic `vnepis01`, version 1, bytes
  12..16 and 232..256 zero) or whose fields fail the checks of the encoder, and never panics;
  `net_pnl_quote_e6` never fails and returns the gross credit minus the loss minus the fee,
  exactly.
- `TerminalEconomicPrestate::capture` (matcher.rs:681) of `state::matcher`, from its own
  extraction at d8a4d29f. It is proven against `Spec/MatcherCapture.lean` on every input, and
  stated here (`Interface/MatcherCapture.lean`), with headline theorems
  (`Headline/MatcherCapture.lean`): it never fails and returns the market's position obligation
  count and the runtime's inventory skew, oracle premium, volatility EMA and represented funding
  revision, unchanged, and nothing else.
- The decoder and the encoder of the matcher market record `MatcherMarketVNext` (matcher.rs:196,
  :269) of `state::matcher`, from their own extraction at d8a4d29f (`--start-from` on the two;
  `TRUST.md` section 2 for the re-indented decoder). They are proven on every input against
  `Spec/MarketCodec.lean`, with its properties (`Props/MarketCodec.lean`), and stated here
  (`Interface/MarketCodec.lean`), with headline theorems (`Headline/MarketCodec.lean`): the
  encoder never fails, whatever the array it writes into, and writes the 576 bytes of the record;
  the two round trips; the decoder refuses data whose length is not 576 bytes with `Custom(40)`,
  a discriminator other than `mktclv16` with `Custom(41)`, a version other than 1 with
  `Custom(42)`, nonzero bytes 11..16 or a close phase above 4 with `Custom(43)`, and a constant
  field other than the one the program writes (template 0x434d version 2, 6 quote decimals,
  collateral factor 5,000 bps, conversion mode 0, capabilities 0x7fe3f, model version 1, 6 lot
  decimals, oracle enabled, market class 1) with `Custom(42)`, in this order.
- The decoder and the encoder of the matcher runtime record `MatcherRuntimeVNext`
  (matcher.rs:376, :458) of `state::matcher`, from their own extraction at d8a4d29f (as the
  market record). They are proven on every input against `Spec/RuntimeCodec.lean`, with its
  properties (`Props/RuntimeCodec.lean`), and stated here (`Interface/RuntimeCodec.lean`), with
  headline theorems (`Headline/RuntimeCodec.lean`): the encoder never fails, whatever the array
  it writes into, and writes the 512 bytes of the record; the two round trips; the decoder
  refuses data whose length is not 512 bytes with `Custom(40)`, a discriminator other than
  `runclv16` with `Custom(41)`, a version other than 1 with `Custom(42)`, and with `Custom(43)`
  nonzero bytes 11..16, nonzero bytes 364..368, an execution guard level above 6, an oracle
  status above 4, an accepted oracle source other than 0 or 2, a parent lifecycle mode above 3,
  and a recovery state that fails its check: with oracle status 4 (recovery) the guard level is 4
  and the recovery candidate is canonical (nonzero joint observation hash, snapshot slot, price,
  TWAP revision and snapshot revision, a publish time from 1 to 2^63 − 1, oracle source 2, zero
  reserved bytes, a nonzero recovery notional and entered slot, an entered timestamp from 1 to
  2^63 − 1); with another status every recovery field is zero.

#### `cross` moves both ways, conversions to `ProgramError`, `wide`, `oracle::route` with its `caps` callees

Proven on a model extracted automatically from the Rust by an unverified translator (Charon and
Aeneas), against hand specifications (`Spec/`), stated in `Interface/`, with headline theorems
(`Headline/`); the proofs are in the overlay. Thirteen functions are proven: the eight cross moves,
the four conversions to `ProgramError` and `wide`. Two further statements compose functions with
callees proven in `Interface/CrossBucketCodec.lean`, `Interface/CrossAllocationCodec.lean` and
`Interface/OracleCapsSampled.lean`, and add no function to the census.

- The 8 cross collateral moves of `cross.rs` (`candidate_cross_principal`, `candidate_cross_fund`,
  `candidate_cross_reserve_order`, `candidate_cross_cancel_order`, `candidate_cross_consume_order`,
  `candidate_cross_decrease`, `candidate_cross_pending_return`, `candidate_cross_sweep`) are proven
  both ways: on every bucket, allocation and argument, the extracted function equals its
  specification in `Spec/CrossM.lean`, refusals included, each with its code
  (`Interface/CrossM.lean`). Before, the overlay proved for these 8 only what a call that returns
  accounts returns (`Interface/Cross.lean`, `Interface/CrossCalls.lean`), so a move that refused
  every call would also have satisfied those statements. The extraction is that of `cross` at
  d8a4d29f (TRUST section 5, item 26), with the two account encoders opaque: the statements hold
  whatever the encoders return, and an encoder's error is returned as it is. A bucket is read
  through its free atoms, deployed basis, sequence and revision, an allocation through its status,
  funded basis, required margin, returnable atoms and revision; the rest of each account is carried
  unchanged (`keepB`, `keepA`).
- The same 8 moves are also stated with their two account encoders run (`CrossBucketVNext::encode`,
  `state/cross.rs:69`; `CrossAllocationVNext::encode`, `state/cross.rs:129`) instead of opaque
  (`Spec/CrossMEnc.lean`, `Props/CrossMEnc.lean`, `Interface/CrossMEnc.lean`). The model is one
  extraction of the moves with the two encoders, from the source form of `state::cross` that
  `Interface/CrossAllocationCodec.lean` uses, and the proofs of `Interface/CrossBucketCodec.lean`
  and `Interface/CrossAllocationCodec.lean` are reused (two hypotheses, in TRUST section 5). Each
  encoder answers `Ok` exactly when its check passes and `InvalidAccountData` otherwise, never
  panicking. On accounts that pass, each move returns what `Spec/CrossM.lean` says; an allocation
  that a funding, a reservation, a cancellation or a sweep writes passes the status rule `statusOk`,
  and a consumption, a decrease and a pending return keep it.
- The four conversions to Solana's `ProgramError` of `error.rs` (`From<MatcherError>`
  `error.rs:171`, `From<ColadaError>` `error.rs:197`, `From<EngineError>` `error.rs:204`,
  `From<MathError>` `error.rs:236`) are compiled only with the feature `solana`, which no earlier
  extraction had. They are proven on every input against `Spec/ProgramErrorM.lean`
  (`Interface/ProgramError.lean`), on an extraction of the d8a4d29f engine with that feature
  (`solana-program-error` 3.0.1, the version of the program's lock file) with no refused body, no
  hand model and no opaque function. None of the four fails; a `MatcherError` or a `ColadaError`
  becomes `Custom` of its variant's number, a `MathError` `Custom` of the `ColadaError` code that
  `Interface/Error.lean` gives it, and an `EngineError` the `ProgramError` variant of the same name
  (`Custom(c)` stays `Custom(c)`).
- `wide` (`accounting/solvency.rs:791`), the function nested in `net_exposure_within_limit`, was
  proven before only inside that function's proof. It is now stated alone: on every input it returns
  the high and low 64-bit limbs of the product of its two arguments (`Spec/NetWideM.lean`,
  `Interface/NetWide.lean`), on a copy of the extraction in the private overlay with its namespace
  renamed.
- The statements of `Interface/RouteRest.lean` on the sampled collateral path of `oracle::route`
  (`sampled_floor_usdc`, `sampled_shared_cap`, `clamp_sampled_via`, `finish_route_collateral`,
  `finish_sampled_collateral`) hold whatever its two `caps` callees return, and some of its headline
  theorems assume that they return. The path is now also stated with the callees run
  (`caps::sampled_floor_usdc`, `oracle/caps.rs:55`; `caps::overlap`, `oracle/caps.rs:89`;
  `Spec/RouteRestCapsM.lean`, `Interface/RouteRestCaps.lean`). The model is one extraction of the
  route functions with the two callees, in the source form of `oracle::caps` on which
  `Interface/OracleCapsSampled.lean` is proven, and the proofs of the two callees are reused (three
  hypotheses, in TRUST section 5); the callees' specification is that of `Spec/OracleCaps.lean`,
  restated word for word. The three cap steps never raise a cap, now with no hypothesis on the
  callees. The program candidate 88c321dd carries that form of `oracle::caps`: the extraction taken
  again from its source has the same definitions (other doc comments), and the proofs run again on
  it, so the path and its two callees are proven on the program's own text there.

#### The Open fee and its two callers in `accounting::position`, both ways

The Open fee of `accounting::position` and its two callers are now proven both ways:
`candidate_open_pool_fee`, `candidate_open_allocation_with_pool_fee` and
`candidate_increase_allocation_with_pool_fee`. On every input, each extracted function equals its
specification in `Spec/OpenFee.lean`, refusals included. Each refusal comes with its code, in the
order of the Rust (`Interface/OpenFee.lean`). Until now only what a successful call returns was
stated (`Interface/PoolFee.lean`, `Interface/PoolFeeCallers.lean`, `Interface/ConvertCallers.lean`).
A function that refused every call would also have satisfied those statements.
`candidate_open_pool_fee` is proven on the extraction of the conversions (`TRUST.md`, section 5,
item 48), where it calls the conversions proven there. The two callers are proven on that extraction
together with the declarations that their own extraction adds (`TRUST.md`, section 5, the item on
the Open fee). No answer of another function is assumed.

The Open fee in integers (`Headline/OpenFee.lean`). The fee refuses with `InvalidOraclePrice` (29)
unless `0 < p_lo ≤ p_hi`. It refuses with `PoolFeeInvariantViolation` (104) when the creator share
is above 2,500 bps. It refuses with `Overflow` (12) when the charge does not fit `u64`; the charge
is the trader fee `⌊notional · rate / 10^6⌋` (the rate in centi-bps) plus the pool cost. A zero
charge with 6 to 9 decimals returns the margin and the bucket unchanged and charges nothing.
Otherwise the fee refuses, in this order, with `InvalidCollateralProfile` (72) outside 6 to 9
decimals; with `Overflow` when the debit or one of the two shares does not fit `u64`; with
`Underflow` (13) when the two shares together exceed the debit; with `InsufficientBalance` (22) when
the debit exceeds the trader's free atoms; with `Overflow` when the backing or the payable claims
leave `u64`. The free-atoms check of the margin (`ArithmeticOverflow`, `InvalidAccountData`) runs on
the margin of a zero charge and on the margin after the fee. The debit is the charge converted at
`p_lo` and rounded up, `⌈charge · 10^dec · 2^64 / (p_lo · 10^6)⌉`: the least number of atoms whose
value covers the charge. The protocol's atoms and the creator's atoms are each one's share of the
trader fee (in bps, rounded down), converted at `p_hi` and rounded down. The debit leaves the
trader's free atoms. The two shares go to the payable claims and the rest of the debit to the pool
backing, so no atom is created or lost. With a protocol share and a creator share of at most 10,000
bps together, the two shares are together at most the debit, and none of the three functions refuses
with `Underflow`; the Rust bounds only the creator share. The Open first refuses as
`candidate_open_allocation` does, with its codes, and then charges the fee on its candidate. The
Increase refuses, in this order, with `CollateralProfileMismatch` (73) when the margin and the
bucket do not name the same market, incarnation, collateral descriptor and descriptor hash; with the
refusals of the position's shape check, then those of the vault ledger check; with
`CollateralAllocationMismatch` (76) unless the market is `Active`, the bucket has exactly one open
unsettled position, its allocated atoms are the position's, and the amount is at least 1 and at most
both the bucket's and the market's free atoms; with `MarketBadDebt` (118); and with `Overflow` on
any of its four counters. It then charges the fee on its candidate.

#### The forms, now on the program's text f1d121a7

- Lean Colada Engine, the forms re-extracted from the program's source (`git archive f1d121a7`),
  with the overlay's own commands, each LLBC holding only files byte-identical to that commit:
  - ten extractions give the same Lean text, byte for byte, as the extractions the overlay proved:
    the activation depth of `oracle::route`, the `U256` helpers and the Q64 products of `num`, the
    live liabilities of `accounting::solvency`, `accounting/mod.rs`, `accounting::ring`, the settler
    reward expiry, the position increase and the two callers of the Open pool fee: the overlay's
    theorems hold as they are;
  - the wide conversions (the `U256` operations, the degraded close price, the settler reward cap
    and the closeout capacity check, the Open pool fee) differ from the proven text only in the line
    numbers of four comments; every one of its 109 declarations, compiled from the program's text,
    is proven equal by `rfl` to the one the overlay proved, and the seven theorems the rows rest on
    are restated with the program's functions: the private overlay (the eleven wide conversions),
    the private overlay, `cap_refines`, `fee_refines`, the private overlay (`checked_mul_u64`,
    `div_rem_bounded`, `div_ceil_bounded`), the private overlay (`checked_mul_u128`) and the private
    overlay (`candidate_open_pool_fee`).
- Axioms of every theorem above and of the overlay theorems they rest on, by the integration's
  kernel-level audit: `propext`, `Classical.choice`, `Quot.sound` only.

#### The forms, now on the program's text 14ee7551

- Lean Colada Engine, the forms re-extracted from the program's source (`git archive 14ee7551`),
  each LLBC holding only files byte-identical to that commit:
  - three extractions give the same Lean text, byte for byte, as the islands: the theorems hold as
    they are for the cross allocation decoder, the order intent encoder and decoder, and the two
    position readers of `state::matcher`;
  - six extractions (four forms, and the two base extractions of the account codecs of
    `state::accounts`) differ from the proven text only in the line numbers of their comments or in
    line wrapping; for each, every function of the program's extraction is proven equal (`rfl`, 197
    bridges) to the function the overlay proved, and the overlay's theorems are carried over in the
    private overlay.
- The account codecs of `state::accounts` with every function taken from the program's extraction:
  the private overlay (`MarketSolvencyVNext::encode`, `::decode`, `JointObservationVNext::encode`,
  `::decode`, `::validate_common`, `::is_zero`, `MarketSolvencyVNext::validate_intrinsic`) and the
  private overlay (`PositionVNext::encode`, `::decode`, `::validate_intrinsic`,
  `validate_locked_fee_bps`) are proven equal to the models, so the refinement theorems and headline
  statements hold for them (`encode_ok_iff`, `decode_ok_checks`, `decode_refused_iff`,
  `jo_decode_refused_iff`, …).
- The hand model `solvDecode` of the solvency decoder of `state::accounts` is no longer a
  hypothesis: the program's extraction of that decoder, with its three helpers, returns what
  `solvDecode` returns on every input, and `Interface.SolvencyCodec.DecodeRefines` holds for the
  model built on it.
- The hand models of the two `validate_intrinsic` checks of `state::accounts`, used by the encoders
  and decoders of positions, solvency accounts and joint observations, are each proven equal, on
  every input, to the program's extraction of the check.
- Axioms of every theorem above and of the overlay theorems they rest on: `propext`,
  `Classical.choice`, `Quot.sound` only (some bridges use fewer).
- Two more functions of the forms, in the matcher and the wrapper crates (the envelope decoder of
  `collateral_vnext` and the field check of the collateral descriptor), now translate from the
  program's source under the 2.5 GB cap and their Lean elaborates; nothing is stated or proven about
  them yet.

#### The oracle functions taken again from the program's own source at 88c321dd

- The program candidate 88c321dd (`88c321dd`, engine tree ffea2dba) is edba36ea with the forms of
  `TRUST.md`, section 4, for `oracle::{stored, frontier, composite, evidence, caps, route,
  admission}` written into the program, their earlier bodies kept as test-only references. The
  extractions of these functions are taken again from its source with the same Charon and Aeneas
  commands; every engine file Charon read is, byte for byte, the file of 88c321dd. For
  `oracle::stored`, `route::generation`, `oracle::frontier` and `oracle::composite` the generated
  Lean is the text the proofs were written on (after the same post-processing); for the sampled
  collateral path of `oracle::route` with its two `caps` callees, the same definitions with other
  doc comments; for `oracle::evidence` and `oracle::admission`, the same definitions apart from
  `layout_row`, which tests the member flags of a membership record with the loop `flag_above_one`
  (evidence.rs:349) in place of `.any(…)`. The proofs are run again on these extractions; the loop
  is proven to return the `.any` over the member flags on every record that holds them (`flag_eq`),
  so no hand model of `Iterator::any` is used any more. The models refine
  `Interface/OracleStored.lean`, `Interface/RouteGeneration.lean`, `Interface/OracleFrontier.lean`,
  `Interface/OracleComposite.lean`, `Interface/RouteRestCaps.lean`, `Interface/OracleEvidence.lean`,
  `Interface/OracleEvidenceLayout.lean` and `Interface/OracleFeedDepth.lean` on the program's own
  text. `#print axioms` on the 487 theorems of these eight chains lists `propext`,
  `Classical.choice` and `Quot.sound` only. Builds, one module per `lake build`: 936 MB to 2,036 MB.

#### `accounting::close`, `accounting::terminal`

### At the program source f1d121a7: the five exit planners of `accounting::{close, terminal}`

The five planners that decide what a trader gets on each exit are proven both ways at the program
source f1d121a7 (engine tree 7da52968): `plan_live_close`, `plan_live_close_full`,
`plan_live_decrease` (`accounting/close.rs`), `plan_terminal_collect_vnext` and
`plan_terminal_finalize_vnext` (`accounting/terminal.rs`). At d8a4d29f Aeneas does not translate
their bodies ("What is not covered"). At f1d121a7 the program holds them in forms with one
continuing path per branching: `plan_live_close` with five helpers called once,
`plan_terminal_collect_vnext` written anew, `plan_terminal_finalize_vnext` with its three helpers;
`plan_live_close_full` and `plan_live_decrease` are unchanged. That these forms answer as the
previous bodies did is the program repository's test (boundary sets and random inputs, 0 mismatch),
not a proof. Aeneas peaks: 723 MB (finalize), 826 MB (collect), 853 MB (live close), 864 MB (full
close), 957 MB (decrease, with `PositionVNext::encode` kept opaque). At f1d121a7 the program also
holds the index loops of `num::u256` and `accounting::ring` that the earlier proofs are about.

On every input, each extracted planner equals its specification, refusals included: each refusal
comes with its code, in the order of the Rust. The specifications are `close` and `closeFull` of
`Spec/LiveClose.lean`, `decrease` of `Spec/LiveDecrease.lean`, `collect` of
`Spec/TerminalCollect.lean` and `finalize` of `Spec/TerminalFinalizePlan.lean`; the statements are
`Refines` of `Interface/LiveClose.lean`, `Interface/LiveDecrease.lean`,
`Interface/TerminalCollect.lean` and `Interface/TerminalFinalizePlan.lean`; the proofs are in the
overlay (`LDQ.lean`, `TCQ.lean`, `TFQ.lean`, instances `LCI`). Each planner returns on every input:
no panic and no failed arithmetic check. The decrease is stated on every input on which the position
encoder, kept opaque, returns, for each of its answers (`TRUST.md`, section 5, item 96). The
encoder's source is the same at f1d121a7 as at edba36ea and d8a4d29f (`state/accounts.rs`
unchanged), and `encode_returns` proves on the position codec's own extraction that it returns on
every position; the two extractions are not composed in Lean. A second extraction of the decrease,
with the encoder translated and `validate_intrinsic` the model of `TRUST.md` section 4, item 8
(Aeneas 906 MB), states it on every input with no hypothesis on the encoder: bytes on a resized
position whose locked fee and `validate_intrinsic` pass, `InvalidAccountData` otherwise; there the
decrease returns on every input and conserves the books (`TRUST.md`, section 5, item 101).

The five helpers of `plan_live_close` are stated and proven with it (`Interface/LiveClose.lean`: the
owner's loss and gross credit, the live liability, the remaining positive upper bound, the atoms a
positive close needs, the fee), and the three of the finalize inside its proof (the terminal fee,
the claim test, the next bad debt). The other functions the planners call are proven on the same
extraction, inside the planners' proofs: the position's shape and decrease, the live liability's
removal and resizing, the vault ledger, the bucket's claim total, the funded loss, the price band,
the final debit, the payout conversions, `quote_e6_floor_wide` and `plan_trader_ring`. The
conversions and the ring are those of the extractions these extend, with their proofs.

The live close (`Spec/LiveClose.lean`) refuses, in the order of the Rust: with
`CollateralProfileMismatch` (73) when the solvency account, the bucket or the position does not
name the margin's market, incarnation, collateral descriptor and descriptor hash; with
`OperationSequenceMismatch` (75) unless the margin is `Active`, `CloseOnly` or `SafetyOnly`, the
solvency account is live in the `Inactive` terminal phase, the bucket has exactly one open
unsettled position and the position is at the expected final nonce; with the refusals of the
position's shape check; with `CollateralAllocationMismatch` (76) unless the bucket's allocation is
the position's and at most the margin's allocated total; with those of the vault ledger, and
`CollateralLedgerMismatch` (74) when the market's free atoms are below the bucket's; with
`Overflow` (12) when the bucket's claims do not fit `u64` and `CollateralConservationViolation`
(77) when they exceed the claims payable; with `ExecutionBoundsExceeded` (36) when the funded loss
cannot be spent; with `CollateralConservationViolation` when the atoms the owner holds (the
position's allocation and the bucket's free atoms) exceed the vault; with `CoverageRefused` (126)
when the atoms a positive close needs (the remaining positive upper bound plus the gross credit, at
the high price) or the gross claim exceed the backing after the debit; and, along the way, with the
conversions' codes (`InvalidOraclePrice` (29), `InvalidCollateralProfile` (72), `Overflow`,
`Underflow` (13)) and with `Overflow` or `Underflow` on its sums, counters and rings. An accepted
close debits the owner's loss on the atoms the owner holds (allocated first, then free), releases
the rest of the allocation, and pays the gross credit as a claim in atoms at the high collateral
price, rounded down: the owner's claim and the fee claim make the gross claim, each credited to its
ring. The fee is the gross credit times the locked fee rate over 10,000, rounded down, when the
gross credit is at least the locked minimum pnl, and 0 otherwise. The margin's backing, the claims
payable and the bucket's free atoms together gain exactly the position's allocation, and the
margin's allocated total drops by it. `plan_live_close_full` is `plan_live_close` without a
candidate from the caller.

The decrease (`Spec/LiveDecrease.lean`) decreases the position by `reduce` as
`candidate_decrease_position` does (`InvalidArgument`, code 2^32, for 0 or at least the absolute
size), encodes the resized position (a refusal of the encoder is the decrease's), resizes the
market's live liability, and plans the live close of the slice, with the position's own final
nonce: the slice takes `⌊allocated · reduce / |size|⌋` of the allocation, at most the allocation,
and the position keeps the rest.

The terminal collect (`Spec/TerminalCollect.lean`) makes the steps of a live close without the
payout: the bindings (73); `OperationSequenceMismatch` (75) unless the margin is `Settled`, the
solvency account `Terminal` and `Collecting` with no terminal value recorded yet (freeze slot,
asset, `h`, low and high prices all 0) and the bucket has exactly one open unsettled position; the
position's shape; the allocation (76); the vault ledger read at the recognized atoms, with
`CollateralConservationViolation` (77) when the market's free atoms are below the bucket's; the
bucket's claims; the owner's loss and gross credit; the funded loss (36); the price band of the
solvency account's last joint observation; the final debit of the loss on the atoms the owner holds
(77 when they exceed the recognized atoms); the removal of the position from the live liability at
the solvency account's cumulative funding index. It pays nothing: the gross credit is added to the
terminal positive total, the debited atoms go to the backing and the uncovered loss to the bad
debt; the backing and the bucket's free atoms together gain exactly the position's allocation.

The terminal finalize (`Spec/TerminalFinalizePlan.lean`) refuses with `CollateralProfileMismatch`
when the solvency account does not name the margin's market (the bucket's and the position's
bindings are its caller's, in the wrapper); with `OperationSequenceMismatch` unless the market is
`Settled`, the solvency account `Terminal` and `ClaimsReady` with frozen funding, a terminal low
price, low at most high, `h` at most 2^64, no position obligation and no open positive liability,
the bucket has nothing allocated and no open position, and the position is `Collected` and empty
(no size, entry price, notional, remainders, funding checkpoint, allocation, trading session or
authorization lane) with a gross credit at most the terminal positive total; with those of the
vault ledger; with `CollateralConservationViolation` when the bucket's claims exceed the claims
payable, or when the claim exceeds the backing or a fee claim is left under a haircut; and with
the conversions' codes, `Overflow` and `Underflow`. The payable credit is `⌊gross · h / 2^64⌋`, at
most the gross credit and equal to it without haircut (`h = 2^64`); the fee is the live close fee
on it without haircut, 0 under one; the claim and the fee claim are the payable credit and the fee
in atoms at the terminal high price, rounded down; the owner's claim is the claim less the fee
claim. The claim moves from the margin's backing to the claims payable, their sum unchanged. The
impairment is the gross credit less the claim's quote value (at most the payable credit); it goes
to the bad debt, except in a closed pool without haircut.

The live close with the override `match` inline. At f1d121a7 `plan_live_close` takes the live
liability through the helper `live_close_liability`, a `match` on the wrapper's candidate; the
program repository measured the form with that `match` written inline, the helper removed, 28 CU
cheaper per live exit and 61 per Decrease. A copy of the source with that one edit of
`accounting/close.rs` translates (Aeneas 1,315 MB for `plan_live_close`, 1,271 MB for
`plan_live_close_full`, 1,392 MB for `plan_live_decrease`), and on every input its three live
planners are those of f1d121a7 (`LIG.lean`). The refinements and the headline theorems of the three
therefore hold of that form (`LIH.lean` states the headline theorems on it; `TRUST.md`, section 5,
item 100). The program does not hold that form at f1d121a7.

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
- `quality_round_trip`: a hash built by `quality_policy_hash` is recognised by `is_quality`, for
  every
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
- `long_lived_limits_exact`: `validate_long_lived_limits` never fails, and accepts exactly the
  limits
  of `limitsOk`; it refuses the others with `TradingSessionScopeExceeded`.
- `long_lived_accepted_bounds`: accepted limits have at most 8 open orders, a position notional of
  at
  most 25,000 and a cumulative notional of at most 250,000 (quote e6), a loss budget of at most
  2,500, and at most 120 actions per window of at least 100 slots.
- `add_u128_no_wrap`: `add_u128` never wraps: the 16-byte counter either holds the old value plus
  the delta, with `Ok`, or is unchanged, with `Overflow`.
- `lanes_accepted`: in an accepted lane list, the lanes below `lane_count` (at most 4) are non-zero
  and in strictly increasing byte order, so no lane appears twice, and the lanes after them are
  zero.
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
- `frontier_encode_injective`, `position_encode_injective`: two values that `encode` accepts with
  the
  same bytes are equal.

State byte helpers (`Headline/StateBytes.lean`, `state::{orders, cross}`):
- `get64_put64`, `get32_put32`, `read_u64_write_u64`, `read_array32_write_array32`: a value written
  by `put64`, `put32`, `write_u64` or `write_array32` at an offset inside the data is read back at
  that offset by `get64`, `get32`, `read_u64` or `read_array32`.

Sampled collateral path (`Headline/RouteRest.lean`, `oracle::route`; `caps::sampled_floor_usdc`
and `caps::overlap`, kept opaque, are assumed to return):
- `clamp_never_raises`: a joint observation that `clamp_sampled_via` returns has a cap at most that
  of the observation it was given.
- `finish_route_never_raises`, `finish_sampled_never_raises`: the collateral observation that
  `finish_route_collateral` or `finish_sampled_collateral` returns, with or without a refusal, has a
  cap at most that of the observation it was given.

The sampled collateral path with its `caps` callees (`Headline/RouteRestCaps.lean`, `oracle::route`;
from `Interface/RouteRestCaps.lean`):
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
- `clamp_never_raises`, `finish_route_never_raises`, `finish_sampled_never_raises`: the three
  never raise a cap, now with no hypothesis on the callees.

Cross collateral moves (`Headline/Cross.lean`, `cross`):
- `fund_conserves`, `reserve_conserves`, `cancel_conserves`, `consume_conserves`: funding,
  reserving,
  cancelling and consuming keep the bucket's free plus deployed atoms.
- `sweep_moves`: a sweep changes nothing, or takes the allocation's funded atoms out of the deployed
  atoms and adds its returnable atoms to the free atoms.
- `moves_check_revisions`: fund, reserve, cancel and consume, called with an expected bucket or
  allocation revision that is not the stored one, return no accounts.

Cross collateral moves, both ways (`Headline/CrossM.lean`, `cross`; from `Interface/CrossM.lean` and
`Props/CrossM.lean`):
- `principal_result`, `principal_deposit`, `principal_withdraw`: a principal move that returns a
  bucket had an amount other than 0 and the stored sequence and revision; a deposit adds exactly the
  amount to the free atoms, a withdrawal (of at most the free atoms) takes exactly the amount out of
  them; the deployed basis is unchanged, the sequence and the revision grow by 1, the other fields
  are
  kept.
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
  (75),
  `sweep_refused_conservation` (77), `sweep_refused_overflow` (12).
  The remaining overflow refusals of `consume` are stated in `Spec/CrossM.lean` and carried by the
  equality of `Interface/CrossM.lean`.

Cross collateral moves with their encoders (`Headline/CrossMEnc.lean`, `cross`; from
`Interface/CrossMEnc.lean` and `Props/CrossMEnc.lean`):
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
  rule;
  `consume_status`, `decrease_status`, `pendingReturn_status`: a consumption, a decrease and a
  pending
  return keep it.

Error codes (`Headline/Error.lean`, `error`):
- `from_colada_code`, `from_matcher_code`: `EngineError::from` a `ColadaError` or a `MatcherError`
  never fails, and its code is the variant's number, below `2^32`.
- `from_math_codes`: over every `MathError`, `EngineError::from` reports exactly the codes 12
  (`Overflow`), 13 (`Underflow`), 22 (`InsufficientBalance`), 29 (`InvalidOraclePrice`) and 72
  (`InvalidCollateralProfile`).
- `from_math_code`: `OutOfEnvelope`, `U256Overflow`, `ZeroDenominator` and `InvalidNarrowing` report
  12; `ZeroPrice` and `InvertedPriceBounds` report 29.

Conversions to `ProgramError` (`Headline/ProgramError.lean`, `error`, feature `solana`):
- `never_fail`: none of the four conversions to `ProgramError` fails.
- `of_colada_custom`, `of_matcher_custom`: a `ColadaError` or a `MatcherError` becomes `Custom` of
  its
  variant's number, below `2^32`.
- `of_math_custom`: a `MathError` becomes `Custom` of the code 12, 13, 22, 29 or 72 that `mathCode`
  names.
- `of_engine`, `of_engine_custom_iff`: an `EngineError` keeps the name of a built-in error and the
  code of a `Custom` one; the result is `Custom c` exactly when the `EngineError` was `Custom c`.
- `of_engine_inj`: two `EngineError`s that give the same `ProgramError` are the same.
- `of_colada_via_engine`, `of_matcher_via_engine`, `of_math_via_engine`: an error converted to
  `ProgramError` directly, or first to `EngineError` and then to `ProgramError`, gives the same
  `ProgramError`.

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

256-bit operations and `q64` products (`Headline/U256Ops.lean`, `num::u256` and `num::q64` at
d8a4d29f, on the hand model of their limb loops, `TRUST.md` section 4, item 6):
- `checked_add_exact`, `checked_sub_exact`, `checked_mul_u64_exact`, `checked_mul_u128_exact`: a
  value they return is the exact sum, difference or product, and it is below `2^256` (for the
  difference, the first value is at least the second); an error they return is `U256Overflow`
  (`U256Underflow` for the difference), and the exact result is out of range.
- `div_rem_bounded_exact`: a quotient and a remainder are returned only for a nonzero
  denominator, and the value is the quotient times the denominator plus the remainder, the
  remainder below the denominator; `ZeroDenominator` is returned only for a zero denominator.
- `div_ceil_bounded_exact`: a quotient is returned only for a nonzero denominator, and its product
  with the denominator reaches the value by less than the denominator (the quotient rounded up).
- `mul_q64_floor_exact`, `mul_q64_ceil_exact`: a value they return is the product of the two
  factors divided by `2^64`, rounded down or up, and neither factor is zero;
  `mul_q64_floor_ceil`: when both return a value, the one rounded up is the one rounded down,
  plus one exactly when the product is not a multiple of `2^64`.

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
- On every input (`Interface/SecureStepTotal.lean`): outside the premises above, the step stops
  with an overflow of a checked `u128` operation or at `Ord::clamp` with its bounds crossed, and the
  breaker with an overflow of one of its products; every reference stored in a solvency account is
  inside the premises (`Interface/SecureReferenceBound.lean`).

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

Claim ring at d8a4d29f (`Headline/RingClaim.lean`, `accounting::ring`; a side's holding is its
mature amount plus its 50 cells):
- `total_eq`, `total_overflow`: the claim total is the two mature amounts plus the 100 cells of the
  bucket, and a bucket whose sum is not below `2^64` is refused with `Overflow`.
- `apply_adds`: an enabled plan that `plan_trader_ring` returns, applied by
  `apply_trader_ring_plan` to the same ring, mature amount, cursor and maturity slot, adds exactly
  the issued atoms to the mature amount plus the 50 cells.
- `pays_mature`: a claim pays exactly the mature amount of its side once advanced to the slot; the
  payout is positive and at most what the side held, the margin's payable claim atoms, its
  recognized raw atoms and the vault.
- `conserves`: mature plus the 50 cells is conserved: after a claim the side holds what it held
  minus the payout, with no mature amount left; the other side is unchanged; the side's paid nonce
  was `expected` and becomes `expected + 1`; the bucket revision grows by 1.
- `margin_pays`: the payable claim atoms, the recognized raw atoms and the vault each drop by the
  payout; the margin revision grows by 1; the vault after the payout still covers the recognized
  raw atoms; before the claim, both sides together were within the payable claim atoms.
- `no_replay`: once a claim with the paid nonce `expected` returns a candidate, the same claim on
  the candidate's bucket returns no candidate, whatever the margin, vault and slot.
- `keeps`, `refuses_profile`: no other field of the margin or the bucket is written; a margin and
  a bucket that do not name the same market, incarnation, collateral descriptor and descriptor
  hash are refused with `CollateralProfileMismatch`.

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

The product in two limbs (`Headline/NetWide.lean`, `accounting::solvency`, `wide`):
- `total`: `wide` answers on every input.
- `product`, `limbs`: the high limb times `2^64` plus the low limb is the product; the high limb is
  the
  product divided by `2^64`, the low limb the product modulo `2^64`.
- `high_zero_iff`, `high_le`: the high limb is 0 exactly when the product fits 64 bits, and is at
  most
  `2^64 - 2`.
- `comm`, `by_zero`, `by_one`: the order of the arguments does not matter; a product by 0 is `(0,
  0)`,
  by 1 is `(0, a)`.
- `lex_le_iff`, `lex_lt_iff`: comparing two results limb by limb, high limbs first, compares the two
  products.

Net exposure above the floor at d8a4d29f (`Headline/NetFloor.lean`, `accounting::solvency`):
- `total`: `net_exposure_above_floor_allowed` answers on every input.
- `eq_within_not_held`, `allowed_iff`: it answers true exactly when the trade is within 3,000 bps
  (`NET_CAP_BPS`) after the trade, `lead · point · 10000 ≤ backing · 3000 · 2^64`, and the trade's
  own side before the trade is not held: a buy when the longs' entry notional `e` is not 0 and
  `e · 10300 · 2^64 < long base · point · 10000`, a sell when the shorts' entry notional `e` is not
  0 and `short base · point · 10000 < e · 9700 · 2^64` (at equality it is not held,
  `RealSpec.NetFloorM.not_held_at_equality`).
- `lead_le_cap`: an accepted trade with side aggregates has `lead · point · 10000 ≤ backing · 3000 ·
  2^64`.
- `none_before`, `no_entry`: without side aggregates before the trade, or when the trade's own side
  has no entry notional, the function answers as `net_exposure_within_limit` at 3,000 bps.
- `point_value_cmp_exact`: `point_value_cmp` answers the exact comparison of `base · point · 10000`
  and `quote · bps · 2^64` for every 128-bit base and 64-bit point, quote and bps: no 128-bit step
  wraps.
- `constants`: `NET_FLOOR_DEFAULT_BPS` is 500, `NET_CAP_BPS` 3,000 and `NET_SIDE_GAIN_BPS` 300.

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

Wrapper net test at d8a4d29f (`Headline/WrapperNetGate.lean`; a hand specification of wrapper
code that is not extracted, composed with the two extracted net functions):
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

LP pool at 65ad1449 (`Headline/Pool.lean`, `accounting::pool`):
- `pool_add_shares`: a successful deposit of `c` atoms into a pool of `s` shares and `d` recognized
  atoms mints `n` shares, the exact proportion rounded down: `n · d ≤ c · s < (n + 1) · d`, at
  least 1 and at least the minimum asked; the backing and the recognized atoms rise by exactly `c`,
  and the free user atoms of the account are unchanged.
- `pool_close_ok`: a successful close was on an active or settled account whose recognized atoms
  were its backing plus the pending fees; it returns zero backing, claims and recognized atoms,
  and a revision one higher.
- `fee_claim_floor`: the LP fee claim of `sh` shares for an accumulator growth `d` (Q64) is
  `sh · d / 2^64` rounded down: never more than the exact share, and less than one atom below it.
- `checkpoint_then_pending`: after a checkpoint at an accumulator, the pending claim of the written
  position at the same accumulator is the amount the checkpoint answered: a second checkpoint
  credits nothing.
- `decode_encode`: every count up to `2^48 − 1` is encoded in six bytes and decoded back.

Open interest at 65ad1449 (`Headline/Exposure.lean`, `exposure`, `state::feed_oi`):
- `cap_accepted`: an accepted post-trade notional is at most `2^44`, the policy cap, `κ` of the free
  equity and the open-interest share of the free equity (both rounded down).
- `touch_accepted`, `increment_accepted`: a successful touch or fill increment writes the total
  open interest as reserved plus filled, within the budget, and changes no field but the
  open-interest fields, the count, the revision and the last mutation; the increment adds exactly
  its amount to the filled open interest.
- `risk_unfunded_sum`, `risk_funded`: the unfunded risk total plus the funded filled notional is
  the total open interest; the funded risk total is the funded filled notional.
- `adjust_cases`: the funded adjustment either writes the new funded notional and changes no byte
  of the account outside its 24 funded bytes, or refuses with `Overflow` (an increase) or
  `Underflow` (a decrease) and returns the account unchanged.
- `beta_limit_off`: a beta limit whose effective raw value is 16,777,215 is off.

Exit incentives at 65ad1449 (`Headline/Incentive.lean`, `accounting::liquidation`,
`accounting::terminal`; a plan is read through the fields the functions read or write):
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

Partial and degraded close at 65ad1449 (`Headline/CloseExit.lean`, `accounting::close`):
- `decrease_keeps_ceil`: after a partial close by `r` of a position of absolute size `s`, the
  allocation kept is `allocated · (s − r) / s` rounded up, at most the allocation: the released
  slice is rounded down.
- `decrease_refused_iff`: a partial close by zero, or by at least the absolute size, is refused
  with `InvalidArgument`; any other one answers.
- `degraded_no_reference_facts`, `degraded_fill_facts`: a degraded close price is not 0; a buy
  executes at no less than the quote (with a reference, the secure fill, whose answer is a
  hypothesis) and than the carried upper bound times the ceiling multiplier rounded up, unless that
  passes `2^64 − 1`, and at most the limit; a sell at no more than the quote (or the fill) and than
  the carried lower bound times the floor multiplier rounded down, when that is at least 1, and at
  least the limit.
- `degraded_fill_refused`: when the secure fill refuses, the degraded close is refused with
  `Overflow`.

Close rewards at d8a4d29f (`Headline/CloseReward.lean`, `accounting::liquidation`; a reward and a
market margin account are read through the fields the three functions read or write, and through
the rest of their fields):
- `claim_pays_within`: a successful claim was made on the margin's market, incarnation, collateral
  descriptor and descriptor hash, with the reward's revision and paid nonce; it pays the
  liquidation atoms plus the settlement atoms of the margin's epoch, at most the payable claims and
  at most the recognized raw atoms, which are at most the vault; the payable claims, the recognized
  raw atoms and the vault each lose exactly the payout, the pending settler reward atoms exactly the
  settlement atoms paid; the reward owes nothing after it; every other field of the reward and of
  the margin is the input's.
- `claim_refused`: a claim or a forfeit on another market, incarnation, collateral descriptor or
  descriptor hash, or with another revision or paid nonce than the reward's, is refused with
  `StateVersionMismatch` (35).
- `forfeit_keeps_backing`: a successful forfeit leaves the payable claims and the recognized raw
  atoms as they were, takes exactly the settlement atoms paid from the pending settler reward
  atoms, leaves the reward owing nothing, and writes no other field.
- `accrue_adds`: a successful accrual adds exactly the atoms to the liquidation atoms, or to the
  settlement atoms of the given epoch (from 0 in a new epoch), grows the revision by one and
  writes no other field; `accrue_refused`: an accrual with another revision than the reward's is
  refused with `StateVersionMismatch` (35).

Solvency at the close (`Headline/SolvencyClose.lean`, `accounting::solvency`; a funded loss is read
through its remaining allowance and spent total, a solvency account through the fields the two
functions write and through the rest of its fields):
- `spend_without_funded`: on a market without a funded loss, `spend_funded_loss` returns none.
- `spend_refused_iff`: on a market with a funded loss, the call is refused with
  `ExecutionBoundsExceeded` (36) exactly when the loss is above the position's allocated atoms, the
  gross credit above its entry notional or above the remaining allowance, or the spent total plus
  the gross credit passes `2^128 − 1`.
- `spend_accepted`: an accepted call took a gross credit of at most the remaining allowance and the
  entry notional, and a loss of at most the allocated atoms; the remaining allowance after it is
  the allowance before minus the gross credit plus the loss, capped at `2^64 − 1`, and the spent
  total grows by exactly the gross credit.
- `apply_close_writes`: `apply_live_close_full_solvency_plan` never fails; the account it returns
  holds the given observation, the funding candidate's four fields, the plan's live liability,
  next revision and next funded loss, and every other field of the input.

Settler rewards at the end of a market (`Headline/SettlerExpiry.lean`,
`accounting::liquidation`; a margin is read through its pending settler reward atoms, settlement
reward epoch and revision, and through the rest of its fields; the margin encoder, kept opaque, is
assumed to return):
- `reclassify_hands_pending`: a successful `candidate_reclassify_frozen_settler_rewards` was made on
  the margin's own market, once the market was settled and its terminal claims ready, with some
  settler reward atoms pending; the creator surplus is exactly those atoms; the margin after it has
  none pending, the next epoch and the next revision, and every other field of the margin.
- `reclassify_refused`: a reclassification between a margin and a solvency account of another
  market, incarnation, collateral descriptor or descriptor hash is refused with
  `CollateralProfileMismatch` (73); on the same market, one with no settler reward atoms pending is
  refused with `OperationSequenceMismatch` (75).

Cross principal, decrease and pending return (`Headline/CrossCalls.lean`, `cross`; a bucket and an
allocation are read through the fields each call writes and through the rest of their fields):
- `withdraw_within_free`: a successful withdrawal from a cross bucket
  (`candidate_cross_principal` with `withdraw`) never takes more than its free atoms, and leaves
  the free atoms minus the amount.
- `deposit_adds`: a successful deposit adds exactly the amount to the free atoms and changes no
  other field than the sequence and the revision.
- `decrease_never_raises`: a successful `candidate_cross_decrease` never raises the required margin
  of an allocation and never sets it to zero.
- `pending_return_changes_active_only`: `candidate_cross_pending_return` changes only an `Active`
  allocation; any other allocation it accepts is returned as it was.

Open fee callers (`Headline/PoolFeeCallers.lean`, `accounting::position` at c28dc4d3):
- `open_with_fee_conserves`: a successful `candidate_open_allocation_with_pool_fee` neither creates
  nor loses an atom against the allocation candidate `candidate_open_allocation` returned: the free
  atoms, the pool backing and the fee claims after it add up to those of that candidate.
- `increase_with_fee_conserves`: the same for `candidate_increase_allocation_with_pool_fee`, whose
  charge is the trader fee plus the pool cost.

Open fee and its two callers, both ways (`Headline/OpenFee.lean`, `accounting::position` at
d8a4d29f; from `Interface/OpenFee.lean`; a value is in quote units × `10^dec · 2^64`, a price
× `10^6`):
- `pool_fee_charge`: a candidate is returned only when `0 < p_lo ≤ p_hi`, the creator share is at
  most 2,500 bps and the decimals are 6 to 9. The charge in quote units is the trader fee
  `⌊notional · rate / 10^6⌋` plus the pool cost. The debit is
  `⌈charge · 10^dec · 2^64 / (p_lo · 10^6)⌉`. The protocol atoms are
  `⌊⌊trader fee · protocol share / 10^4⌋ · 10^dec · 2^64 / (p_hi · 10^6)⌋`; the creator atoms
  are the same with the creator share.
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
  `pool_fee_decimals_refused` (72), `pool_fee_balance_refused` (22): the refusals of the fee in
  the order of the Rust. Each comes with its condition, the earlier tests passing.
- `open_with_fee_allocation_refused`, `open_with_fee_is_fee`: the Open with fee first refuses as
  the Open allocation does, with its code. After a successful allocation, its answer is the fee's
  on the allocated margin and bucket, refusals included.
- `open_with_fee_moves`: in a successful Open with fee, the bucket had no allocated atoms. The
  amount moves from its free atoms to its allocated atoms, and the debit leaves its free atoms. The
  market's allocated user atoms grow by the amount. The two shares go to the payable claims and
  the rest of the debit to the backing. The bucket's free and allocated atoms, the backing and the
  payable claims sum to the same total before and after.
- `increase_profile_refused` (73), `increase_shape_refused`, `increase_ledger_refused`,
  `increase_allocation_refused` (76), `increase_bad_debt_refused` (118): the refusals of the
  Increase before the fee, in the order of the Rust, each with its condition.
- `increase_with_fee_moves`: the same for a successful Increase with fee, whose bucket's allocated
  atoms were the position's.
- `pool_fee_no_underflow`, `open_with_fee_no_underflow`, `increase_with_fee_no_underflow`: with a
  protocol share and a creator share of at most 10,000 bps together, none of the three refuses
  with `Underflow` (13). The two shares converted at `p_hi` and rounded down are then together at
  most the debit (`shares_le_debit`).

Liquidation reward cap and closeout capacity (`Headline/CloseoutCap.lean`,
`accounting::liquidation`; the wide conversion each one calls, kept opaque, is assumed to return,
and its answer is read as a `U256` value or the code of a `MathError`):
- `reward_cap_value`: when the conversion of 50,000,000 quote units at the collateral's upper price
  returns the value `w`, `liquidation_reward_cap_atoms` returns the smaller of `w` and
  `2^64 − 1`.
- `reward_cap_error`: when that conversion refuses, the reward cap refuses with the code its error
  becomes.
- `sufficient_true`: `closeout_capacity_sufficient_vnext` answers that the capacity covers the
  required quote only with a certificate in the solvency account that is ready, accepted at the
  margin's revision and at the solvency revision just before the present one, with a live
  valuation, whose maximum covers the quote, and when the converted backing less the bad debt
  covers it too.
- `sufficient_refused`: its only refusal is `CloseoutCapacityUnavailable` (117), and only when the
  solvency account holds no usable certificate.

Non-oracle incident (`Headline/Incident.lean`, `accounting::liquidation`; the margin encoder, kept
opaque, is assumed to return):
- `enter_protective`: after a successful call, the market is `CloseOnly` or `SafetyOnly` with its
  incident active, its revision is the same or one more, and no field of the margin but its
  lifecycle, incident flag, incident stamps and revision changes.
- `enter_new_requires`: a new incident is entered only on a market that was `Active` with no
  incident entered before, at the expected revision, with a slot and a positive unix time, and
  eligible (the solvency account's closeout capacity certificate, not ready, taken at the margin's
  revision, at the solvency revision just before the present one and on its last joint
  observation, for a market with bad debt); the margin is then `SafetyOnly`, stamped with that
  slot and time, with its revision plus one.
- `enter_stale_refused`: a call at a revision other than the margin's is refused with
  `StateVersionMismatch` (35).

Reclassification and non-oracle incident with the margin encoder at d8a4d29f
(`Headline/MarginEncoder.lean`): the theorems of `Headline/SettlerExpiry.lean` and
`Headline/Incident.lean` with no hypothesis on the encoder: `reclassify_answer`,
`reclassify_hands_pending`, `reclassify_refused`, `enter_answer`, `enter_protective`,
`enter_new_requires`, `enter_stale_refused`.

Solvency checks of a full close (`Headline/SolvencyCheck.lean`, `accounting::solvency`):
- `identity_iff`: an observation passes `observation_is_identity_shape` exactly when it has the
  identity shape (no collateral input, observation or materialization slot, a zero ordered input
  hash, the collateral revision and valid-until slot those of the ordinary snapshot, a collateral
  price that is one point, not 0); otherwise it is refused with `InvalidAccountData`.
- `liability_ok`: a live liability candidate passes its check only with an entry notional of at
  most `2^44`, an obligation count that is 0 exactly when the notional is and at most the
  notional, a floor base of at most the notional times `2^64`, a funding product of 0 or below the
  notional times `2^127`, and an open positive liability upper bound that is 0 exactly when the
  count is.
- `aggregate_ok`: the first four of these bounds for `validate_aggregate_shape` on its own.
- `lt_order`: `u192_lt` is the order of the two 192-bit numbers.
- `close_ok`: a full close passes `validate_live_close_full_solvency_plan` only on a `Live`
  solvency account in the `Inactive` terminal phase, with no terminal funding freeze and its
  market, collateral descriptor, descriptor hash and market margin set; with its last joint
  observation and the given observation of the identity shape; with the plan's live liability
  passing its check; with the funding candidate at the account's funding revision (plus one when
  it changed), accrued at the observation's acceptance slot and not before the account's,
  unchanged in index, slot and remainder when it did not change and at a new slot when it did,
  with a remainder within ±8999 and represented by the observation; and with the plan's next
  solvency revision the account's plus one.
- `close_revision_refused`: a plan whose next solvency revision is not the account's plus one is
  refused by the live check.
- `close_not_live_refused`: a solvency account that is not `Live` is refused by the live check
  with `InvalidAccountData`.
- `degraded_disagree_refused`: the degraded check refuses with `StateVersionMismatch` an
  observation that is not equal to the account's last joint observation on every field but the
  joint observation hash, the represented funding revision and the accepted feed OI revision.
- `degraded_ok`: a full close passes the degraded check only with such an observation, and with
  every test of the live check passing at the issue slot in place of the acceptance slot.

Position shape, the 192-bit product, sum and difference, and the contribution of a position
(`Headline/PositionShape.lean`, `accounting::solvency`):
- `shape_iff`: a position passes `validate_position_shape` exactly when it is `Open`, with a size
  that is neither 0 nor `i64::MIN`, an entry price, an entry notional equal to the absolute value
  of the size, no pnl remainder, a funding checkpoint other than `i128::MIN`, a funding remainder
  at least 0 and below the absolute value of the size, no terminal gross credit and a locked fee
  rate from 100 to 5,000 bps.
- `refused_code`: every refusal of the check is `InvalidAccountData`.
- `returns`: the check accepts or refuses every position.
- `mul_exact`: `u192_mul_u64_u128` returns the 192-bit number `lhs · rhs` on every input.
- `add_exact`: `u192_checked_add` returns the sum of two 192-bit numbers when it is below `2^192`.
- `add_overflow`: `u192_checked_add` refuses with `Overflow` a sum that reaches `2^192`.
- `sub_exact`: `u192_checked_sub` returns the difference of two 192-bit numbers when the first is
  at least the second.
- `sub_underflow`: `u192_checked_sub` refuses with `Underflow` when the second number is above
  the first.
- `contribution_values`: on a position the check accepts, `position_contribution` returns the
  floor base `⌊|size| · 2^64 / entry price⌋`, the notional `|size|` and the funding product
  `|size| · |funding checkpoint| + funding remainder`: it never overflows.
- `contribution_refused`: a position the check refuses is refused by `position_contribution` with
  `InvalidAccountData`.

Live liability (`Headline/LiveLiability.lean`, `accounting::solvency`; the numerator of the live
liability of aggregates on a price base `pb` and a price notional `pn` is
`(pb + count) · price + pn · 2^64 + |funding index| · entry notional + funding product`):
- `live_upper_bound`: a value `live_upper` returns is at most `u64::MAX`, and its product with
  `2^64` is at least the numerator, unless it saturates at `u64::MAX`.
- `observe_upper`: on an account without a funded loss allowance, the observed candidate has the
  account's aggregates, and its upper bound is at most `u64::MAX` and, times `2^64`, at least the
  numerator of the account's live liability, unless it is `u64::MAX`.
- `open_upper`: on an account without a funded loss allowance, an opened candidate has an upper
  bound at most the parent cap and, times `2^64`, at least the numerator of its own live
  liability.
- `remove_never_raises`: when the account is observed and a position removed from it at the same
  price and funding index, the removal's floor base, entry notional, funding product, obligation
  count and upper bound are at most the observed ones.

Open allocation (`Headline/OpenAllocation.lean`, `accounting::position`; the market's free atoms
at a vault balance are the recognized raw atoms minus the seed, allocated user, backing and payable
claim atoms, `validate_vault_ledger`):
- `allocation_within_free`: when `candidate_open_allocation` returns a candidate, the margin and
  the bucket name the same market, which is `Active` without bad debt, the bucket had no allocated
  atoms and no open unsettled position, and the atoms allocated are the ones asked, at least 1, at
  most the bucket's free atoms and at most the market's free atoms.
- `allocation_moves_atoms`: the bucket then has that many fewer free atoms, that many allocated
  atoms (the two still sum to its free atoms before), one open unsettled position and the next
  revision; the margin has that many more allocated user atoms and the next revision; every other
  field of the margin and of the bucket is kept.
- `market_free_after`: the market's free atoms at the same vault balance are then its free atoms
  before, minus the atoms allocated.

Settler reward expiry (`Headline/ExpireRewards.lean`, `accounting::liquidation`; each statement
assumes that the margin encoder, kept opaque, returns on every margin, and that the wide
conversion `atoms_debit_ceil_wide`, kept opaque, returns on the terminal positive quote):
- `expiry_within_pending`: when `candidate_expire_settler_rewards` returns a candidate, the margin
  and the solvency account name the same market, which is settled, with the solvency account
  terminal, collecting and its funding not frozen; the creator surplus is at most the pending
  settler reward atoms; the rest of them moves from the payable claim atoms to the backing atoms;
  no settler reward atoms stay pending; the market's free atoms do not change; and every other
  field of the margin is kept.
- `expiry_without_pending`: without pending settler reward atoms, the margin is unchanged and the
  creator surplus is 0.

Settler reward expiry with its conversion and the margin encoder at d8a4d29f
(`Headline/ExpireExact.lean`; `sc` is the scale of the collateral decimals, `pLo` the low price):
- `debit_value`, `debit_invalid_decimals`, `debit_zero_price`: the debit's value is
  `⌈quote · sc · 2^64 / (price · 10^6)⌉`; decimals outside 6..9 are refused with 72, a zero price
  with 29.
- `answer`: on every input, the expiry answers as its specification of the fields read, of the
  debit's answer and of the encoder's answers.
- `expiry_within_pending`, `expiry_without_pending`: the theorems of `Headline/ExpireRewards.lean`
  with no hypothesis.
- `expiry_closed`: with a closed pool and pending rewards, the backing delta is
  `min(pending, min(⌈quote · sc · 2^64 / (pLo · 10^6)⌉, u64::MAX))`.
- `expiry_open`: with an open pool and pending rewards, no creator surplus: all the pending
  rewards move from the payable claim atoms to the backing atoms.
- `expiry_invalid_decimals`, `expiry_zero_price`: with a closed pool and pending rewards, once the
  other checks pass, bad decimals are refused with 72 and a zero low price with 29.

Solvency encoding check (`Headline/SolvencyEncodes.lean`, `accounting::solvency`; the solvency
encoder, kept opaque, is assumed to return on the account):
- `encodes_to_eq`, `encodes_to_true`: when the encoder writes bytes on the account,
  `solvency_encodes_to` answers whether they are the bytes given, so `true` exactly when they are.
- `encodes_to_refused`: when the encoder refuses the account, the function refuses it with an
  error of the same code.

Live solvency check (`Headline/ValidateLive.lean`, `accounting::solvency`; the solvency encoder,
kept opaque, is assumed to return on the account):
- `validated_is_live`: an account that `validate_live_inactive_unlatched_solvency` accepts is
  `Live`, in the `Inactive` terminal phase, with its terminal funding not frozen, none of its
  market, collateral descriptor, descriptor hash and market margin keys is 32 zero bytes, its last
  joint observation has the identity shape, and the bytes returned are those the encoder writes.

Terminal finalize of a position (`Headline/TerminalFinalize.lean`, `accounting::terminal`; each
statement but the last assumes that the position encoder, kept opaque, accepts the position):
- `ok_notional_zero`: a position that the terminal finalize returns is the position given, or
  that position with its entry notional set to 0; either way it reads as the position given with
  an entry notional of 0 and every other field unchanged.
- `pending_status_refused`: in a pending episode, a vacant, initialized, open or liquidated
  position is refused with `OperationSequenceMismatch` (75).
- `pending_finalized_refused`: in a pending episode, a finalized position that still carries a
  transition nonce, a size, an entry price or notional, a pnl or funding remainder, a funding
  checkpoint, allocated atoms or a terminal gross credit is refused with
  `OperationSequenceMismatch`.
- `settled_notional_refused`: outside a pending episode, a position with an entry notional is
  refused with `InvalidAccountData`.
- `ok_iff`: the terminal finalize lets a position through exactly when, in a pending episode, it
  is collected, or finalized and carrying nothing, or, outside a pending episode, its entry
  notional is 0.
- `Refines.encode_err` (`Interface/TerminalFinalize.lean`): when the encoder refuses the position
  with an error, the terminal finalize returns that error.

Terminal finalize of a position with the position encoder at d8a4d29f
(`Headline/TerminalFinalizeEnc.lean`; the encoder accepts a position whose locked fee is 0 or 100
to 5,000 bps and which `validate_intrinsic` accepts, read through the hand model of `TRUST.md`,
section 4, item 8):
- `answer`: on every position, the terminal finalize returns; it refuses with `InvalidAccountData`
  a position the encoder refuses, and otherwise answers as `Spec/TerminalFinalize.lean`.
- `invalid_refused`: a position the encoder refuses is refused with `InvalidAccountData`.
- `ok_notional_zero`, `ok_iff`: the statements of `Headline/TerminalFinalize.lean` with no
  hypothesis; a position goes through exactly when the encoder accepts it and the conditions of
  `ok_iff` hold.
- `pending_status_refused`, `pending_finalized_refused`, `settled_notional_refused`: the same, on
  a position the encoder accepts.

Bucket appliers and terminal entry (`Headline/BucketApply.lean`, `accounting::{close, terminal}`;
the ring applier, kept opaque, is assumed to return on the owner ring and on the fee ring, and
the margin encoder, kept opaque, to return):
- `close_full_clears`: after a full close, the trader bucket holds no allocated atom and no open
  unsettled position, its free atoms are the plan's, and no field but the two rings, the free
  atoms and the revision changes.
- `decrease_allocated_le`: after a decrease, the bucket's allocated atoms are at most the
  position's allocated atoms, and it has one open unsettled position.
- `decrease_refused`: a decrease by zero, or by at least the position's absolute size, is refused
  with `InvalidArgument`.
- `finalize_keeps_balances`: a terminal finalize changes neither the bucket's free atoms, nor its
  allocated atoms, nor its open unsettled count; only the two rings and the revision.
- `enter_settles`: a market enters its terminal state only from `Active`, `CloseOnly` or
  `SafetyOnly`; its margin is then `Settled`, with the revision plus one, and every other field
  as it was.
- `enter_refused`: from any other lifecycle, the entry is refused with `OperationSequenceMismatch`
  (75).

Bucket appliers and terminal entry with the ring applier and the margin encoder at d8a4d29f
(`Headline/BucketRing.lean`; a ring plan fits when it is disabled or its issue index is below 50;
`applyPlan` is the side `Interface/RingClaim.lean` gives):
- `close_full_answer`, `finalize_answer`: with two plans that fit, the full close and the
  terminal finalize write what `Headline/BucketApply.lean` says, and the owner and fee rings
  `applyPlan` gives on the bucket's rings and the plans.
- `decrease_answer`, `decrease_allocated_le`: the same for the decrease, which keeps at most the
  position's allocated atoms.
- `decrease_refused`: a decrease by zero, or by at least the position's absolute size, is refused
  with `InvalidArgument`, whatever the plans.
- `close_full_panics`, `decrease_panics`, `finalize_panics`: with an owner or fee plan that does
  not fit, the step panics (the decrease once its reduction is accepted).
- `enter_answer`, `enter_settles`, `enter_refused`: the terminal entry of
  `Headline/BucketApply.lean` with no hypothesis on the encoder.

Session arithmetic (`Headline/SessionArith.lean`, `session`):
- `net_return_bounds`: a net return is between −10,000 and 20,000 bps, at most 0 for a loss and
  at least 0 for a gain.
- `net_return_floor`: for a non-zero basis, the size of a net return `r` is the size of the result
  `p` over the basis, in bps, rounded toward zero: `|r| · basis ≤ |p| · 10000`, and, below the cap
  (10,000 for a loss, 20,000 for a gain), `|p| · 10000 < (|r| + 1) · basis`.
- `terminal_loss`: after a loss `p` above `i128::MIN`, the terminal value is `max(basis + p, 0)`, at
  most the basis.
- `long_lived_iff`: a session is long-lived exactly when it spans more than 1,512,000 slots or
  more than 604,800 seconds.
- `status_code`: the legitimacy status code never fails, and is one of 0, 2, 3, 4 and 5.

Admission rules and guard order at 006d4f53 (`Headline/Policy.lean`, `quote::policy`,
`quote::guard`):
- `single_source_tier`: a market whose oracle flags carry a single-source proof passes the policy
  tier test either as tier A on route A with at least one source, venue and correlation group, or
  as tier C on route C with exactly one of each.
- `temporal_depth_single_source`: with a single-source proof, the temporal-depth rule passes a tier
  C market on route C with one source, venue and correlation group, a coverage of at least 9,000
  bps and a dispersion of at most 50 bps, and no other shape.
- `strictest_guard`: the strictest of two guards is one of them, of a precedence at least that of
  each.
- `envelope_iff`: the numeric envelope accepts exactly an activation liquidity of at most
  8,645,182,914,643,402 whose widest notional is below `2^110`; it refuses the others with the
  error 2.

Execution rules at 006d4f53 (`Headline/QuoteExecution.lean`, `quote::execution`, `quote::premium`,
`quote::spread`; a mode and a resize are read as the modes of the same name):
- `wire_codes_distinct`: two modes with the same `(action, mode)` bytes are the same mode.
- `lifecycle_admitted`: an admitted lifecycle is on a market and a runtime of status 1, and is
  either an `Open` on a parent in lifecycle mode 0 or a `CloseFull` on a parent in mode at most 2.
- `notional_open`: an admitted `Open` has a magnitude between the minimum and both the maximum and
  the cap.
- `cached_close_result`: a cached close revision whose result revisions differ from the observed
  ones does not pass.
- `resize_close_full`: a resize answered `CloseFull` is asked in mode `CloseFull`, on a position of
  status 2 and of non-zero size, for a delta of the opposite sign and the same magnitude.
- `smoothed_premium_between`: the smoothed premium always returns, between the previous premium
  and the target.
- `q32_toward_zero`: `q32_from_signed_bps` rounds toward zero: an answer `q` has
  `|q| · 10^4 ≤ |bps| · 2^32 < (|q| + 1) · 10^4`.
- `default_max_spread_le`: the default cap of the total spread is at most 5,000 bps and at most
  twice the base spread.

Protective settlement timeout at 65ad1449 (`Headline/ProtectiveTimeout.lean`,
`accounting::liquidation`):
- `admitted_after_timeout`: an admitted protective settlement is on a `CloseOnly` or `SafetyOnly`
  market with an active non-oracle incident, at least 43,200 slots and 18,000 seconds after the
  incident.
- `admitted_when`: under these conditions, with the time difference inside `i64`, it is admitted.
- `refused_code`: every refusal answers the code 109 (`ProtectiveSettlementNotEligible`).

Wide conversions and secure fills at d8a4d29f (`Headline/ConvertWide.lean`, `convert`, `secure`;
`s` is the scale of 6 to 9 decimals):
- `debit_rounds_up`: for a nonzero price and a quote with `quote · s < 2^192`, a debit `w` is the
  least number of atoms whose value at the price covers the quote:
  `quote · s · 2^64 ≤ w · price · 10^6`, and one atom less does not.
- `payout_rounds_down`: under the same conditions, a payout is the largest number of atoms whose
  value at the price does not exceed the quote.
- `quote_rounds_down`: a quote value is `⌊atoms · price · 10^6 / (s · 2^64)⌋`; a `u64` amount at
  a `u128` price never leaves the envelope.
- `debit_invalid_decimals`, `debit_zero_price`, `debit_out_of_envelope` (and the same for the
  payout and the quote value): refused with `InvalidDecimals` outside 6 to 9 decimals, with
  `ZeroPrice` for a zero price, with `OutOfEnvelope` from `quote · s ≥ 2^192` on.
- `credited_value`: the credited value is the quote value rounded down, times 5000/10000 rounded
  down.
- `cap_min`: `cap_quote_wide` answers the smaller of the value and the cap.
- `open_ok`, `open_refused`: the requirement is twice the initial margin, with its atoms at the
  low price rounded up; refused with `InsufficientFreeAtoms` above the free atoms, with
  `InvalidNarrowing` above `u64`.
- `final_partition`: the atoms debited are the smaller of the debit rounded up and the eligible
  atoms; the covered and uncovered losses add up to the loss.
- `compose_ok`, `compose_inverted`, `compose_out_of_envelope`: the confidence is the half-width of
  the band in bps of the point, rounded up; refused with `InvertedPriceBounds` unless
  `0 < lower ≤ point ≤ upper`, and with `OutOfEnvelope` above 65,535 bps.
- `checked_buy_bounds`, `checked_sell_bounds`: a checked buy fill is at least the oracle price
  and pays at least the quote rescaled to the worse of the two prices; a checked sell fill is at
  least 1 and at most the quote.
- `fill_agrees`, `fill_buy_saturates`, `fill_sell_saturates`: `secure_fill` answers as
  `checked_secure_fill` when it succeeds, `u64::MAX` for a refused buy, 1 or `u64::MAX` for a
  refused sell.

Callers of the conversions at d8a4d29f (`Headline/ConvertCallers.lean`, `accounting::{close,
liquidation, position}`; no hypothesis on a conversion or a fill):
- `degraded_reference_fill`, `degraded_reference_refused`: with a reference, the degraded close
  price takes the checked fill when it answers, and no fill when it refuses.
- `reward_cap_value`, `reward_cap_invalid_decimals`: the reward cap is 50,000,000 quote units
  converted at the upper price and rounded down, `u64::MAX` when that does not fit, and
  `InvalidCollateralProfile` (72) outside 6 to 9 decimals.
- `sufficient_backing`: the capacity check reads the backing's quote value rounded down.
- `pool_fee_debit_rounds_up`, `pool_fee_protocol_rounds_down`, `pool_fee_creator_rounds_down`: the
  Open fee's debit is the charge converted at the lower price bound and rounded up; its protocol
  and creator atoms are their shares converted at the upper bound and rounded down.

Decrease of a position at d8a4d29f (`Headline/Decrease.lean`, `accounting::position`):
- `size_moves_toward_zero`: the absolute size is the position's less the reduction, on the same
  side, and the reduction is above 0.
- `funding_basis_kept`: size times checkpoint plus remainder is the same before and after, with a
  remainder at least 0 and below the new absolute size.
- `notional_is_size`, `revision_plus_one`: the entry notional is the new absolute size; the
  revision grows by 1.
- `refuses_reduction`, `refuses_shape`: a reduction of 0 or of at least the absolute size is
  refused with `InvalidArgument`; a position the shape check refuses, with `InvalidAccountData`.

Decrease plan at d8a4d29f (`Headline/DecreasePlan.lean`, `accounting::close`):
- `allocation_split`: the candidate's allocation and the released share
  `⌊allocated · reduce / |size|⌋` add up to the position's allocation; the released share times
  the absolute size is at most the allocation times the reduction; the candidate keeps part of a
  non-zero allocation.
- `candidate_is_decrease`: the candidate is the decrease of the position by the reduction, at the
  plan's revision.

Increase of a position at d8a4d29f (`Headline/Increase.lean`, `accounting::position`; the three
`U256` operations as `U256Exact` states):
- `allocates`: the candidate holds the position's allocated atoms plus the added atoms, below
  `2^64`.
- `entry_price`: the entry price is
  `(|size| + |delta|) · old · price / (|size| · price + |delta| · old)`, between the old entry
  price and the execution price, rounded up for a long and down for a short.
- `size_funding`: the size moves by `delta`; size times checkpoint plus remainder grows by
  `delta · index`; the revision grows by 1.
- `keeps`: no other field is written.
- `refuses_argument`, `refuses_shape`: a `delta` of 0, of `i64::MIN` or on the other side, or a
  price of 0, is refused with `InvalidArgument`; a position the shape check refuses, with
  `InvalidAccountData`.

Increase of a position with its `U256` operations at d8a4d29f (`Headline/IncreaseExact.lean`): the
theorems of `Headline/Increase.lean` with no hypothesis on the three operations: `answer`,
`allocates`, `entry_price`, `size_funding`, `keeps`, `refuses_argument`, `refuses_shape`.

Funding accrual at d8a4d29f (`Headline/FundingAccrual.lean`, `accounting::solvency`):
- `funding_conserved`: `index · 9000 + remainder` grows by exactly the funding rate of the
  premium times the elapsed slots; the remainder stays between −8999 and 8999.
- `funding_follows_premium`: the funding has the sign of the premium, is 0 inside the 0.05 %
  deadband, and is at most the rate cap times the elapsed slots.
- `revision_on_change`, `same_slot_keeps`: the state and the revision change exactly when the
  target is after the last accrual slot.
- `refuses_live`, `refuses_state`: the live check's refusal is the accrual's; a last accrual slot
  of 0, a remainder out of range or a target before the last accrual slot is refused with
  `InvalidAccountData`.

Funding accrual with the solvency encoder at d8a4d29f (`Headline/FundingAccrualEnc.lean`; the
encoder accepts an account that `validate_intrinsic` accepts, read through the hand model of
`TRUST.md`, section 4, item 8, and whose last joint observation `validate_common` accepts):
- `answer`, `returns`: on every account, premium and target slot, the accrual returns; it refuses
  with `InvalidAccountData` an account the encoder refuses, and otherwise answers as
  `Spec/FundingAccrualM.lean` with an encoder that returns.
- `invalid_refused`, `ok_valid`, `candidate`: an account the encoder refuses is refused with
  `InvalidAccountData`; a candidate is returned only on an account the encoder accepts, and is the
  specification's answer on it.
- `refuses_live`, `refuses_state`: the theorems of `Headline/FundingAccrual.lean` on an account
  the encoder accepts, with no hypothesis on the encoder's answer.
- `encode_total`: the encoder returns on every account.

Joint observation acceptance at d8a4d29f (`Headline/Accept.lean`, `accounting::solvency`; on every
input on which the encoder returns for the account and for the candidate):
- `requires`: an answer that is not a refusal requires secure references both set or both unset,
  a live and inactive account, not frozen, with its four keys set, a live liability candidate of
  its shape, two observations of the identity shape, no funding revision overflow and a funding
  candidate that passes its tests.
- `noWrite_iff`: such an answer is no write exactly when the commit kind is `Observe` and the
  encoder writes the candidate to the account's bytes.
- `commit`: any other answer commits the candidate with the solvency revision plus one, below
  `2^64`, and the candidate's other fields.
- `refuses_secure`: exactly one secure reference set is refused with `InvalidAccountData`.

Joint observation acceptance with the solvency encoder at d8a4d29f (`Headline/AcceptEnc.lean`; the
encoder accepts an account as in `Headline/FundingAccrualEnc.lean`, and `img` is the bytes it
writes for an account it accepts):
- `answer`, `returns`: on every input, the acceptance returns; it answers as `Spec/AcceptM.lean`
  on the encoder's answers for the account and for the candidate (`img`, or `InvalidAccountData`
  for an account the encoder refuses), a commit returned when the encoder accepts it and refused
  with `InvalidAccountData` otherwise.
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

Terminal entry at d8a4d29f (`Headline/TerminalEntry.lean`, `accounting::terminal`):
- `entry_checked`: the account was live, inactive, not frozen, with its four keys set, both
  observations have the identity shape, its four terminal fields were 0, and the observation
  represents its funding revision.
- `candidate_terminal`: the candidate is not live, holds the terminal observation, and has its
  nonce and its revision plus 1.
- `no_second_entry`, `no_entry_on_state`: an entered account is not entered again; nor is an
  account with a terminal field not 0 or an observation of another funding revision.

Terminal entry with the solvency encoder at d8a4d29f (`Headline/TerminalEntryEnc.lean`; the
encoder accepts an account as in `Headline/FundingAccrualEnc.lean`):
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

Closeout capacity refresh at d8a4d29f (`Headline/CloseoutRefresh.lean`, `accounting::liquidation`;
for each answer of the conversion):
- `fresh_certificate`: a written certificate is ready exactly when the margin has no bad debt,
  absorbs the smaller of the converted backing and `u64::MAX`, less the bad debt and floored at 0,
  and is accepted at the margin's revision and the account's solvency revision.
- `refresh_settles`: refreshing the candidate again at the same revisions returns it unchanged.
- `refuses_revision`, `refuses_link`: another revision is refused with `StateVersionMismatch`,
  unlinked accounts, an account not live or a zero observation hash with
  `OperationSequenceMismatch`, before the conversion.

Terminal freeze at d8a4d29f (`Headline/FreezeCore.lean`, `Headline/Freeze.lean`,
`accounting::terminal`; for each answer of the conversion):
- `writes`: the terminal asset is the backing's quote value at the lower price, narrowed to 64
  bits and capped at the terminal positive quote total; the terminal prices and the funding
  freeze slot are the last observation's; the phase is `ClaimsReady`; the transition nonce and
  the solvency revision grow by 1; no other field changes.
- `covers`: the terminal asset is at most the total; the coverage is at most `2^64`, `2^64` for a
  total of 0, otherwise the asset over the total in Q64 rounded down, and `2^64` for a nonzero
  total exactly when the asset is the whole total.
- `requires`, `refuses_shape`, `refuses_link`, `refuses_ready`: the wrapper requires a bucket with
  no allocated atom and no open unsettled position, and a position with no size, price, notional,
  funding or atoms, initialized with nothing written or collected or finalized (otherwise refused
  with `OperationSequenceMismatch`); then linked accounts (otherwise `CollateralProfileMismatch`)
  and the seventeen tests of the freeze (otherwise `OperationSequenceMismatch`).

Closeout refresh and terminal freezes with their conversion at d8a4d29f
(`Headline/QuoteCallers.lean`, `accounting::{liquidation, terminal}`, `convert`; `sc` is the scale
of the collateral decimals, `pLo` the lower price):
- `quote_value`, `quote_invalid_decimals`, `quote_zero_price`: the conversion's value is
  `⌊atoms · price · 10^6 / (sc · 2^64)⌋`; decimals outside 6..9 are refused with 72, a zero price
  with 29.
- `refresh_answer`, `freeze_answer`, `wrap_answer`: on every input, the refresh, the freeze and its
  wrapper answer as their specifications of the fields read and of the conversion's answer.
- `refresh_certificate`: a written certificate absorbs `min(⌊backing · pLo · 10^6 / (sc · 2^64)⌋,
  u64::MAX)` less the bad debt, floored at 0.
- `freeze_writes`, `wrap_writes`: the terminal asset is
  `min(narrow(⌊backing · pLo · 10^6 / (sc · 2^64)⌋), total)`, with the other written fields.
- `refresh_invalid_decimals`, `refresh_zero_price`, `freeze_invalid_decimals`,
  `freeze_zero_price`, `wrap_invalid_decimals`, `wrap_zero_price`: once the checks pass, bad
  decimals are refused with 72 and a zero lower price with 29.

Account codecs (`Headline/SolvencyCodec.lean`, `Headline/PositionCodec.lean`,
`Headline/AccountChecks.lean`, `state::accounts`; the solvency decoder and the two
`validate_intrinsic` on the extraction of a copy of the source, `TRUST.md` section 4):
- `encode_returns` (both files), `jo_encode_returns`, `decode_returns` (both files),
  `jo_decode_returns`, `jo_is_zero_iff`: each encoder, each decoder and `is_zero` return on every
  value and every input (no panic, no divergence).
- `encode_ok_iff`, `jo_encode_ok_iff`: the solvency encoder returns `Ok` exactly when
  `validate_intrinsic` accepts the account and `validate_common` its last joint observation, the
  joint observation encoder exactly when `validate_common` accepts, the position encoder exactly
  when the locked fee is 0 or in 100..=5000 (`fee_ok_iff`) and `validate_intrinsic` accepts.
- `jo_is_zero_iff`, `validate_common_ok_iff`, `validate_common_refuses`: `is_zero` is `true`
  exactly when every field is zero; `validate_common` accepts exactly an all-zero observation or
  one to which none of its refusals (`JoFail`) applies, and refuses the others with
  `InvalidAccountData`; `encode_jo_valid`: the joint observation of an account the solvency
  encoder writes is one of those.
- `encode_layout`, `jo_encode_layout`: the bytes of an `Ok` are laid out field by field
  (`Layout`, `JoLayout`); `layout_bytes` (both files), `jo_layout_bytes`: those bytes are fixed by
  the fields.
- `encode_err_code`, `jo_encode_err_code`, `decode_err_code`, `jo_decode_err_code`: every refusal
  is `InvalidAccountData`.
- `decode_refused_iff`, `jo_decode_refused_iff`: a decoder refuses exactly the inputs that are not
  the bytes of a value its checks accept; `decode_ok_layout`: what it returns is laid out as the
  input and passes those checks; `decode_unique`: two solvency accounts the validations accept,
  laid out as the same input, are equal.
- `decode_encode` (both files), `jo_decode_encode`: decoding the bytes an encoder writes gives back
  the value; `encode_decode` (both files), `jo_encode_decode`: encoding a value the decoder returns
  gives back the input, byte for byte.
- `solvency_ok_iff`, `position_ok_iff`: each `validate_intrinsic` accepts exactly the values whose
  fields pass its checks (`SolvencyOk`, `PositionOk`, the checks of the Rust in its order);
  `solvency_encode_ok_iff`, `position_encode_ok_iff`: the solvency encoder returns `Ok` exactly
  when the account passes `SolvencyOk` and its joint observation is all zero or passes
  `validate_common`, the position encoder exactly when the fee is allowed and the position passes
  `PositionOk`; `solvency_decode_ok`, `position_decode_ok`: every value a decoder returns passes
  those checks.

Close reward record at d8a4d29f (`Headline/RewardCodec.lean`, `state::reward`; 192 bytes):
- `decode_encode`: a record that `encode` accepts decodes back to itself.
- `encode_decode`: bytes that `decode` accepts are encoded back to the same bytes.
- `decode_accepts`: `decode` accepts exactly the bytes that pass its checks (192 bytes, the magic
  `clsrwrd1`, the version 1, bytes 10..16 and 188..192 zero) and whose fields pass the check of
  `encode`; it then returns the fields read at their offsets.
- `decode_refuses`: every refusal of `decode` is `InvalidAccountData`; `decode` never panics.
- `encode_refuses`: `encode` refuses exactly the records whose beneficiary, market, collateral
  descriptor or descriptor hash is 32 zero bytes, with `InvalidAccountData`.

Cross bucket record at d8a4d29f (`Headline/CrossBucketCodec.lean`, `state::cross`; 256 bytes):
- `decode_encode`, `encode_decode`, `decode_refuses`: as for the close reward record.
- `decode_accepts`: `decode` accepts exactly the bytes that pass its checks (256 bytes, the magic
  `xcrsbv10`, the version 1, bytes 12..16 and 208..256 zero) and whose fields pass the check of
  `encode`; it then returns the fields read at their offsets.
- `encode_refuses`: `encode` refuses exactly the records whose collateral decimals are outside
  6..=9, whose mint shape is outside 1..=3, or whose trader root, owner, collateral mint, token
  program or vault is 32 zero bytes, with `InvalidAccountData`.

Cross allocation record at d8a4d29f (`Headline/CrossAllocationCodec.lean`, `state::cross`; 320
bytes; the status is read as its discriminant):
- `decode_encode`, `encode_decode`, `decode_refuses`: as for the close reward record.
- `decode_accepts`: `decode` accepts exactly the bytes that pass its checks (320 bytes, the magic
  `xcrsav10`, the version 1, bytes 11..16 and 248..320 zero, a status byte below 5) and whose
  fields pass the check of `encode`; it then returns the fields read at their offsets.
- `encode_refuses`: `encode` refuses exactly the records whose cross bucket, position, cross
  sub-bucket, market, collateral descriptor or descriptor hash is 32 zero bytes, or whose status
  refuses its amounts, with `InvalidAccountData`: Ready with any of funded, required margin or
  returnable atoms not zero; Active with funded or required margin zero or returnable not zero;
  Reserved with funded or required margin zero, required margin above funded, or returnable not
  zero; PendingReturn with funded zero; Swept with any of the three not zero.

Order intent record at d8a4d29f (`Headline/OrderIntentCodec.lean`, `state::orders`; 640 bytes;
an `i64` field is written as its 64 bits):
- `decode_encode`, `encode_decode`, `decode_refuses`: as for the close reward record.
- `decode_accepts`: `decode` accepts exactly the bytes that pass its checks (640 bytes, the magic
  `orderv1_`, the version 1, byte 15 and bytes 534..536 and 608..640 zero) and whose fields pass
  the check of `encode`; it then returns the fields read at their offsets.
- `encode_refuses`: `encode` refuses exactly the records that fail one of its four checks, with
  `InvalidAccountData`: the field check (kind 1 to 3, side 1 or 2, status 1 to 8, the six keys
  not 32 zero bytes, nonce, expiry slot and revision not 0, expiry time above 0, flags below 2,
  flags 0 exactly when the extension is 32 zero bytes); the nonce domain (a limit open order,
  kind 1, refuses a nonce from 2^63, a close order a nonce below 2^63); the reservation (a limit
  open order refuses when "status 1" differs from "reserved atoms, limit price and signed size
  not 0 and the signed size not `i64::MIN`"); the trigger (a close order refuses a trigger basis
  other than 1, a zero trigger price, maximum close size or minimum execution price, or a maximum
  execution price below the minimum).

Stored oracle evidence (`Headline/OracleStored.lean`, `oracle::stored`):
- `age_ok_accepts`: `age_ok` never panics, and answers `true` exactly when `oldest ≠ 0`,
  `oldest ≤ published ≤ slot`, `slot ≤ oldest + policy_age` and `slot ≤ oldest + cap`, with a cap
  of 2 slots in Live mode and 8 in voluntary stored mode.
- `age_ok_live_two`, `age_ok_stored_eight`: an accepted observation is at most 2 slots old in Live
  mode, at most 8 in voluntary stored mode.
- `age_ok_live_then_stored`: what Live accepts, voluntary stored accepts.
- `age_bounds`: `age_bound` is the policy age capped at 8, `live_age_bound` capped at 2; neither
  panics.
- `flag_values`, `flag_round_trip`, `from_flag_bit7`: the flag byte is 0 or 128; it reads back as
  its mode; a byte reads as voluntary stored exactly when it is at least 128 (bit 7), whatever its
  other bits.
- `persisted_cells_refuses`: never panics; refused, with `InvalidInstructionData`, exactly on the
  five conditions above.
- `persisted_cells_stored`, `persisted_cells_live`, `persisted_cells_masked`: what an accepted
  answer persists, by topology bit and mask.
- `persisted_cells_canonical`: one encoding for each answer.
- `raw_slot_reads`, `raw_slot_long`: `raw_slot` never panics, reads the u64 at the offset above, is
  refused exactly when the snapshot is too short, and never at 148 bytes or more.
- `u16a_reads`, `u32a_reads`, `u64a_reads`, `i64a_reads`, `u128a_reads`: the little-endian value of
  the 2, 4, 8, 8 (as the 64 bits of the `i64`) or 16 bytes at the offset when they are inside the
  data, `InvalidInstructionData` when they are not; never a panic.
- `evidence_flags`, `age_caps`, `layout_consts`: the constants of `stored.rs` (flag bits, age caps,
  the evidence mask at payload byte 147, version 2, seed `feed_evidence_v2`, magic `CLDFEV02`) and
  the constant assertion.

The same statements on the extraction itself: the overlay's.

Composite oracle accounts (`Headline/OracleComposite.lean`, `oracle::composite`):
- `layout_accepts`, `layout_accepted`, `layout_refuses`, `layout_refusal_code`: `layout` never
  panics; what it accepts, with the layout it gives; every account outside those conditions is
  refused, and every refusal is `InvalidAccountData`.
- `component_rows`, `converter_rows`: where component row `r` and its ring lie in an accepted layout
  (`670 + 160n + stride·r`, ring `ring` bytes later), the converter region after the component
  rows, converter row `k` at `converter + 1,797 + 944k`, its ring 400 bytes later; `Layout::row` and
  `Layout::ring_at` return these offsets.
- `classify_degraded_short_panics`, `classify_degraded_answer`, `classify_degraded_refuses`,
  `classify_degraded_refusal_code`: the panic case; an answer is 0, 1 or 2 with its conditions;
  the refusals with their conditions, each `InvalidAccountData`.
- `component_span_ok_true`, `component_span_ok_refuses`, `component_span_ok_refusal_code`: the
  component span as a test on every component slot, and its refusals.
- `snapshot_age_ok_short`, `snapshot_age_ok_refusal_code`, `snapshot_age_ok_fresh`,
  `snapshot_age_ok_degraded`, `snapshot_age_ok_carried`: the snapshot age in its three branches,
  each as an exact condition on the publication slot, the oldest component slot, the current slot,
  the CFC ages and every component slot.
- `conversion_feed_id_none`, `conversion_feed_id_some`, `notice_kind_value`, `facts_copied`: the
  converter feed id (none without a converter, else the 32 bytes at `converter + 16`), the notice
  byte, and the 11 facts copied byte for byte.

Evidence layout and live depth (`Headline/OracleEvidenceLayout.lean`, `oracle::evidence`):
- `layout_returns`, `layout_refusal_code`, `layout_accepted`: on at most 10 rows in all and an
  account of at most 10 MiB, `layout` never panics; every refusal is `InvalidAccountData`; an
  accepted geometry has its records from the end of the rows inside the account, `n + s` rows, row
  `r` at its offset (`1558 + 944r` for the feed's rows, the converter's rows after its 1,797-byte
  block), the converter at `1558 + 944n`, and empty slots from `n + s` to 9.
- `classic_live_depth_returns`, `classic_live_depth_refusal_code`, `classic_live_depth_accepted`: on
  an account of 651 bytes to 10 MiB whose bytes 649 and 650 add up to at most 10,
  `classic_live_depth` never panics; every refusal is `InvalidAccountData`; an accepted depth comes
  with an accepted layout and a non-zero mask (u64 at 294), and is from 1 to `2^128 − 1`.

Oracle byte readers and caps (`Headline/OracleCaps.lean`, `oracle::caps`):
- `u16a_reads`, `u64a_reads`, `i64a_reads`, `u128a_reads`: each reader returns the little-endian
  value of its 2, 8, 8 (bit pattern) or 16 bytes when they are inside the data, and
  `InvalidInstructionData` otherwise, never panicking.
- `bad_code`: `bad` is `InvalidAccountData`.
- `live_cap_mode_iff`: the live caps apply exactly to the point mode 3 and the dual mode 5.
- `live_point_market_cap_bound`: the live market cap is `10 × depth`, saturating at `u128::MAX`,
  exact when it fits, never below the position cap `3 × depth`.
- `secure_caps_bound`: the secure caps are `25 ×` and `35 ×` the floor (saturating), the position
  cap
  at most the shared cap, exact when `35 × floor` fits.
- `point_caps_choice`: `point_caps` gives the secure caps exactly with the secure lift, and the
  sampled
  caps (at most a tenth and a quarter of the floor) otherwise; the position cap is at most the
  shared
  cap.
- `span_fits`, `span_refuses`: `span` returns both clocks as `u32` exactly when both are in
  `0 ..= u32::MAX`, and refuses with `InvalidAccountData` otherwise.
- `meet_intervals`, `meet_none`: `meet` of two intervals is `(max start, min end)`; `None` leaves
  the
  other support.

Sampled floor and leg overlap (`Headline/OracleCapsSampled.lean`, `oracle::caps`):
- `sampled_floor_usdc_converts`, `sampled_floor_usdc_refuses`: `sampled_floor_usdc` returns
  `⌊F · L · 10^6 / (10^d · 2^64)⌋` when `d ≤ 18`, `L ≠ 0`, `F · L · 10^6 < 2^256` and
  `⌊F · L · 10^6 / 10^d⌋ < 2^192`, and `InvalidAccountData` when one of them fails, never panicking.
- `sampled_floor_usdc_unit`: at six quote decimals and the unit price `L = 2^64`, an accepted
  conversion is the floor itself.
- `overlap_point`: a non-empty leg list whose legs are all `POINT` gives `POINT`.
- `overlap_refuses`, `overlap_refusal`: `overlap` refuses, always with `InvalidAccountData`, exactly
  on
  a sampled leg set (more than one real leg or a `POINT` leg, and a sampled real leg) with a real
  leg
  without support or a common support missing, inverted or shorter than 120 s.
- `overlap_unsampled_accepts`: an unsampled leg set that is not all `POINT` is never refused; it
  gives
  `None` when a real leg has no support, else the common support of the real legs.
- `overlap_sampled_inside`: an accepted sampled leg set gives a common support `(s, e)` with `s ≤
  e`, at least 120 s long, inside the interval of every leg that is not `POINT`.

Feed depth and live cap (`Headline/OracleFeedDepth.lean`, `oracle::admission`, on the program's own
text at 88c321dd,
for every answer of `classic_live_depth`, which is extracted with them); the same theorems on the
account
domain with no premise on that answer follow, in `Headline/OracleFeedDepthDomain.lean`:
- `feed_depth_live_error`: an error of the live depth is the answer of `feed_depth_usd`.
- `feed_depth_short`: under an answer `Ok` of `classic_live_depth` on data of at most 650 bytes,
  `feed_depth_usd` refuses with `InvalidAccountData`. The program's `classic_live_depth` fails on
  such data, so for the program the premise never holds and the theorem states nothing; the
  program's three functions fail there (`FailsOutside` below).
- `feed_depth_six`: an accepted 6-decimal feed depth is at most the live depth and at most the
  completed depth of every counted row; every row below the row count was accepted, and the count is
  at most the row count.
- `feed_depth_not_ready`: a counted row whose completed window is not ready (version not 1, end slot
  0
  or before the minimum end slot, completed depth 0) makes `feed_depth_usd` refuse.
- `feed_depth_nine`: an accepted 9-decimal (SOL-quoted) depth is the conversion `sampledFloorUsdc d
  L 9`
  of the rows' depth `d` through the snapshot's lower bound `L`.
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
  `classic_live_depth`, a configuration not inside the data gives `InvalidAccountData` and a
  missing lower bound `InvalidInstructionData`. For the program an answer `Ok` puts the
  configuration and, with the snapshot flag, the lower bound inside the data
  (`config_inside_of_answer`, `lower_inside_of_answer` below): the premises never hold together
  and the two theorems state nothing about the program.
- `feed_depth_refusal`: every refusal of `feed_depth_usd` after a live depth is one of those, with
  its
  code, or data of at most 650 bytes (`InvalidAccountData`, under the premise of
  `feed_depth_short`); for
  the program, short data, a missing configuration and a missing lower bound do not occur after an
  answer `Ok`.
- `live_cap_le_cap`, `live_cap_budget`: an accepted live cap is `min(d · multiple / 10^4, 5 ·
  10^10)`
  for the accepted feed depth at minimum end slot 0 (2,500 bps for one counted row, else 10,000), so
  never above `5 · 10^10`.
- `live_cap_depth_error`, `live_cap_overflow`, `live_cap_refusal`: `live_cap` refuses exactly in two
  cases: a refusal of `feed_depth_usd` at minimum end slot 0 (same code), or `InvalidAccountData`
  after an accepted feed depth `(d, k)` whose product `d · multiple(k)` leaves 128 bits.

Feed depth and live cap on the account domain (`Headline/OracleFeedDepthDomain.lean`, from
`Interface/OracleFeedDepthDomain.lean`; no premise on an answer of `classic_live_depth`; the domain
`Domain`: an account of 651 to 10,485,760 bytes whose row counts add up to at most 10):
- `Refines`: on the domain, `classic_live_depth`, `feed_depth_usd` and `live_cap` return
  `classicLiveDepth` of the account, `feedDepthUsd` of it and `liveCap` of it, with their codes;
  `Refines.of_callee` composes it from the statements of `Interface/OracleFeedDepth.lean` (for
  every answer of the callee) and the live depth's own statement on the domain.
- `FailsOutside`: on at most 650 bytes, and on more than 650 bytes with row counts adding up to
  more than 10, the three functions fail; it is proven for the program's extraction, as `Refines`
  is. `domain_zeros651`: an account of 651 zero bytes is in the domain; `not_domain_rows11`: an
  account of 651 bytes whose byte 649 is 11 is not.
- `live_returns`, `live_ok`, `live_err`: on the domain `classic_live_depth` returns, and its answer
  is read from `classicLiveDepth` of the bytes.
- `live_cap_le_cap_on`, `live_cap_budget_on`, `live_cap_depth_error_on`, `live_cap_overflow_on`,
  `live_cap_refusal_on`: the five theorems on `live_cap` above, on the domain, with no premise on
  the live depth.
- `feed_depth_not_ready_on`: a counted row whose completed window is not ready makes
  `feed_depth_usd` refuse, whatever the live depth.
- `feed_depth_live_error_on`, `feed_depth_six_on`, `feed_depth_nine_on`, `feed_depth_first_row_on`,
  `feed_depth_decimals_on`, `feed_depth_conversion_on`: the theorems on `feed_depth_usd` above,
  with a condition on `classicLiveDepth` of the bytes in place of the answer of
  `classic_live_depth`.
- `feed_depth_refusal_on`: every refusal of `feed_depth_usd` on the domain is a refusal of the live
  depth (same code) or one of the refusals after an accepted live depth, with its code; the
  missing configuration and the missing lower bound listed there never occur.
- `config_inside`, `lower_inside`: after an accepted live depth of the specification the
  configuration and, with the snapshot flag, the lower bound are inside the data (the accepted
  layout ends at the end of the data, after them). `config_inside_of_answer`,
  `lower_inside_of_answer`: the same for an answer `Ok` of `classic_live_depth` of a model stated
  on the domain and failing outside it, as the program is, at any length.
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

Feed depth in 9 decimals with a converter row (`Headline/OracleFeedDepthSnapshot.lean`,
`Headline/OracleFeedDepthSnapshotZero.lean`): on an account of 5,251 bytes with one feed row and one
converter row, quoted in 9 decimals, with a lower bound of 1 in Q64 (`withSnapshot 1`),
`feed_depth_usd` at minimum end slot 0 accepts `(65, 1)` (`nine_witness`) and the lower bound is
inside the data (`lower_inside_witness`, `lower_inside_of_answer_witness`); with a lower bound of 0
the conversion refuses and so does `feed_depth_usd`, with `InvalidAccountData`
(`conversion_witness`).

Generation bytes (`Headline/RouteGeneration.lean`, `oracle::route`):
- `generation_bytes`: `generation` returns the 8 bytes at 512..520 when the account has 520 bytes or
  more, and `InvalidAccountData` otherwise.

Activation depth (`Headline/RouteActivation.lean`, `oracle::route`):
- `activation_refuses`, `activation_refusal`: `activation_depth_quote_e6` refuses with
  `OutOfEnvelope`
  exactly when the seed, the low price or the normalized cap is zero or the collateral decimals are
  outside 6..9, and with no other error.
- `activation_value`, `activation_spec`: otherwise it returns
  `min(⌊⌊seed · price · 10^6 / (10^d · 2^64)⌋ · 5000 / 10000⌋, cap)`; it never panics and no `U256`
  step overflows.
- `activation_le_cap`, `activation_le_half_value`: an accepted depth is at most the cap and at most
  half the seed's quote value at the low price.
- `activation_mono_seed`, `activation_mono_price`: a larger seed, or a larger low price, all else
  equal, never gives a smaller accepted depth.

Snapshot liveness (`Headline/OracleLiveness.lean`, `oracle::liveness`):
- `classify_never_fails`, `classify_live`: `classify` never panics or fails, on any slice, and its
  answer reads as the specification's classification of the byte values.
- `classify_bad_header`: without a valid header (512 bytes, magic `MIMIRSNP`, version 0, length
  field
  512), `classify` answers `Malformed(Header)`.
- `classify_fresh_iff`: `classify` answers `Fresh` exactly on a valid header, status byte 104 zero
  and
  zero liveness bytes 156..188.
- `classify_malformed`, `classify_validated`: every `Malformed(r)` answer is a bad header
  (`Header`),
  status 0 with nonzero liveness bytes (`LivenessVersion`), or status nonzero and the refusal `r` of
  `validate_degraded`, whose 16 rules are checked in the Rust order; with a valid header and a
  nonzero status, `classify` answers what `validate_degraded` answers.
- `classify_degraded`: a `Degraded` answer has a valid header, status 1, price state 1 or 2 (byte
  185), a nonzero condition (180), `0 < since ≤` the published slot, a nonzero carried slot not
  after
  the published slot, a carried shape and the carried interval `0 < lower ≤ price ≤ upper` (216,
  200,
  232); its fields are those bytes.
- `classify_cold`: a `Cold` answer has a valid header, status 1, a zero carried slot, no price
  (state
  2), a zero freshness byte 108, a nonzero condition, `0 < since ≤` the published slot and a nonzero
  plan hash (262..294).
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

Margin account codec (`Headline/MarginCodec.lean`, `state::accounts`):
- `decode_encode`, `encode_decode`: when `encode` returns bytes, `decode` of a slice holding them
  returns the same margin; when `decode` returns a margin, `encode` of it returns the bytes that
  were decoded (every byte of the account is read or checked).
- `decode_accepts_iff`, `decode_fields`, `decode_refusal`: `decode` returns a margin exactly on
  bytes that pass `LayoutOk` and whose fields pass `validate`; that margin reads as the fields at
  the offsets of `layout`; every refusal is `InvalidAccountData`, or on bytes that pass `LayoutOk`
  the refusal of `validate` (`InvalidAccountData` or `ArithmeticOverflow`).
- `encode_returns_iff`, `encode_bytes`, `encode_refusal`: `encode` returns bytes exactly on the
  margins that `validate_intrinsic` accepts, those bytes are the layout of the margin, and a
  refusal of `encode` is a refusal of `validate_intrinsic` with the same code.
- `validate_accepts`, `validate_refusal`: what a margin that `validate_intrinsic` accepts
  satisfies (creator fee share at most 2,500 bps, pending settler reward at most the claims
  payable, a `Closed` margin holds nothing, the first-seeded and incident pairs set or unset
  together, the seed, allocated user atoms, backing and claims payable below `2^64` together and
  at most the recognized raw atoms); its refusals are `InvalidAccountData` or
  `ArithmeticOverflow`.
- `free_user_atoms`: when `free_user_atoms_total` returns `f`, the vault holds at least the
  recognized raw atoms and `f` plus the seed, allocated user atoms, backing and claims payable is
  exactly the recognized raw atoms.
- `encode_write_recognized`, `encode_write_revision`, `encode_write_status`: writing a value in
  place at bytes 176..184, 184..192 or 9 of the encoded bytes gives the layout of the same margin
  with that recognized raw atoms, revision or status, every other byte unchanged.

Owner bucket codec (`Headline/BucketCodec.lean`, `state::accounts`):
- `decode_encode`, `encode_decode`, `decode_encode_trader`, `decode_encode_cross`: with the same
  role, `decode_with_role` reads back what `encode_with_role` writes, and `encode_with_role` of
  what `decode_with_role` returns gives back the bytes that were decoded; the same for `encode`
  with `decode` and `encode_cross` with `decode_cross`.
- `decode_other_role`, `decode_cross_refuses_trader`, `decode_refuses_cross`: the bytes written
  for one role are refused with `InvalidAccountData` by the decoder of any other role (byte 9
  holds the role); a trader bucket is never read as a cross bucket, nor the other way.
- `decode_accepts_iff`, `decode_trader_accepts_iff`, `decode_cross_accepts_iff`, `decode_fields`,
  `decode_valid`, `decode_refusal`: `decode_with_role` returns a bucket exactly on a role 1 or 2
  and bytes that pass `LayoutOk` for its magic (`decode`: the trader magic and role 1;
  `decode_cross`: the cross magic and role 2); the bucket reads as the fields at the offsets of
  `layout` and passes `Valid`; every refusal is `InvalidAccountData`.
- `encode_returns_iff`, `encode_bytes`, `encode_refusal`: `encode_with_role` returns bytes exactly
  on a bucket that passes `Valid` and a role 1 or 2, those bytes are the layout with the magic of
  the role, and every refusal is `InvalidAccountData`.
- `encode_write_revision`, `encode_write_free`, `encode_write_allocated`, `decode_of_layout`,
  `decode_written_revision`, `decode_written_free`, `decode_written_allocated`: writing the 8
  little-endian bytes of a value in place at bytes 1048..1056 (bucket revision), 184..192 (free
  atoms) or 192..200 (allocated atoms) of the encoded bytes gives the layout of the same bucket
  with that value, every other byte unchanged; for a value below `2^64`, `decode_with_role` with
  the same role reads those bytes as the same bucket with that value.
- `ring_read_write`: where the 400 bytes fit, `read_u64_array` at the offset where
  `write_u64_array` wrote a ring returns that ring.
- `read_u64_array_ok_iff`, `write_u64_array_ok_iff`, `read_u64_array_refusal`,
  `write_u64_array_refusal`: on every slice and offset, the reader returns a ring, and the writer
  `Ok`, exactly when the 400 bytes fit inside the slice; every refusal of either is
  `InvalidAccountData`, and the slice that the writer then returns holds the bytes of its
  `(length - offset) / 8` first cells at the offset, every other byte unchanged.

Account bytes (`Headline/AccountsWrite.lean`, `state::accounts`):
- `write_u64_puts` (and `write_u16_puts`, `write_u32_puts`, `write_u128_puts`): `write_u64`
  never panics; it returns `Ok` when `off + 8` is at most the length of the output, and the
  little-endian value of the 8 bytes at `off` is then the value written, every other byte
  unchanged; otherwise it returns `InvalidAccountData` and the bytes are unchanged.
- `write_i64_puts` (and `write_i16_puts`, `write_i128_puts`): the same, the bytes read as a two's
  complement number; `write_bytes_puts`, `write_array32_puts`, `write_u8_puts`: the bytes at
  `off` are those written.
- `read_i16_write_i16`, `read_i64_write_i64`, `read_i128_write_i128`: a number written at an
  offset whose bytes are inside the output is read back at that offset; `read_u16_write_u16`,
  `read_u32_write_u32`, `read_u64_write_u64`, `read_u128_write_u128`,
  `read_array32_write_array32`, `read_bytes_write_bytes`: the same with the readers of
  `Interface/AccountsRead.lean`.
- `read_u192_write_u192`: the limbs of a `U192VNext` written by `write_u192` are those
  `read_u192` reads back; `write_u192_ok_iff`: `write_u192` returns `Ok` exactly when
  `off + 24` is at most the length of the output.
- `decode_header_encode_header`: on an output of at least 11 bytes, `encode_header` writes the
  magic, the layout version 1, the domain and the bump in bytes 0..11, keeps the others, and
  `decode_header` accepts the output with its length and the same magic; `encode_header_ok_iff`:
  `encode_header` returns `Ok` exactly when the output has at least 11 bytes.
- `encode_prefix_puts`: on an output of at least 120 bytes, `encode_prefix` writes the market,
  the incarnation (8 bytes, little-endian), the descriptor and its hash in bytes 16..120 and
  keeps the others; `encode_prefix_ok_iff`: it returns `Ok` exactly when the output has at least
  120 bytes.
- `read_i16_checked`, `read_i64_checked`, `read_i128_checked`, `read_u192_checked`: each reader
  returns the value of its bytes when they are inside the input, and `InvalidAccountData`
  otherwise.
- `decode_header_iff`: `decode_header` returns `Ok` exactly when the input has the given length,
  its first 8 bytes are the magic and its byte 8 is 1; `require_zero_iff`: `require_zero`
  returns `Ok` exactly when `start ≤ end ≤ len` and the bytes from `start` to `end` are all
  zero; `u192_is_zero_iff`: `U192VNext::is_zero` answers `true` exactly when its three limbs are
  zero. Each refusal is `InvalidAccountData`.

Oracle frontier (`Headline/OracleFrontier.lean`, `oracle::frontier`):
- `validate_f1_rules`, `validate_o1_rules`, `validate_witness_rules`: never panic (on 253, 430,
  302 bytes or more); answer the first failing rule of the code's order, else `Ok(())`.
- `validate_f1_accepts`, `validate_o1_accepts`, `validate_witness_accepts`: accepted exactly on
  their rules.
- `validate_f1_refuses`, `validate_o1_refuses`, `validate_witness_refuses`,
  `validate_frontier_refuses`: refused with a rule exactly when it is the first failing rule;
  `ruleStr_inj`: the 25 rule names are distinct.
- `validate_frontier_not_fresh_iff`: `not-fresh` exactly when the snapshot is not 512 bytes or
  byte 104 is not 0.
- `validate_frontier_rules`, `validate_frontier_not_fresh`, `validate_frontier_accepts`: the
  rule chain of `validate_frontier` (freshness, then by source), the freshness refusal, and
  acceptance by source.
- `decode_f1_none`, `decode_o1_none`: when the decoders return no record.
- `f1_valid_decodes`, `reader_f1_decodes`: a validated F1 block (or one the reader dispatch
  accepts) decodes, with every guarantee above.
- `o1_valid_decodes`, `witness_index_lt_five`: a validated O1 block decodes, its mask is one of
  five bits, a witness index is below 5.
- `reader_block_ok_iff`, `deep_slots_ok_iff`, `has_f1_iff`, `kind_of_none`, `kind_of_some`: the
  dispatch tests and the kinds of a code, never panicking.
- `toR_ok_iff`, `ok_toR_iff`, `toR_err_iff`, `ok_toR_err_iff`: reading the answers.

The same statements on the extraction itself: the overlay's.

Oracle evidence records (`Headline/OracleEvidence.lean`, `oracle::evidence`):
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

Maintenance check, binding, liability store and error codes (`Headline/AccountingMod.lean`,
`accounting/mod.rs`):
- `maintenance_admitted`: `validate_maintenance_liquidation_vnext` answers `Ok` exactly when the
  decimals have a scale, the low price is not 0, the collateral value fits in `u64`, the equity
  fits in `i128`, the requirement fits in `u64`, and the equity is at most the requirement.
- `maintenance_answer`: an admitted check answers the equity (the collateral value rounded down
  plus the owner delta) and the requirement (the maintenance rate of the notional rounded up),
  with the equity at most the requirement and both roundings characterized.
- `maintenance_mono`: the rule never protects a weaker position: a liquidation admitted on a
  position stays admitted when its allocated atoms, its low price (not 0) or its owner delta are
  lower, or its notional or maintenance rate higher with a requirement that still fits in `u64`.
- `maintenance_invalid_decimals` (72), `maintenance_zero_price` (29),
  `maintenance_value_overflow` (12), `maintenance_equity_overflow` (12),
  `maintenance_requirement_overflow` (12), `maintenance_above` (108): each refusal with its
  condition.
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

Feed account reserved tail at d8a4d29f (`Headline/FeedOiTail.lean`, `state::feed_oi`):
- `ok_iff`: `reserved_tail_is_zero` never fails, and returns `true` exactly when bytes 24 to 39 of
  the reserved field are zero.
- `nonzero_false`: a nonzero byte at an index from 24 to 39 makes it return `false`.

Episode record at d8a4d29f (`Headline/EpisodeCodec.lean`, `state::episode`):
- `decode_encode`: when `encode` accepts a record, `decode` of its bytes gives the record back.
- `encode_decode`: when `decode` accepts bytes, `encode` of the record gives the same bytes back.
- `encode_refuses`: `encode` refuses with `InvalidAccountData` exactly when the status is not 1, 2
  or 3, a flag bit outside the three flags is set, or an armed episode has a nonzero sealed slot,
  sealed timestamp or final nonce.
- `decode_refuses`: `decode` refuses with `InvalidAccountData` exactly when the bytes fail its
  checks (256 bytes, magic `vnepis01`, version 1, bytes 12..16 and 232..256 zero) or the fields
  fail the checks of `encode`; it never panics.
- `net_pnl_exact`: `net_pnl_quote_e6` never fails and returns the gross credit minus the loss
  minus the fee, exactly.

Matcher prestate at d8a4d29f (`Headline/MatcherCapture.lean`, `state::matcher`):
- `capture_fields`: `capture` never fails and returns the market's position obligation count and
  the runtime's inventory skew, oracle premium, volatility EMA and represented funding revision,
  unchanged.
- `capture_depends_only`: two calls on accounts that agree on these five fields return the same
  prestate.

Matcher market record at d8a4d29f (`Headline/MarketCodec.lean`, `state::matcher`):
- `encode_fields`: `encode` never fails, whatever the array it writes into, and returns the 576
  bytes of the record, each field at the offset `decode` reads it from.
- `encode_ignores_out`: `encode` does not depend on the previous content of the array.
- `decode_encode`: when the record passes `valid`, `decode` of the bytes `encode` writes gives the
  record back.
- `encode_decode`: when `decode` accepts bytes, `encode` of the record writes the same bytes.
- `decode_accepts`, `decode_fields`: what `decode` accepts, and the record it returns reads as
  the fields at their offsets.
- `decode_refuses_length` (40), `decode_refuses_discriminator` (41), `decode_refuses_version`
  (42), `decode_refuses_reserved` (43), `decode_refuses_close_phase` (43),
  `decode_refuses_consts` (42): each refusal of `decode`, its code and its condition, in the
  order of the Rust checks.

Matcher runtime record at d8a4d29f (`Headline/RuntimeCodec.lean`, `state::matcher`):
- `encode_fields`, `encode_ignores_out`, `decode_encode`, `encode_decode`: as for the market
  record, with 512 bytes.
- `decode_accepts`, `decode_fields`, `decode_ranges`: what `decode` accepts; the record it
  returns reads as the fields at their offsets and passes the range checks.
- `decode_in_recovery`: a record returned with oracle status 4 has guard level 4 and a canonical
  recovery candidate.
- `decode_not_recovery`: a record returned with another oracle status has its recovery fields
  zero.
- `decode_refuses_length` (40), `decode_refuses_discriminator` (41), `decode_refuses_version`
  (42), `decode_refuses_reserved` (43), `decode_refuses_gap` (43), `decode_refuses_ranges` (43),
  `decode_refuses_recovery` (43): each refusal of `decode`, its code and its condition.

Matcher position readers at d8a4d29f (`Headline/MatcherPositionCodec.lean`, `state::matcher`):
- `locator_accepts`, `locator_fields`: when the locator reader accepts, and that the locator it
  returns reads as the bytes at 304, 336, 368 and 376.
- `locator_refuses_length` (40), `locator_refuses_lifecycle` (43), `locator_refuses_shape` (43):
  each refusal and its condition.
- `locator_open`, `locator_closed`: with status 2 the locator returned has two nonzero, different
  keys; with another status it is zero.
- `locator_basic`: accepted data has a pending byte 0 or 1, at least 416 bytes, bytes 414..416
  zero and byte 413 equal to the flags (pending, forced-close kind).
- `locator_not_pending`: not pending, the closed slot and closed timestamp are zero.
- `locator_pending`: pending, the status is 2 to 5, the open nonce is nonzero, a zero closed slot
  forces a zero closed timestamp, and a zero terminal nonce forces a zero closed slot.
- `locator_pending_open`, `locator_pending_closing`, `locator_pending_final`: pending with status
  2, the final and terminal nonces, the closed slot and timestamp are zero; with status 3, the
  terminal nonce and the closed slot are nonzero and the final nonce is zero; with status 4 or 5,
  the final nonce is nonzero and a nonzero terminal nonce forces a nonzero closed slot.
- `decode_accepts`, `decode_fields`, `decode_checks`: what the position reader accepts, that the
  position it returns reads as the fields at their offsets, and the checks it passes.
- `decode_locator_accepts`: when the position reader accepts, the locator reader accepts the same
  data with the status returned.
- `decode_forced_kind`: the forced-close kind of an accepted position is 0, 1 or 2.
- `decode_refuses_length` (40), `decode_refuses_discriminator` (41), `decode_refuses_version`
  (42), `decode_refuses_reserved` (43), `decode_refuses_gap` (43), `decode_refuses_accrued` (43),
  `decode_refuses_status` (43), `decode_refuses_locator` (the locator reader's code),
  `decode_refuses_forced` (43): each refusal and its condition, in the order of the Rust checks.

Live close at f1d121a7 (`Headline/LiveClose.lean`, `accounting::close`):
- `close_returns`, `close_full_returns`: `plan_live_close` and `plan_live_close_full` return on
  every input: no panic, no failed arithmetic check.
- `close_accepted`, `close_full_accepted`: in an accepted close, the owner's claim plus the fee
  claim is the gross claim, the gross credit paid in atoms at the high price (rounded down), at
  most the backing after the debit; the margin's backing, the claims payable and the bucket's free
  atoms after the plan are those before plus the position's allocation; the allocated total drops
  by the allocation; the debit is at most the bucket's free atoms plus the allocation; the position
  is finalized at its next nonce, with no beneficiary reward.
- `close_profile`: a close whose solvency account, bucket or position names another market,
  incarnation, collateral descriptor or descriptor hash is refused with
  `CollateralProfileMismatch` (73).
- `close_sequence`: with the bindings in order, a close on a market not `Active`, `CloseOnly` or
  `SafetyOnly`, a solvency account not live or not `Inactive`, a bucket without exactly one open
  unsettled position or a position not at the expected final nonce is refused with
  `OperationSequenceMismatch` (75).

Live decrease at f1d121a7 (`Headline/LiveDecrease.lean`, `accounting::close`), on every input on
which the position encoder returns (`TRUST.md`, section 5, item 96):
- `decrease_returns`: `plan_live_decrease` returns: no panic, no failed arithmetic check.
- `decrease_accepted`: the slice takes `⌊allocated · reduce / |size|⌋` of the allocation, at most
  the allocation, and the position keeps the rest; the plan is that of `close_accepted` on the
  slice (owner's claim plus fee claim = gross claim; backing, claims payable and free atoms gain
  exactly the slice's share).
- `decrease_invalid_argument`: once the position's shape passes, a reduction of 0 or of at least
  the whole size is refused with `InvalidArgument` (2^32).
- `decrease_encoder_refused`: a refusal of the encoder is the decrease's refusal, with its code.

Terminal collect at f1d121a7 (`Headline/TerminalCollect.lean`, `accounting::terminal`):
- `collect_returns`: `plan_terminal_collect_vnext` returns on every input.
- `collect_accepted`: an accepted collect pays nothing (claims payable unchanged, no reward); the
  gross credit is added to the terminal positive total; the backing gains the debited atoms and
  the bad debt the uncovered loss; the backing and the bucket's free atoms gain exactly the
  position's allocation; the allocated total drops by it; the debit is at most the bucket's free
  atoms plus the allocation; the position moves to its next terminal nonce.
- `collect_profile`: refused with `CollateralProfileMismatch` (73) on a binding that differs.
- `collect_sequence`: with the bindings in order, refused with `OperationSequenceMismatch` (75)
  on a market not `Settled`, a solvency account not `Terminal` and `Collecting` or with a terminal
  value already recorded, or a bucket without exactly one open unsettled position.

Terminal finalize at f1d121a7 (`Headline/TerminalFinalizePlan.lean`, `accounting::terminal`):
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
- `finalize_sequence`: with the binding in order, each of the 24 sequence conditions above refuses
  with `OperationSequenceMismatch` (75).

Live book test at 5b65de6c (`Headline/EmptyLiveBook.lean`, `accounting::solvency`,
`empty_live_book`):
- `returns`: `empty_live_book` answers on every account.
- `true_iff`: it answers `true` exactly when the account has no funded loss allowance, no position
  obligation and the
  status Live.

Comparison in limbs at 5b65de6c (`Headline/PointValueCmp.lean`, `accounting::solvency`,
`point_value_cmp`):
- `exact`: `point_value_cmp` answers (no panic, no failed check), on every 128-bit base and 64-bit
  point, quote and bps, the comparison of `base · point · 10000` with `quote · bps · 2^64`, the two
  products taken as integers. The theorem states the returned value; it states nothing about the
  intermediate limbs or carries.
- `gt_iff`, `lt_iff`: it answers `Greater` exactly when `quote · bps · 2^64 < base · point · 10000`,
  `Less` exactly
  when `base · point · 10000 < quote · bps · 2^64`.

The headline entries "The product in two limbs" (`Headline/NetWide.lean`, `wide`) and "Net exposure
above the floor
at d8a4d29f" (`Headline/NetFloor.lean`, `net_exposure_above_floor_allowed`) are about functions that
are test code
or gone at 5b65de6c: they hold for edba36ea's engine (d8a4d29f), not for the program at 5b65de6c.

### The crowd premium (`accounting::solvency`, release commit 5b65de6c)

With `A` a lead (the own side's base less what the other side counts), `value(A) = floor(A × point /
2^64)`, `H` the free lead, `z = max(0, value(A) − H)`, `F = floor(B × field / 10,000)` and `D =
divisor × max(F, 1)`. Every theorem on `AtIn`, `after` and `premiumAt`, and every `extracted_at_*`
theorem, holds for every shift below 128 and every nonzero divisor; the entry point's use the
shipped shift 0 (the other side counts in full: `credit_shift_zero`) and divisor 2 (`D = 2 × max(F,
1)`: `width_divisor_two`, `topAt_shipped`). Each property is stated on the specification and carried
to the extraction (`extracted_*` on any model that refines the specification, and an overlay
theorem on the extraction).

- **No premium.** On the exempt paths (`premium_exempt`; `extracted_exempt`, whatever the
  closure); on an early return, without calling the closure (`premiumAt_early`, `early_zero`;
  `extracted_at_early`); when the lead does not grow (`after_no_growth`;
  `extracted_at_no_growth`); when the lead after is worth at most `H` (`after_within_free`;
  `extracted_at_within_free`); on a plateau of `floor(z² / D)` (`after_plateau`).
- **The formula.** Every premium charged is `floor(z1² / D) − floor(z0² / D)` and the base returned
  is the closure's (`after_ok`, `cost_eq`, `premiumAt_ok`; `extracted_at_formula`); the extraction's
  answer reads as `after` of the closure's answer.
- **The closure, with no hypothesis.** A closure call that fails makes the premium fail with the
  same error; one that does not return makes it not return (`extracted_at_closure_fails`,
  `extracted_closure_fails`).
- **The early returns are sound.** When the trade adds at most `notional` of value to its side
  (`value(own after − own) ≤ notional`, the certificate `certified` stands for), each early return
  (the zero certificate and the second certificate) answers what the full computation would:
  premium 0 (`early_sound`, from `early_bound`: `V0 + notional < H`, one atom of rounding
  included).
- **Monotone.** The premium grows with the base after on the leading side (`cost_mono`,
  `after_mono`, `premiumAt_mono`); a larger base after is refused whenever a smaller one is
  (`after_error_mono`); on the extraction, both (`extracted_at_mono`).
- **Refusal, exactly.** `after` refuses with 36 (`ExecutionBoundsExceeded`) exactly when the lead
  and its excess grow and `z1 ≥ 2^55` or the premium is `2^64` or more, and never otherwise
  (`after_error`; `extracted_at_refused`); `premiumAt` refuses exactly with the closure's error or
  a refusal of `after` (`premiumAt_error`).
- **Telescoping.** A chained sequence of fills at a fixed `D` (each starts at the excess the
  previous one ended at) pays the sum of `floor(z_k² / D) − floor(z_(k−1)² / D)` (`payAll_chain`);
  when the excess only grows it is `floor(z_end² / D) − floor(z_start² / D)`, the premium of one
  fill from `z_start` to `z_end`, and in any order it is at least that (`chainCost_rising`,
  `chainCost_ge`, `fills_telescope`); one fill's premium differs from the exact area `(z_end² −
  z_start²) / D` by less than one atom, in either direction: `D × C < z_end² − z_start² + D` and
  `z_end² − z_start² < D × (C + 1)` (`stepCost_area`). So a split never pays less than the single
  fill, and pays exactly the same when the lead only grows. On the extraction: landed calls of
  `crowd_premium_quote_e6_at` (`Landed`: arguments, closure, its answer, the function's `Ok (p, b)`)
  chained at `D`; a landed call of the entry point is one at 0 and 2.

Mimir price normalisation (`Headline/RouteMimir.lean`, `oracle::route`). With
`num = price · 10^|e|` and `den = 2^64` for a negative exponent `e`, `num = price` and
`den = 2^64 · 10^e` otherwise:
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

**The helpers of `state/` at 5b65de6c** (`Headline/SolvencyHelpers.lean`,
`Headline/SolvencyDecoders.lean`, `Headline/PositionHelpers.lean`, `Headline/CrossHelpers.lean`,
`Headline/MatcherHelpers.lean`, `Headline/OrderHelpers.lean`): every helper returns on every input
(`helpers_return`, `decoders_return`); the seven solvency checks all answer `true` exactly when the
account passes `SolvencyOk` (`helpers_true_iff_solvencyOk`), the four position checks exactly when
it passes `PositionOk` (`helpers_true_iff_positionOk`), the five cross checks all answer `false`
exactly when the status check passes (`helpers_false_iff_not_statusRefused`); the decoders refuse a
short input (`secure_short`, `capacity_short`, `loss_or_side_short`) and an unmarked
`long_entry_max` (`loss_or_side_unmarked_max`); `pending_invalid` in its four cases
(`pending_invalid_no_pending`, `pending_invalid_other_status`, `pending_invalid_short`,
`pending_invalid_long`); the order checks at the kind test are `encode`'s three checks
(`helpers_at_kind`). Each hypothesis on an input has a witness theorem (`*_witness`), and each
specification a concrete input it refuses.

### The crowd premium with the program's closure (release commit 5b65de6c)

With the notation of the crowd premium's group above. Theorems on the specifications unless
named in the overlay.

- **The booked base.** An Open books `own + floor(notional × 2^64 / point)`, an Increase `own −
  floor(|sz| × 2^64 / entry) + floor((|sz| + notional) × 2^64 / merged)` (`ownAfter_open_ok`,
  `ownAfter_increase_ok`); the premium is the specification's at that base (on a hand-written model
  of the closure).
- **Any closure.** The premium is the bind over the closure's call (`premium_bind`,
  `premium_at_bind`).
- **Early returns.** Sound with the flag the wrapper passes (`early_sound_certified`).
- **The live liability.** The own side's base of the candidate after the trade is the premium's
  base (`premium_open_chain`, `premium_increase_chain`; on any model of the live liability
  `premium_open_chain_answer`, `premium_increase_chain_answer`; hypothesis: long floor base at most
  the gross floor base).
- **One debit, conservation.** `Moves` between the fee calls with `S + C` and with `S`
  (`poolFee_premium`, `openWithFee_premium`, `increaseWithFee_premium`, and their overlay
  counterparts on the extraction); conservation of free atoms, backing and claims.
- **The position.** The Increase candidate at the merged entry price is the candidate at 0
  (`increase_at_merged_answer` on any model).
- **Rounding.** Less than one atom from the exact area (`cost_area`); free while `z1² < D`
  (`first_atoms_free`); an Open within the previous rule's free part pays 0.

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

## What is not covered

- The wrapper and matcher programs, account decoding by the programs, signer checks and CPI.
- The SBF compilation (rustc, LLVM) and the Solana runtime.
- The 60 functions of the census not proven at 5b65de6c, by Rust module (‡: proven inside the proof
  of its caller, not stated alone):
  `accounting::close`: `owner_delta_loss_and_gross_credit`, `live_close_liability`,
  `remaining_positive_upper`, `live_positive_atoms_required`, `live_close_fee_quote_e6`;
  `accounting::terminal`: `terminal_fee_quote_e6`‡, `terminal_claim_exceeds`‡,
  `terminal_next_bad_debt`‡;
  `oracle::admission`: `feed_depth_rows`, `feed_depth_row`;
  `oracle::caps`: `div_limbs`‡;
  `oracle::evidence`: `dual_shape`‡, `ev_native_quiet_bad`‡, `ev_point_bad`‡, `ev_sampled_bad`‡,
  `ev_quiet_bad`‡, `ev_floor_missing`‡, `ev_floor_unbacked`‡, `ev_band_unsupported`‡,
  `ev_support_bad`‡, `ev_span_unsupported`‡, `ev_band_above`‡, `sm_converter_point`‡,
  `sm_floor_differs`‡, `sm_sampled_differs`‡, `layout_row`‡, `flag_above_one`‡, `layout_module`‡,
  `contributor_ring_slot_row`‡, `classic_live_depth_row`‡;
  `state::accounts`: `decode_secure_reference`‡, `decode_closeout_capacity`‡,
  `decode_loss_or_side`‡, `solvency_scalars_ok`‡, `solvency_uninitialized_ok`‡,
  `solvency_funded_ok`‡, `solvency_side_ok`‡, `solvency_secure_ok`‡, `solvency_capacity_ok`‡,
  `solvency_phase_ok`‡, `position_episode_flag_ok`‡, `position_episode_ok`‡, `position_forced_ok`‡,
  `position_open_ok`‡;
  `state::cross`: `CrossAllocationVNext::ready_invalid`‡, `CrossAllocationVNext::active_invalid`‡,
  `CrossAllocationVNext::reserved_invalid`‡, `CrossAllocationVNext::pending_return_invalid`‡,
  `CrossAllocationVNext::swept_invalid`‡;
  `state::matcher`: `closed_without_pending`‡, `pending_invalid`‡, `status2_invalid`‡,
  `status3_invalid`‡, `status45_invalid`‡, `open_closed_invalid`‡, `ts_without_slot`‡,
  `slot_without_terminal`‡;
  `state::orders`: `OrderIntentVNext::nonce_domain_invalid`‡,
  `OrderIntentVNext::limit_reservation_invalid`‡, `OrderIntentVNext::close_trigger_invalid`‡.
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

## How to check

You need elan (it installs the Lean v4.36.0 of `lean-toolchain`) and the Lean backend of the Aeneas
release `nightly-2026.11.25-fb44cb4` (directory `backends/lean` of the release).

```
scripts/link-aeneas.sh <aeneas release>/backends/lean
lake exe cache get
scripts/check.sh
```

The check needs these pinned public dependencies (the Lean toolchain, Mathlib at the revision of
`lake-manifest.json`, the Aeneas Lean library). It checks the hand-written Lean of this repository
(the specifications, their properties, the `Interface/` statements and the headline theorems, which
take the `Refines` statements as hypotheses) and the axioms of its theorems. That the Lean extracted
from the Rust satisfies the `Refines` statements, and the census of the functions proven at the
release commit, are checked on the private overlay (the extracted code and the proofs of the
`Refines` statements), which this repository does not contain: TRUST.md, section 1.

`scripts/check.sh` builds the 400 modules of `modules.txt`, then the 11 of `modules/shared.txt`, one
at a time (411 in all). `scripts/scan.py` then reads every Lean file of the module lists with
comments and strings left out, and refuses `sorry`, `admit`, an `axiom` declaration,
`native_decide`, `unsafe`, `implemented_by`, `extern` and an option that skips the kernel; an import
from outside the roots of this repository, Aeneas, Mathlib and Lean's own libraries; a theorem the
axiom listing does not reach; a Lean file missing from the module lists; and module lists that
differ from `scripts/expected/modules.txt`. Then `scripts/axioms.sh` prints the axioms of every
theorem (2486), splits each list into names, refuses any axiom other than `propext`,
`Classical.choice` and `Quot.sound`, and compares the names it reports with
`scripts/expected/theorems.txt`: a theorem removed or renamed is refused. Measured on a fresh clone
of commit 75b2646, with Mathlib and the Aeneas library already built: 2831 seconds in all (2813 for
the build and the scan, 17 for the axioms), peak resident memory 2005 MB, one Lean process at a
time. The last lines read `build exit=0 ... inventory=0` and `lean exit=0 ... missing=0 unexpected=0
unreported=0`.

When the lists hold `Shared.RustCore.Num` (`modules/shared.txt` does), `scripts/check.sh` runs,
after the builds, the comparisons of `tests/rustcore` (the third when the lists hold
`Shared.RustCore.IterMut`, on the 4,394 calls of `tests/rustcore/vectors_itermut.tsv`):

```
lake env lean --run tests/rustcore/Compare.lean tests/rustcore/vectors.tsv
lake env lean --run tests/rustcore/CompareAdt.lean tests/rustcore/vectors_adt.tsv
lake env lean --run tests/rustcore/CompareIterMut.lean tests/rustcore/vectors_itermut.tsv
```

The first evaluates the 33 integer models on 16,485 calls, the second the 42 models that take
closures or instances on 12,351 calls; each prints the lines where a model's result differs from the
Rust result, and the check fails when there is one. Measured on 2026-12-01, one run at a time with
the modules already built: 3 to 7 seconds each, peak resident memory 2,286 MB for the first and
2,293 MB for the second. The vector files are committed; regenerating them is optional and, with
`rustc` 1.98.0, reproduces them byte for byte:

```
rustc -O -C overflow-checks=on tests/rustcore/gen.rs -o .lake/rustcore-gen
.lake/rustcore-gen > tests/rustcore/vectors.tsv
rustc --edition 2021 -O -C overflow-checks=on tests/rustcore/gen_adt.rs -o .lake/rustcore-gen-adt
.lake/rustcore-gen-adt > tests/rustcore/vectors_adt.tsv
```

`scripts/check.sh shared` builds and checks the 11 modules of `modules/shared.txt` (`Shared/`) alone
(15 theorems).

## Trust

1. Every theorem about the Rust is proven on a model extracted automatically from the Rust by an
   unverified translator (Charon and Aeneas, nightly builds).
2. The extracted model and the proofs of the `Refines` statements are kept outside this repository;
   here, Lean checks the statements, the specifications and the theorems derived from them.
3. Library functions without an Aeneas model, and five pieces of Rust that Aeneas does not
   translate faithfully, are modelled by hand from the Rust documentation or from the Rust body.
   Some engine functions are kept opaque, without a model (the account encoders, the ring applier
   and the claim total, and in some extractions a wide conversion or three `U256` operations;
   `TRUST.md`, sections 4 to 6): a theorem that uses one takes its answer as a hypothesis, or holds
   whatever it returns. The wrapper's net test is a hand specification of code that is not
   extracted. Each Rust `core` function without an Aeneas model has one shared model in
   `Shared/RustCore`, characterised for every input and compared with the Rust standard library;
   outside this repository, each extraction's own copy of the function is proven equal to it
   (`TRUST.md`, section 3). Two `core` functions have no model and stay opaque wherever they occur.
4. The theorems use the axioms `propext`, `Classical.choice` and `Quot.sound`, as
`scripts/axioms.sh`
   checks.
5. `TRUST.md` lists each of these points and the choices made in the `Interface/` statements.

## History

The earlier content of this repository (hand models of the public `colada-engine` extract and of
Percolator, with their proofs and test harnesses) remains in the history at commit a816211, the
parent of commit 68ead99, which removed it.

## License

Apache License 2.0: see `LICENSE` and `NOTICE`.
