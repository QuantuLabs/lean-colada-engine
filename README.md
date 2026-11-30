# Lean Colada Engine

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
| `Shared/Spec/`, `Shared/Props/`, `Shared/Interface/`, `Shared/Headline/` | The same layers for `colada-shared` at edba36ea. |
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

(a) 9 of the 18 hold whatever the two opaque functions `caps::overlap` and `caps::sampled_floor_usdc`
return. (b) 16, plus `free_user_atoms_total`, proven with `accounting::pool`.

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
  `degraded_close_price`. The secure fill `secure::checked_secure_fill`, which `degraded_close_price`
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
  `NET_CAP_BPS` of the backing after the trade (the test of `net_exposure_within_limit` at 3,000 bps)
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
  headline theorems (`Headline/SettlerExpiry.lean`): a successful reclassification hands the
  creator exactly the pending settler reward atoms, never more, leaves none pending, moves the
  epoch and the revision by one, and writes no other field of the margin.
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
  to the record updates their Rust writes, and the terminal entry against `Spec/BucketApply.lean`
  on every input on which the margin encoder returns; all four are stated here
  (`Interface/BucketApply.lean`), with headline theorems (`Headline/BucketApply.lean`): when the
  ring applier returns on both rings, a full close leaves the trader bucket no allocated atom and
  no open unsettled position; a decrease leaves it at most the position's allocated atoms (the
  amount `decrease_remaining_allocated_atoms` keeps) and is refused with `InvalidArgument` for a
  reduction of zero or of at least the position's size; a terminal finalize changes neither its
  free nor its allocated atoms; none of the three writes a field of the bucket other than the
  ones it is stated to write. A market enters its terminal state only from `Active`, `CloseOnly`
  or `SafetyOnly`, and is then `Settled` with its revision plus one.
- `candidate_enter_non_oracle_incident_vnext` (liquidation.rs:160) of `accounting::liquidation`,
  from the extraction of `candidate_reclassify_frozen_settler_rewards` above. It is proven against
  `Spec/Incident.lean` on every input on which the margin encoder returns, and stated here
  (`Interface/Incident.lean`), with headline theorems (`Headline/Incident.lean`): after a
  successful call the market is `CloseOnly` or `SafetyOnly` with its incident active, and no field
  of the margin but its lifecycle, incident flag, incident stamps and revision changes; a new
  incident is entered only on an `Active` market with no incident entered before, at the expected
  revision, and with the solvency account's closeout capacity certificate that makes it eligible;
  a call at another revision is refused with `StateVersionMismatch` (35).
- `observation_is_identity_shape` (solvency.rs:4), `validate_live_liability_candidate` (:41),
  `u192_lt` (:343), `validate_aggregate_shape` (:388), `validate_close_full_solvency_plan_at`
  (:221) and the two checks of a full close, `validate_live_close_full_solvency_plan` (:192) and
  `validate_degraded_close_full_solvency_plan` (:202), of `accounting::solvency`, from an extraction taken with `--start-from` on the two checks of a full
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
  position encoder `PositionVNext::encode` it calls first is a Lean `opaque` constant). It is
  proven against `Spec/TerminalFinalize.lean` on every position whose encoding returns, and
  stated here (`Interface/TerminalFinalize.lean`), with headline theorems
  (`Headline/TerminalFinalize.lean`): a position that comes out of a terminal finalize has an
  entry notional of 0 and is otherwise the position that went in; in a pending episode, a
  position that is neither collected nor finalized, or a finalized position that still carries a
  size, a price, a notional, a remainder, a funding checkpoint, atoms, a gross credit or a
  transition nonce, is refused with `OperationSequenceMismatch`; outside a pending episode, a
  position with an entry notional is refused with `InvalidAccountData`; an error of the encoder
  is returned as it is.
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
  conversions, the `U256` operations and the `q64` products kept opaque (`Real/GENERATE.md` in
  the overlay), the 12 functions of the five modules for which Aeneas passed the 2.5 GB cap in
  the census translate, with no refused body (Aeneas at most 696 MB, for
  `candidate_accept_joint_observation_secure_vnext`). All 12 are proven:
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
  expiry never pays the market creator more than the pending settler rewards; the rest of them
  moves from the payable claim atoms to the backing atoms, no settler reward atoms stay pending,
  the market's free atoms do not change, and every other field of the margin is kept.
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
  slots from the last accrual slot to the target, and the remainder stays within ±8999; the
  funding has the sign of the premium, is 0 inside the 0.05 % deadband and is at most the rate
  cap times the elapsed slots; the revision grows by 1 exactly when the state changes.
- `candidate_accept_joint_observation_secure_vnext` (solvency.rs:130, `Accept`): an answer that
  is not a refusal requires secure references both set or both unset, a live and inactive
  account, not frozen, with its four keys set, a live liability candidate of its shape, two
  observations of the identity shape and a funding candidate that passes its tests; the function
  writes nothing exactly for an `Observe` whose candidate encodes to the account's bytes, and
  otherwise commits the candidate with the solvency revision plus one, below `2^64`.
- `candidate_enter_terminal_observation_only_vnext` (terminal.rs:4, `TerminalEntry`): the entry
  checks a live account with its four terminal fields 0 and an observation of its funding
  revision; the candidate is not live, holds the terminal observation, has its nonce and its
  revision plus 1, and is not entered again.
- `candidate_refresh_closeout_capacity_vnext` (liquidation.rs:220, `CloseoutRefresh`): the
  certificate a refresh writes is ready exactly when the margin has no bad debt, and absorbs the
  converted backing, capped at `u64::MAX`, less the bad debt and floored at 0; a second refresh at
  the same revisions returns its candidate unchanged. `quote_e6_floor_wide` is opaque in its
  extraction: the statements hold for each answer of the conversion.
- `candidate_freeze_terminal_coverage_core_vnext` (terminal.rs:332, `FreezeCore`) and
  `candidate_freeze_terminal_coverage_vnext` (terminal.rs:285, `Freeze`): what the terminal
  freeze covers. The terminal asset is the backing's quote value at the lower price, narrowed to 64
  bits and capped at the terminal positive quote total; the coverage is at most `2^64`, `2^64` for
  a total of 0, otherwise the asset over the total in Q64 rounded down, and `2^64` for a nonzero
  total exactly when the asset is the whole total; the phase becomes `ClaimsReady` and no other
  field changes. The wrapper refuses with `OperationSequenceMismatch` a bucket with allocated
  atoms or an open unsettled position, and a position with a size, an entry price or notional, a
  funding checkpoint or remainder or allocated atoms, or that is neither initialized with nothing
  written nor collected or finalized. `quote_e6_floor_wide` is opaque in their extraction: the
  statements hold for each answer of the conversion.

In all, 305 functions are proven at d8a4d29f: the 237 of 65ad1449, the two new functions of
`accounting::solvency`, the three close rewards of `accounting::liquidation`, `spend_funded_loss`,
`apply_live_close_full_solvency_plan`, the seven functions of `Spec/SolvencyCheck.lean`,
`validate_position_shape`, `u192_mul_u64_u128`, `u192_checked_add`, `u192_checked_sub` and
`position_contribution` of `accounting::solvency`, `candidate_reclassify_frozen_settler_rewards`, `liquidation_reward_cap_atoms`,
`closeout_capacity_sufficient_vnext` and `candidate_enter_non_oracle_incident_vnext` of
`accounting::liquidation`, and the three bucket appliers and
`candidate_enter_terminal_margin_vnext` of `accounting::{close, terminal}`, and
`terminal_finalize_economic_position` of `accounting::terminal`, the eight `num::u256` and
`num::q64` functions above, the eight functions of the live liability of
`accounting::solvency`, `candidate_open_allocation` of `accounting::position`,
`candidate_expire_settler_rewards` of `accounting::liquidation`, `solvency_encodes_to` and
`validate_live_inactive_unlatched_solvency` of `accounting::solvency`, the nine `convert`
functions that go through `U256` and the two secure fills, and the nine accounting functions
above, each on an extraction whose code is that of d8a4d29f (for the sixteen functions of `num`
and of the live liability and the eleven conversions and fills, apart from the limb loops of the
hand model). All 305 are stated here, in `Interface/`.

Of the 11 proven functions whose source at the candidate c28dc4d3 differs from 8f7606dd (all in
`quote`), 8 have at d8a4d29f the source of c28dc4d3 and are proven at 006d4f53 on an extraction that
is the same at d8a4d29f: `quote_execution_parent_v1`, `inventory_transition_parent_v1`,
`max_abs_execution_closeout_price_parent_v1`, `degraded_quote` (whose own source is unchanged, but
which calls the others), `execution_guard_for_status_and_oracle`, `derive_inventory_premium_q32`,
`apply_signed_q32_premium` and `apply_spread`. The other 3, `effective_total_spread_bps`,
`inventory_widening_bps` and `concentration_caps_admissible`, no longer exist at c28dc4d3 and after:
their specifications in `Spec/Quote.lean` and `Spec/Policy.lean` describe 8f7606dd only.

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

Terminal entry at d8a4d29f (`Headline/TerminalEntry.lean`, `accounting::terminal`):
- `entry_checked`: the account was live, inactive, not frozen, with its four keys set, both
  observations have the identity shape, its four terminal fields were 0, and the observation
  represents its funding revision.
- `candidate_terminal`: the candidate is not live, holds the terminal observation, and has its
  nonce and its revision plus 1.
- `no_second_entry`, `no_entry_on_state`: an entered account is not entered again; nor is an
  account with a terminal field not 0 or an observation of another funding revision.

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
| `hashes::feed_policy_hash` (hashes.rs:4) | on every input, the result is `to_bytes` of `hashv` on six parts: the 27 bytes `COLADA_MIMIR_V1_FEED_POLICY`, the Mimir program, the registry, the feed, the generation and the configuration, in this order (`Hashes.Refines`) | `binds`: if two digests with the same bytes come from parts with the same concatenated bytes, two equal results computed with generations of the same length come from the same five inputs |
| `terminal_proof::validate_lifecycle` (terminal_proof.rs:130) | with at least 10 market bytes, 364 runtime bytes and 227 view bytes, the function returns its specification `validateLifecycle`; on any data, an `Ok` means the test passed (`TerminalProof.Refines`) | `ok_bytes` (any data: the market's byte 9 is 4; the runtime's bytes 9, 360, 361, 362 and 363 are 2, 6, 3, 0 or 2, and 3; the view's bytes 9 and 226 are 4 and 3; the obligations are zero), `ok_iff`, `err_code` (75 for the wrapper, 60 for the matcher) |
| `retirement_proof::flat` (retirement_proof.rs:10), with its helper `zero` (retirement_proof.rs:4) | on any data, `flat` returns its specification `flat` and `zero` returns `zeroRange` (`RetirementProof.Refines`); `flat_true_iff` (`Shared/Props/`) lists the 30 tests of `flat` in the order of the Rust: the seven account sizes, the bytes at index 9 and the solvency byte 228, 14 zero ranges, the `u16` at margin bytes 241 and 242 at most 2500, the `D2Q6S001` marker and the eight pool ranges of `(392..584).step_by(24)` | `flat_total` (on any data, a value: no panic), `flat_iff`, `flat_lengths`, `flat_pool_slots` (the pool bytes 392 + 24 k to 399 + 24 k, k < 8, are zero), `flat_marker` (with the marker at solvency bytes 600 to 607, the solvency bytes 608 to 631 are zero), `zero_iff` |

`hashv` is opaque: no theorem assumes that two different inputs give different digests unless its
statement says so.

## What is not covered

- The wrapper and matcher programs, account decoding by the programs, signer checks and CPI.
- The SBF compilation (rustc, LLVM) and the Solana runtime.
- The functions of the "Not yet proven" column, in particular, at d8a4d29f, the 5 functions of
  `accounting::{close, terminal}` that Aeneas refuses (`plan_live_close_full`, `plan_live_close`,
  `plan_live_decrease`, `plan_terminal_collect_vnext`, `plan_terminal_finalize_vnext`), and the
  oracle evidence, composite, stored and frontier paths.
- The statements of `Interface/CloseExit.lean`, `Interface/CloseoutCap.lean` and
  `Interface/PoolFee.lean` as written there still take the answers of the fill and of the
  conversions as hypotheses; `Interface/ConvertCallers.lean` restates them without.
- The answer of the solvency encoder `MarketSolvencyVNext::encode`, kept opaque in the
  extractions of `candidate_funding_accrual_vnext`,
  `candidate_enter_terminal_observation_only_vnext`,
  `candidate_refresh_closeout_capacity_vnext`, the two freezes and
  `candidate_accept_joint_observation_secure_vnext`: the statements of the accrual and of the
  entry assume that it returns on the account, those of the acceptance that it returns on the
  account and on the candidate, and those of the refresh and the freezes hold whatever it returns.
- The answer of `quote_e6_floor_wide` in the extractions of the closeout refresh and the two
  freezes, where it is opaque: their statements hold for each answer, and are not composed with
  `Interface/ConvertWide.lean`.
- The three `U256` operations in the extraction of `candidate_increase_position`, where they are
  opaque: its statements assume `U256Exact`, the answers that `Interface/U256Ops.lean` proves on
  the hand model of the limb loops.
- The answer of the margin encoder `MarketMarginVNext::encode`, kept opaque in the extractions of
  `candidate_reclassify_frozen_settler_rewards`, `candidate_enter_non_oracle_incident_vnext` and
  `candidate_enter_terminal_margin_vnext`: their
  statements assume that the encoder returns on every margin, and read its answer (encoded, or
  refused with an error).
- The answer of the position encoder `PositionVNext::encode`, kept opaque in the extractions of
  `terminal_finalize_economic_position`, `candidate_decrease_position`,
  `apply_live_decrease_position_plan` and `candidate_increase_position`: their statements read the
  encoder's answer (accepted, or refused with an error that the function returns) and say nothing
  of which positions it refuses.
- The answer of the ring applier `accounting::ring::apply_trader_ring_plan`, kept opaque in the
  extraction of the three bucket appliers: their statements take its answers on the owner ring
  and on the fee ring as hypotheses, and say nothing of the two rings it writes.
- The four `num::u256` limb loops over `iter_mut().enumerate()` as the program writes them (in
  `checked_add`, `checked_sub`, `checked_mul_u64` and the division): the Lean that Aeneas generates
  for them does not typecheck against the Aeneas library of the same release, and the statements
  of `Interface/U256Ops.lean`, `Interface/LiveLiability.lean`, `Interface/ConvertWide.lean` and
  `Interface/ConvertCallers.lean` are proven on the same loops written over `0..4` (`TRUST.md`,
  section 4, item 6).
- Whether a specification is the right rule. The specifications were written from the Rust and its
  documentation comments; a specification that copies a mistake of the code is still proven equal
  to it.
- The answers of `caps::overlap` and `caps::sampled_floor_usdc`, kept opaque in the extraction of
  `oracle::route` (route.rs:94-332): the statements of `sampled_floor_usdc`, `sampled_shared_cap`,
  `clamp_sampled_via`, `finish_route_collateral` and `finish_sampled_collateral`
  (`Interface/RouteRest.lean`) take their answers as hypotheses and hold whatever they return.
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
- `checked_bucket_claim_total` and `apply_trader_ring_plan`, kept opaque in the extraction of
  `accounting::ring` taken whole at 65ad1449, which no theorem uses yet.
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

`scripts/check.sh shared` builds the 11 modules of `modules/shared.txt` (`Shared/`) alone, scans
them and prints their axioms: measured on 2026-11-30, 45 seconds, peak 1,838 MB, 15 theorems with
the three standard axioms. With no argument the script builds `modules.txt`, then
`modules/shared.txt`.

`scripts/check.sh` is the check. It builds the 238 modules of `modules.txt`, then the 11 of
`modules/shared.txt`, one at a time (249 in all). It refuses `sorry`, an `axiom` declaration,
`native_decide`, an import of the extracted code and a Lean file missing from the module lists. Then
it runs `scripts/axioms.sh`, which prints the axioms of every theorem (1,077) and refuses any axiom
other than `propext`, `Classical.choice` and `Quot.sound`. Measured on 2026-11-30 on a fresh clone
of commit 74690c3, with Mathlib and the Aeneas library already built: 1,187 seconds in all (1,172
for the build, 13 for the axioms), peak resident memory 1.9 GB (1,900 MB, one Lean process
at a time). The last lines read `build exit=0 forbidden=0 private_imports=0 ... missing=0` and
`lean exit=0 ... nonstandard=0 errors=0`.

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
   extracted.
4. The theorems use the axioms `propext`, `Classical.choice` and `Quot.sound`, as `scripts/axioms.sh`
   checks.
5. `TRUST.md` lists each of these points and the choices made in the `Interface/` statements.

## History

The earlier content of this repository (hand models of the public `colada-engine` extract and of
Percolator, with their proofs and test harnesses) remains in the history at commit a816211, the
parent of commit 68ead99, which removed it.

## License

Apache License 2.0: see `LICENSE` and `NOTICE`.
