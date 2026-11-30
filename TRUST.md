# Trust statement

Every theorem about the Rust is proven on a model extracted automatically from the Rust by an
unverified translator (Charon and Aeneas, nightly 2026-11-25). No theorem here is about the deployed
program as a whole. A theorem holds for the Rust crate `colada-engine` at the program candidate
d8a4d29f, as far as every point below is faithful.
Section 5, item 18, says how each extraction was taken again at 65ad1449, and items 25 to 29 how
at d8a4d29f. Section 7 says the same for the Rust crate `colada-shared` at the program candidate
edba36ea.

## 1. Two layers

- **This repository**: the specifications (`Spec/`, `ColadaEngine/Spec/`), their properties
  (`Props/`, `ColadaEngine/Proofs/`), the statements about the extracted functions (`Interface/`)
  and the headline theorems derived from them (`Headline/`). Lean checks all of it here, with
  `scripts/check.sh`.
- **The overlay**, kept outside this repository next to the Rust source: the Lean code Aeneas
  generates from the Rust, the hand models of section 3 and 4, the proofs that each extracted
  function equals its specification, and one `Instances/<Island>.lean` per island of `Interface/`.
  Each Instance sets the fields of `Model` to the extracted functions and proves `Refines` for them;
  it also restates some headline theorems directly on the extracted functions. The overlay's gate
  builds every module one at a time and refuses `sorry`, an `axiom` declaration and `native_decide`
  in every file it uses, the generated files and the hand models included. Last run on 2026-11-30:
  315 modules, 373 files, exit 0. The 1,802 theorems of the 117 `module` equality proof files and
  the 235 theorems of the 60 Instances use the three standard axioms (see section 2).

A reader of this repository alone checks that the headline theorems follow from the `Refines`
statements and that the properties hold for the specifications. That the Rust satisfies the
`Refines` statements is checked in the overlay.

## 2. Tools

- **Lean** v4.36.0 (`lean-toolchain`), **Mathlib** at the revision of `lake-manifest.json`, and the
  **Aeneas Lean library** of the release `nightly-2026.11.25-fb44cb4`. The axioms used are `propext`,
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

## 3. Hand models of library functions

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

That is 198 models. The same Rust function appears in several extractions; its model is then the
same, word for word, except for the two `i64::try_from` models of the session conversions
(section 5, item 10). The extractions taken again at 65ad1449 and at d8a4d29f (section 5, items
18 and 25) keep their models.

## 4. Hand models of Rust code that Aeneas did not translate faithfully

1. The promoted constant `-18..=18` of `normalize_mimir_price_x64` (`oracle/route.rs:39`). Aeneas
   stops on `wrap.-` on `i32` and leaves a `sorry`; the post-processing replaces it with a call to
   a hand model of the range.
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
   `Interface/ConvertCallers.lean` are proven on this hand model of the loops.

No theorem unfolds the models 2 to 5. The theorems that use these functions hold whatever the
functions return. The proofs of item 6 unfold its loops.

Eleven functions of the engine are Lean `opaque` constants, with no body and no model, in two
extractions at 65ad1449 and six at d8a4d29f:

- `secure::checked_secure_fill` (`secure.rs:98`), in the exit extraction `Exit1`: its body calls
  the `U256` division (section 6). `degraded_close_price` calls it, and the statements of
  `degraded_close_price` (`Interface/CloseExit.lean`) take its answer as a hypothesis: each one
  says what `degraded_close_price` returns when the fill returns a given value, or a given error.
- `accounting::ring::checked_bucket_claim_total` (`ring.rs:4`), in `Ring65b`, the extraction of
  `accounting::ring` taken whole: Aeneas does not translate it (the signature of
  `Chain::try_fold`), and it stays as the program writes it. A theorem that uses it takes as a
  hypothesis its specification, from the Rust body: it returns `Ok` of the owner and fee mature
  amounts plus the 50 cells of each of the two rings when that sum is at most `2^64 − 1`, and
  `Overflow` (12) when it is above.
- `accounting::ring::apply_trader_ring_plan` (`ring.rs:179`), in `Ring65b`: the Lean that Aeneas
  generates for its `iter_mut().enumerate()` loop does not typecheck against the Aeneas library.
  `Headline/Ring.lean` (`balance`) states the write of a plan as this function makes it, by hand.

- `CrossBucketVNext::encode` and `CrossAllocationVNext::encode` (`state/cross.rs:69`, `:129`), in the
  extraction of `cross` at d8a4d29f (section 5, item 26): with their bodies, Aeneas on the moves
  passes the 2.5 GB memory cap. Each move ends by calling one or both encoders on the accounts it
  returns; the statements of `Interface/Cross.lean` describe a move that succeeds and hold whatever
  the encoders return.
- `MarketMarginVNext::encode` (`state/accounts.rs:328`), and the `U256` conversions
  `convert::quote_e6_floor_wide`, `atoms_debit_ceil_wide` and `atoms_payout_floor_wide`
  (`convert.rs:106`, `:142`, `:151`), in the extraction `Exit3` of five `accounting::liquidation`
  functions at d8a4d29f (section 5, item 29): the conversions call the `U256` products and
  division, and the encoder writes the 256 bytes of the account. The statements of
  `Interface/SettlerExpiry.lean` assume that the margin encoder returns on every margin (it never
  panics and terminates), and read its answer: encoded, or refused with an error, which the
  reclassification then returns. The statements of `Interface/CloseoutCap.lean` (item 30) hold on
  every input on which `atoms_payout_floor_wide` or `quote_e6_floor_wide` returns, and read its
  answer; those of `Interface/ExpireRewards.lean` (item 41) on every input on which the margin
  encoder returns and `atoms_debit_ceil_wide` returns, and read their answers.
- `accounting::ring::apply_trader_ring_plan` and `MarketMarginVNext::encode` again, in the
  extraction `Exit4` of the three bucket appliers and `candidate_enter_terminal_margin_vnext` at
  d8a4d29f (section 5, item 33). Each applier calls the ring applier on the owner ring and on the
  fee ring of the bucket; the statements of `Interface/BucketApply.lean` take its two answers as
  hypotheses and say nothing of the rings it writes. They assume that the margin encoder returns
  on every margin, as in item 29.
- `PositionVNext::encode` (`state/accounts.rs:849`), in the extraction `Exit7` of
  `terminal_finalize_economic_position` at d8a4d29f (section 5, item 36): the function encodes
  the position first and returns the encoder's error, if any. The statements of
  `Interface/TerminalFinalize.lean` hold on every position whose encoding returns: refused, the
  function returns the same error; accepted, it returns what `Spec/TerminalFinalize.lean` says.
- `MarketSolvencyVNext::encode` (`state/accounts.rs:541`), in the extraction of `solvency_encodes_to`
  at d8a4d29f (section 5, item 42), which encodes the account and compares the bytes, and in the
  extraction of `validate_live_inactive_unlatched_solvency` (item 43), which encodes the account
  first and returns the bytes. The statements of `Interface/SolvencyEncodes.lean` and
  `Interface/ValidateLive.lean` hold on every account on which the encoder returns, and read its
  answer: the bytes it writes, or its error.

No theorem uses the extraction `Ring65b` yet.

## 5. Choices in the `Interface/` statements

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
   specifications here and the Rust is made in the overlay, not in `Interface/`. At 006d4f53, the proofs of `quote` (with `policy` and `guard`) and `pnl` are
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
    census extraction of the crate at 8f7606dd (`Real/Error`), `num::bytes` on the `session`
    extraction, and the seven `num::u256` functions without an `iter_mut` limb loop (`from_u64`,
    `from_u128`, `from_limbs_le`, `compare`, `checked_shl_64`, `bit`, `try_u64`) on their own
    extraction (`Real/NumU256`). None of them needs a hand model. `Interface/Error.lean` reads a
    `MathError` as `Interface.Error.MathErr` and states the `ColadaError` code each one becomes
    (`mathCode`); `Interface/U256.lean` reads a `U256` as the value of its four limbs
    (`limbValue`, the least significant limb at index 0) and its `MathError` through the same
    `MathErr`.
12. **Program candidate 006d4f53.** `accounting::solvency::step_side` and the episode readers
    `read_u64`, `read_i64` are proven on their own extractions at 006d4f53 (`Real/SolvStep`,
    `Real/StateEpisodeC`). `Interface/SolvStep.lean` reads the three fields of `SideAggregatesVNext`
    as numbers (`Side`), states the step as `step`, with the codes 12 (`Overflow`) and 13
    (`Underflow`), and says that an error leaves the aggregates unchanged. `Headline/SolvStep.lean`
    states the bound of `long_entry_max` for a list of open longs given as an argument; it does not
    say which positions a market holds. `Interface/EpisodeRead.lean` states the readers when
    `offset + 8` is at most `usize::MAX`: above it, the extracted `offset + 8` fails, as the Rust
    addition overflows. The 4 `secure` functions are proven again on their extraction at 006d4f53
    (`Real/SecureStepC`), in a `module` file, against `Spec/SecureCandidateM.lean`: the constants,
    `StepMode`, `Reference`, `clampNat` and the breaker of `ColadaEngine/Spec/Secure.lean` word for
    word, and the step of 006d4f53 (`candidateStepAt`). `Interface/SecureStep.lean` reads a
    `SecureReferenceVNext` through its four fields and a `SecureStepMode` through the Instance's
    `mode` (the mode of the same name); it states the steps from a reference price at most
    `P_MAX_Q32` (for `secure_reference_step_at`, at a rate below `2^55`) and the breakers for a
    reference price below `2^114`.
13. **Program candidate 3131d3ec.** `plan_trader_ring` and `advance_trader_ring` are proven on
    their own extraction at 3131d3ec, from the two functions (`Real/RingH1`), with the hand model
    of `Option::ok_or_else` of section 3. `Interface/Ring.lean` reads a ring as the values of its 50
    cells (`cell`, the cell of index `i` at position `i`), a `TraderRingApplyPlanVNext` through its
    seven fields (`Plan`) and each side of an `OwnerBucketTraderVNext` through its cells, mature
    amount, cursor and maturity slot (`Side`); the Instance's readers `owner` and `fee` pick the
    fields of the side, and `isOwner` sends `Owner` to the owner side. The statements use the codes
    12 (`Overflow`), 75 (`OperationSequenceMismatch`) and `2^32 + 2` (`InvalidAccountData`). For an
    `Err` of `advance_trader_ring`, they say nothing about the returned bucket. The extraction of
    the fee side of `advance_trader_ring` repeats the loops of the owner side; the overlay proves
    the two copies equal by `rfl`. `checked_bucket_claim_total`, which Aeneas does not translate
    (the signature of `Chain::try_fold`), is called by neither function, and no statement here
    depends on it (section 4 gives the specification that a theorem using it takes as a
    hypothesis). The seven `num::u256` functions of item 11
    have at 3131d3ec an extraction identical to `Real/NumU256`, one source line comment aside.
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
    extractions at 8f7606dd (`Real/Funding`, `Real/Margin`), against `module` copies of their
    specifications (`Spec/FundingM`, `Spec/FundingRevM`, `Spec/MarginM`). Two of them need more
    elaboration steps in the `module` form: `div_i128_floor` and `margin_requirement_ceil` carry a
    heartbeat limit of `10^6`, as `div_i128_floor` does in the `pnl` proofs. `Interface/Funding.lean`
    reads a `FundingIndexStepV1` through its five fields (`Model.step`). The codes are
    `Custom(12)` (`Overflow`), `Custom(35)` (`StateVersionMismatch`), `Custom(115)`
    (`InitialMarginOutOfRange`) and `2^32 + 3` (`ArithmeticOverflow`); the Instances check each
    one by `decide` on the extraction. `div_i128_floor` and `funding_pnl_for_signed_size_values`
    are stated in `Interface/Pnl.lean`, on the extraction at 006d4f53.
16. **`convert`.** The proofs of its four functions that do not use `U256` are a `module` copy of
    the plain proof, on the same extraction at 8f7606dd (`Real/ConvertBasic`), against a `module`
    copy of their specifications (`Spec/ConvertM`: `ColadaEngine/Spec/Convert.lean` and
    `Spec/ConvertBasic.lean`, word for word). At 006d4f53 and 3131d3ec, `convert.rs` differs from
    8f7606dd in `compose_confidence_bps` and a test module; the bodies of the four functions are
    the same, one line lower. `Interface/Convert.lean` reads a `MathError` as
    `ColadaEngineM.MathError` (`math`, one to one: `math_inj`) and a `PriceBoundsQ64` through its
    two fields (`Model.bounds`).
17. **Program candidate 65ad1449.** `net_exposure_within_limit` is proven on its own extraction at
    65ad1449 (`Real/NetH2`, taken with `--start-from` on the function and on `ColadaError`),
    against `Spec/NetM.lean`, in a `module` file. Aeneas translates its helper `wide` (a
    64 × 64-bit product from four 32-bit products) and its limb comparison as written: no hand
    model and no `U256`. `Interface/Net.lean` reads the candidate through
    `gross_floor_normalized_base_q64` and the long base of its side aggregates; a `ColadaError` is
    numbered by its discriminant, and the Instance checks by `rfl` that `NetExposureLimitExceeded`
    is 131.
18. **Every extraction taken again at 65ad1449.** Charon and Aeneas were run at 65ad1449 with the
    command of each extraction that the overlay's proofs use (32 commands), and each output was
    compared with the overlay's file after the same post-processing, source line comments aside.
    17 are identical. 11 differ in nothing but the variant `NetExposureLimitExceeded` in
    `Types.lean`, with an identical `Funs.lean`: `funding`, `margin`, `exposure`, `session`, `error`,
    `accounting::pool`, the open cost and pool fee of c28dc4d3, `step_side`, `quote` and `pnl` at
    006d4f53, and `accounting::ring` at 3131d3ec. The overlay now holds the 65ad1449 files of these
    11, and every proof builds on them. The Charon output of `cross` is identical apart from
    `ColadaError`; Aeneas on its moves passed the 2.5 GB cap (the moves together, and each move
    alone; the `--opaque` pattern given for the two encoders did not match them), so at 65ad1449 the
    proofs of the 8 functions of `cross` stayed on their extraction at 8f7606dd (item 26). The
    extractions of `quote`, `pnl` and `secure` at 8f7606dd differ as they did at 006d4f53, where
    their functions were proven again (items 12 and 14).
19. **Exit functions at 65ad1449.** Seven functions of `accounting::{liquidation, close,
    terminal}` are proven on their own extraction at 65ad1449 (`Real/Exit1`: 16 functions with
    `--start-from`, `checked_secure_fill` opaque, section 4), against `Spec/Incentive.lean` and
    `Spec/CloseExit.lean`, in a `module` file: the forced-close incentive (both kinds), the terminal
    liquidation and settlement incentives, the closed terminal surplus route,
    `close_only_valuation_live_vnext`, `decrease_remaining_allocated_atoms` and
    `degraded_close_price`. `Interface/Incentive.lean`
    reads each plan through the fields these functions read or write (released atoms, free atoms,
    payable claims, fee claim, fee ring cell, reward, reward revision, terminal total, backing, the
    final status as `liquidated`) and states each write through a setter (`setL`, `setP`, `setT`,
    `setF`, `setS`); the Instance sets each setter to the Rust struct update of the same fields, so
    a successful call returns the input plan with these fields written and the others unchanged.
    `Interface/CloseExit.lean` reads a position through its allocated atoms and its signed size.
    The 9 plan appliers of the same extraction are stated in `Interface/ExitApply.lean` (item 23).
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
23. **Plan appliers at 65ad1449.** The 9 functions of `Real/Exit1` that apply a plan to an
    account (`apply_live_close_full_margin_plan` and `apply_live_close_full_position_plan`, the
    terminal collect of a margin, bucket, position and solvency account, the terminal finalize of
    a margin, position and solvency account) have no specification file and no equality proof in
    the overlay: the Instance proves the statements of `Interface/ExitApply.lean` on the
    extraction, 6 by `rfl`, the collect and the finalize of a position by cases on the forced-close
    kind (1 or not) and on the pending episode (1 or not), and the collect of a solvency account
    through the monad law `bind_tc_ok` of the Aeneas library (`Result` is an interaction tree whose
    bind does not reduce by `rfl`). `Interface/ExitApply.lean` leaves the four account types and
    the three plan types abstract, reads each plan through the fields the appliers read and an
    account through the three fields they test or keep (`allocated_user_atoms_total`,
    `forced_close_kind`, `episode_pending`), and states each write through a setter (`setMargin`,
    `setBucket`, `clearPosition`, `collectPosition`, `finalizePosition`, `setSolvency`,
    `setSolvencyFinal`). The Instance sets each setter to the Rust struct update of the fields
    named in its documentation, so each applier returns the input account with these fields
    written and the others unchanged. Read in this repository alone, the statements say that each
    applier never fails and that its result is the setter applied to the input account and to the
    plan fields named.
24. **Protective settlement timeout at 65ad1449.** `validate_protective_settlement_timeout_vnext`
    (liquidation.rs:138) is extracted alone at 65ad1449 (`--start-from`, one hand model:
    `Option::is_none_or`). The Instance proves the statement of `Interface/ProtectiveTimeout.lean`
    against `Spec/ProtectiveTimeout.lean` by cases on the market status, the incident flag and the
    two checked subtractions; it reads the body of the Aeneas library's checked subtraction with
    `import all`, as `RealEquiv/ExitTimeout.lean` does. `Interface/ProtectiveTimeout.lean` reads a
    `MarketMarginVNext` through its status, mapped one to one onto the states of the
    specification (`spec_status`), and through its three incident fields; the refusal is
    `ColadaError::ProtectiveSettlementNotEligible` through `EngineError::Custom` (code 109). Read
    in this repository alone, the statement says that the function never fails and answers `Ok`
    exactly when the rule of the specification admits.
25. **Program candidate d8a4d29f.** The engine of d8a4d29f was exported from the git objects of the
    program repository, and Charon and Aeneas were run there with the commands of the 34
    extractions taken at 65ad1449, and Charon alone on `cross`. Each output is, byte for byte, the
    65ad1449 output of the same command, apart from three source-line comments in the extraction of
    `net_exposure_within_limit`, whose source moved 8 lines; the overlay now holds that file, and
    every proof builds on the d8a4d29f files. `point_value_cmp` and
    `net_exposure_above_floor_allowed` are proven on their own extraction (`Real/NetFloor`, taken
    with `--start-from` on the two functions, the three constants and `ColadaError`; two hand
    models, section 3), against `Spec/NetFloorM.lean`, in a `module` file. That extraction holds its
    own copy of `net_exposure_within_limit`, whose text is that of `Real/NetH2`, with the proof of
    item 17 word for word. For `point_value_cmp`, the proof names each 128-bit intermediate value
    and shows it equal to its integer value, so no step wraps. `Interface/NetFloor.lean` extends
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
    (`accounting::liquidation`) are proven on their own extraction (`Real/Exit2`, taken with
    `--start-from` on the three and on `spend_funded_loss` and `apply_live_close_full_solvency_plan`
    of `accounting::solvency`, with `-sequential`; no refused body, no hand model, no
    post-processing rule applies), against `Spec/CloseReward.lean`, in a `module` file.
    `Interface/CloseReward.lean` reads a reward through its two amounts, settlement epoch, revision
    and paid nonce (`rdR`) and through its other fields (`idR`), and a market margin account through
    its settlement reward epoch, payable claims, recognized raw atoms, pending settler reward atoms
    and revision (`rdM`) and through all its fields but the last four (`idM`). The Instance sets
    `idR` and `idM` to the account with those fields at 0, and proves that the two readers together
    determine the account (`reward_ext`, `margin_ext`): the statements that a successful call keeps
    `idR` and `idM` say that it writes no other field. `same` is the test that the reward and the
    margin name the same market, incarnation, collateral descriptor and descriptor hash; the Rust
    joins these four tests and those of the revision and the paid nonce with `||` under one error,
    and the specification makes them as one test. Aeneas translates the test
    `payout_atoms == 0 && reward.settlement_atoms == 0` as two nested tests and copies the code
    after it into both branches; the two copies are the same term, and the proof folds them into
    one.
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
    (`accounting::liquidation`) is proven on the extraction `Real/Exit3`, taken with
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
    `Real/Exit2` in one Lean file: both declare the same root-level discriminant instance of
    `ColadaError`, so the helper lemmas of `RealEquiv/Exit2C.lean` are copied into
    `RealEquiv/Exit3R.lean`.
30. **Reward cap and closeout capacity at d8a4d29f.** `liquidation_reward_cap_atoms` and
    `closeout_capacity_sufficient_vnext` (`accounting::liquidation`) are proven on the extraction of
    item 29, against `Spec/CloseoutCap.lean`, on every input on which the wide conversion each one
    calls returns. `Interface/CloseoutCap.lean` reads that answer as the conversion returns it: a
    `U256` as its value (`Interface.U256.value`), a `MathError` as `Interface.Error.MathErr`
    (`wide`), or, after `Result::ok`, as an optional value (`wideOk`); `fifty` is the `U256` of
    50,000,000 that `U256::from_u64` builds. The specification narrows a value as
    `try_u64().unwrap_or(u64::MAX)` does: the value below `2^64`, `u64::MAX` from `2^64` on; on a
    conversion error, the capacity check reads `u64::MAX` too, as the Rust does
    (`.ok().and_then(...).unwrap_or(u64::MAX)`). The certificate test is the closure the Rust
    passes to `Option::filter` (the hand model of item 29); its `checked_add(1) == Some(revision)`
    is read as `source + 1 = revision` on integers, which is false on an overflow since the
    revision is below `2^64`. `RealEquiv/Exit3C.lean` copies the `U256` limb lemmas of
    `RealEquiv/NumU256.lean` for this extraction's `U256`, for the reason of item 29.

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
    (`accounting::terminal`) are proven on the extraction `Real/Exit4`, taken with `--start-from`
    on the four, with `--opaque` on `apply_trader_ring_plan`, `checked_bucket_claim_total`, the
    account encoders of `state::accounts`, the wide conversions, the `U256` operations and the
    `q64` products; no refused body; the post-processing renames 4 `FnOnce` implementations
    (rule 5). The three appliers are proven equal to the record update their Rust writes, whatever
    the ring applier returns on each ring. `Interface/BucketApply.lean` reads a bucket through the
    fields an applier writes and through the rest of its fields (`keep`, as in item 31), and a
    decrease through `RealSpec.CloseExit.remaining`, the specification of
    `decrease_remaining_allocated_atoms` (item 19), which this extraction translates again and
    which is proven again on it. The terminal entry is proven against `Spec/BucketApply.lean` on
    every input on which the margin encoder returns; a successful entry returns `settled` (status
    `Settled`, the revision plus one), which keeps every other field (`keepM`). The lifecycle of a
    market is read as `Lifecycle`, variant by variant. This extraction cannot be imported with
    `Real/Exit1` or `Real/Exit3` in one Lean file (item 29), so `RealEquiv/Exit4B.lean` copies the
    helper lemmas it needs.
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
    `validate_degraded_close_full_solvency_plan` (`accounting::solvency`) are proven on the extraction `Real/Exit5`, taken with
    `--start-from` on `validate_live_close_full_solvency_plan` and
    `validate_degraded_close_full_solvency_plan` and with `-sequential`, against
    `Spec/SolvencyCheck.lean`, on every input; no refused body, no opaque function reached, no
    `FnOnce` rename. `Interface/SolvencyCheck.lean` reads a joint observation through the twelve
    fields the identity test reads (`Obs`; the ordered input hash as the test that it is 32 zero
    bytes) and a `U192VNext` through `value`, the number its three limbs make, least significant
    first. The specification reads the funding limit `[0, e << 63, e >> 1]` of
    `validate_aggregate_shape` as `e · 2^127`; the proof checks it for every `u64` `e` (the bit
    that `e << 63` shifts out is the bit that `e >> 1` drops). `u192_lt` is proven through its
    loop over the reverse range `0..3`, as the `compare` of `num::u256`.
    `validate_close_full_solvency_plan_at` is proven against `closeAt`, which takes the answer of
    `validate_live_liability_candidate` on the plan's live liability as an argument and lists the
    tests of the Rust in their order, one test per `if` (the Rust joins the funding tests with
    `||`, and the extraction repeats the code that follows each of them). The interface reads the
    solvency account through `Solv` (status, terminal phase, freeze slot, its four keys as one
    test, its funding fields and its solvency revision) and a funding candidate through `Fund`.
    The degraded check is proven with the derived `Clone` and `PartialEq` of
    `JointObservationVNext` (the `PartialEq` is equality, field by field); the interface reads its
    test through `agrees`, which the instance defines as the equality of the 20 other fields.
36. **Terminal finalize of a position at d8a4d29f.** `terminal_finalize_economic_position`
    (`accounting::terminal`) is proven on the extraction `Real/Exit7`, taken with `--start-from`
    on it, with `-sequential` and the opaque list of item 33 (the position encoder is the one
    reached), against `Spec/TerminalFinalize.lean`, on every position whose encoding returns; no
    refused body, no `FnOnce` rename. In the LEAN-FIN3 census (65ad1449, default schedule, no
    opaque name) it was one of 12 functions for which Aeneas passed the 2.5 GB cap; with
    `-sequential` and the opaque list, Aeneas translates it at 62 MB and the 11 others at most
    696 MB. `Interface/TerminalFinalize.lean` reads a position through the eleven fields the
    function reads (`Pos`: the pending flag as its `u8` value, the status variant by variant) and
    names `clearNotional` the position with its entry notional set to 0, which the instance
    defines as the extracted record update of the Rust write `position.entry_notional_quote_e6 = 0`.
37. **Position shape, the 192-bit product, sum and difference, and the contribution of a
    position at d8a4d29f.** `validate_position_shape`, `u192_mul_u64_u128`, `u192_checked_add`,
    `u192_checked_sub` and `position_contribution` (`accounting::solvency`) are proven on the
    extraction `Real/Exit6`, taken with `--start-from` on these five, with `-sequential` and the opaque list of item 33 (no opaque name
    reached); no refused body, no `FnOnce` rename. The check is proven against
    `Spec/PositionShape.lean`, which lists the ten tests of the Rust's `||` chain in their order,
    one per `if`; the funding remainder test, `u64::try_from` of the remainder matching `Ok(r)`
    with `r` below the absolute value of the size, is read as `remainderFits`: the remainder is
    from 0 to `u64::MAX` and below the absolute value of the size. `Interface/PositionShape.lean`
    reads a position through the nine fields the check reads (`Pos`; the status as the test that
    it is `Open`) and states that the size it reads is that of an `i64` (`size_bound`, proven
    from the type), which the converse of the headline `shape_iff` uses. The product is stated
    on `value`, the number the three limbs of the result make, least significant first; the proof
    shows that neither the low product, the high product nor their sum overflows `u128`.
    The sum is stated on `value` as `add192`: the sum when it is below `2^192`, `Overflow`
    otherwise; the proof follows the three passes of the loop, the carry staying at most 1. The
    difference is stated as `sub192`: the difference when the first number is at least the
    second, `Underflow` otherwise; each pass of the loop is shown to keep the new limb, plus the
    limb taken and the borrow, equal to the limb of the first number plus the new borrow times
    `2^64`.
    `position_contribution` is stated as `contribution`: the refusal of the check, or the three
    amounts, the funding remainder read as `toNat` (the Rust `as u64`, exact once the check holds:
    the remainder is from 0 to below the absolute value of the size). The interface also states
    that the funding checkpoint it reads is that of an `i128` (`checkpoint_bound`, proven from the
    type), which `contribution_values` uses to show that the 192-bit sum never overflows
    (`|size| · |checkpoint| ≤ 2^190`).
38. **`U256` operations and `q64` products at d8a4d29f.** `checked_add`, `checked_sub`,
    `checked_mul_u64`, `checked_mul_u128`, `div_rem_bounded` and `div_ceil_bounded`
    (`num::u256`), and `mul_q64_floor` and `mul_q64_ceil` (`num::q64`), are proven on the
    extraction `Real/U256H` (section 4, item 6), taken with `--start-from` on the two modules and
    `-sequential`; no refused body, no opaque name. `Interface/U256Ops.lean` reads a `U256` as its
    value (`Interface.U256.value`) and a `MathError` as `MathErr`, and states each function on
    every input: the exact result when it is in range, the named error otherwise. The proofs of
    the three loops follow them limb by limb with the carry or borrow at most 1. The division is
    proven as the Rust computes it: when the high limbs of both numbers are zero, with the `u128`
    division; otherwise, from the index of the top nonzero limb (`rposition`, through its model),
    bit by bit from the top significant bit down to bit 0, by induction: after the bits above `k`,
    the quotient and the remainder are those of the value shifted right by `k`, and the remainder
    stays below the denominator and below `2^255`, so the doubling of the remainder never
    overflows. The proofs copy the `U256` lemmas of `RealEquiv/NumU256.lean` and
    `Instances/NumU256.lean` for this extraction's `U256`: the two extractions declare an
    instance of the same name at the root and cannot be imported together.
39. **Live liability at d8a4d29f.** `aggregate_from_solvency`, `live_upper`,
    `compute_live_upper`, `select_live_upper` and the candidates
    `candidate_observe_live_liability`, `candidate_open_live_liability`,
    `candidate_remove_live_liability` and `candidate_resize_live_liability`
    (`accounting::solvency`) are proven on the extraction `Real/Live`, taken with `--start-from`
    on these functions and `candidate_open_allocation`, `-sequential` and the opaque names of
    `Real/GENERATE.md`; no refused body, and no opaque name reached. The `U256` arithmetic of
    `live_upper` runs on the hand model of the limb loops (section 4, item 6).
    `Interface/LiveLiability.lean` reads an account through the fields the candidates read
    (`Solv`: the aggregates, the side aggregates, the remaining quote of the funded loss
    allowance and whether the runtime status is live), a position as `Pos`, as
    `Interface/PositionShape.lean` does, and a candidate as `Cand` (the aggregates, the upper
    bound and the side aggregates). The binding check of a position to the account (the same
    market, incarnation, collateral descriptor and descriptor hash) is a field of the model
    (`same`, `sameQ`), whose instance is the test the Rust makes, field by field.
    `compute_live_upper` and `select_live_upper` are stated as changing only the upper bound of
    the candidate they take (`Sets`). The resizing replaces the funding product of the open position by that of the
    resized one with a 192-bit difference then a 192-bit sum, read as `swap192`. The proof of
    `live_upper` shows that the numerator never overflows `U256`: it stays below `2^194`. The
    proofs copy those of `Exit5S`, `Exit6`, `SolvStep` and `U256H` for this extraction.
40. **Open allocation at d8a4d29f.** `candidate_open_allocation` (`accounting::position`) and the
    vault ledger check it makes, `validate_vault_ledger`, are proven on the extraction `Real/Live`
    (item 39). `Interface/OpenAllocation.lean` reads a margin through the eight fields the
    allocation reads or writes (`Margin`: whether its lifecycle is `Active`, its bad debt, its
    recognized raw atoms, its seed, allocated user, backing and payable claim atoms, and its
    revision) and a trader bucket through four (`Bucket`: its free atoms, its allocated atoms, its
    count of open unsettled positions and its revision); `idG` and `idT` read the other fields,
    and the statement `keeps` says that a candidate's margin and bucket keep them. The binding
    check is a field of the model (`same`), whose instance is the test the Rust makes. The
    subtraction of the allocation from the bucket's free atoms, which the Rust makes with
    `checked_sub`, is not in the specification: the proof shows that it never fails once the
    allocation is at most the free atoms.
41. **Settler reward expiry at d8a4d29f.** `candidate_expire_settler_rewards`
    (`accounting::liquidation`) and `MarketMarginVNext::free_user_atoms_total` are proven on the
    extraction `Real/Exit3` (opaque margin encoder and wide conversions), by
    `RealEquiv/Exit3X.lean` and `RealEquiv/Exit3Y.lean`. `Interface/ExpireRewards.lean` reads a
    margin through the eight fields the expiry reads or writes (`Margin`: its pending settler
    reward atoms, its settlement reward epoch, its revision, its payable claim, backing, seed and
    allocated user atoms, and its recognized raw atoms); `idG` reads the other fields, and the
    statement `keeps` says that a candidate's margin keeps them. The binding check and the
    readiness test (market settled, solvency account terminal, collecting, funding not frozen) are
    fields of the model (`same`, `ready`), whose instances are the tests the Rust makes. The
    statements assume that the margin encoder returns on every margin and that
    `atoms_debit_ceil_wide` returns on the terminal positive quote, and read their answers: the
    encoder's answers on the margin and on the margin after (`next`), and the conversion's value
    or error code. The subtraction of the backing delta from the pending rewards, which the Rust
    makes with `checked_sub`, is not in the specification: the proof shows that it never fails,
    the backing delta being at most the pending rewards.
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
    `observation_is_identity_shape` repeats that of item 35 (`RealEquiv/Exit5S.lean`) on the types
    of this extraction. `Interface/ValidateLive.lean` reads an account through `Live` (whether its
    status is `Live`, whether its terminal phase is `Inactive`, its funding freeze slot, and whether
    each of its four keys is 32 zero bytes) and its last joint observation through `Obs`. The
    seven tests the Rust makes with `||` all return `InvalidAccountData`, so the specification
    tests them as one condition (`Live.ready`).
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

48. **Conversions, secure fills and four callers at d8a4d29f.** The nine `convert` functions
    that go through `U256` (`compose_confidence_bps`, `quote_e6_floor_wide`, `atom_ratio_wide`,
    `atoms_debit_ceil_wide`, `atoms_payout_floor_wide`, `credited_quote_e6_wide`,
    `cap_quote_wide`, `open_pre_haircut_requirement`, `final_debit_partition`) and
    `secure::secure_fill` and `secure::checked_secure_fill` are proven on one extraction, taken
    with `--start-from` on these eleven and on `degraded_close_price`,
    `liquidation_reward_cap_atoms`, `closeout_capacity_sufficient_vnext` and
    `candidate_open_pool_fee`, with `-sequential` and `--opaque` on the account encoders,
    `apply_trader_ring_plan` and `checked_bucket_claim_total`, from the copy of section 4, item 6
    (Charon 298 MB, Aeneas 355 MB, no refused body), against `Spec/ConvertWideM.lean` and
    `Spec/SecureFillM.lean`. Its `U256` declarations are the text of those of `U256H`, whose
    proofs are reused under a renamed namespace. In this extraction the four callers call the
    conversions and the fill; their bodies are those of their earlier extractions (`Real/Exit1`,
    `Real/Exit3`, `Real/CandOpen`), whose proofs are reused. `Interface/ConvertCallers.lean`
    states them with models that hold no conversion and no fill: the statements of
    `Interface/CloseExit.lean`, `Interface/CloseoutCap.lean` and `Interface/PoolFee.lean` that took
    their answers as hypotheses are restated without them. A `U256` is read through the value of
    its four limbs, a `MathError` through `ColadaEngineM.MathError`.
49. **The nine accounting functions at d8a4d29f.** `candidate_decrease_position`,
    `apply_live_decrease_position_plan` (with `decrease_remaining_allocated_atoms`, which it
    calls), `candidate_increase_position`, `candidate_funding_accrual_vnext`,
    `candidate_enter_terminal_observation_only_vnext`, `candidate_refresh_closeout_capacity_vnext`
    and `candidate_freeze_terminal_coverage_core_vnext` are proven each on its extraction of the
    12 of item 36 (one at a time, `-sequential`, the opaque list of item 33), against
    `Spec/DecreaseM.lean`, `Spec/DecreasePlanM.lean`, `Spec/IncreaseM.lean`,
    `Spec/FundingAccrualM.lean`, `Spec/TerminalEntryM.lean`, `Spec/CloseoutRefreshM.lean` and
    `Spec/FreezeCoreM.lean`. The extraction of `candidate_freeze_terminal_coverage_vnext` is that
    of the freeze core plus three types (`OwnerBucketTraderVNext`, `PositionStatusVNext`,
    `PositionVNext`), the derived `PartialEq` of `PositionStatusVNext` and the wrapper; the
    extraction of `candidate_accept_joint_observation_secure_vnext` is that of the funding accrual
    (the same text for its 12 types, 7 functions and 3 external functions) plus 3 types, 23
    functions and the `Clone` model of `Option`. In both cases the declarations that the larger
    extraction adds are copied into the namespace of the proven one, after a check that every
    shared declaration is the same text, so the wrapper calls the proven core and the acceptance
    the proven checks; they are proven against `Spec/FreezeM.lean` and `Spec/AcceptM.lean`. The
    acceptance repeats the proofs of `RealEquiv/Exit5S.lean` (item 35) on its types: the identity
    shape, the 192-bit order, the aggregate check and the live liability check. Opaque in these
    extractions: `PositionVNext::encode` in the decrease, the plan and the increase (the
    statements hold whatever it returns); `MarketSolvencyVNext::encode` in the others (the
    statements of the accrual and of the terminal entry assume that it returns on the account,
    those of the acceptance that it returns on the account and on the candidate, and those of the
    refresh and the freezes hold whatever it returns); `quote_e6_floor_wide` in the refresh and
    the freezes (the statements hold for each of its answers, read through `quoteR`); and
    `checked_mul_u64`, `div_rem_bounded` and `div_ceil_bounded` in the increase, whose statements
    assume `U256Exact`, word for word the answers that `Interface/U256Ops.lean` proves of them.
    Each interface reads the accounts through the fields the function reads, states the fields
    it writes, and states that the other fields are those of the account.

## 6. Not covered

- The wrapper and matcher programs, account decoding by the programs, signer checks and CPI.
- The SBF compilation (rustc, LLVM) and the Solana runtime.
- The engine functions that are not extracted or not proven (`README.md`, coverage table).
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
  `plan_terminal_finalize_vnext`), none for which Aeneas passes the 2.5 GB cap
  any more (the 12 of the census translate one at a time with `-sequential` and opaque
  encoders, item 36), and none translated but not proven. 72 are proven.
- The four `num::u256` limb loops as the program writes them, over `iter_mut().enumerate()`:
  the statements of `Interface/U256Ops.lean`, `Interface/LiveLiability.lean`,
  `Interface/ConvertWide.lean` and `Interface/ConvertCallers.lean` are proven on their form over
  `0..4` (section 4, item 6).
- The value of `checked_bucket_claim_total` and `apply_trader_ring_plan` in `Real/Ring65b`, and
  of `apply_trader_ring_plan` in `Real/Exit4` (section 4). `checked_secure_fill`, opaque in the
  extraction of `degraded_close_price` at 65ad1449, is proven at d8a4d29f (section 5, item 48).
- The answers of the opaque functions of section 5, item 49: the account encoders (assumed to
  return where stated there), `quote_e6_floor_wide` in the refresh and the freezes (not composed
  with its proof of item 48), and the three `U256` operations in the increase (`U256Exact`).
- The program's wrapper code around the net test: `Spec/WrapperNetGate.lean` is a hand
  specification of its net test (the floor read, the skip and the two calls), not a proof about
  that code.
- In `colada-shared` (section 7): every function other than `hashes::feed_policy_hash`,
  `terminal_proof::validate_lifecycle`, `retirement_proof::flat` and its helper
  `retirement_proof::zero`.

## 7. colada-shared

Every theorem about a function of `colada-shared` (`Shared/`, `modules/shared.txt`) is proven on a
model extracted automatically from the Rust by an unverified translator (Charon and Aeneas, nightly
2026-11-25), at the program candidate edba36ea, one extraction per function (`--start-from`).
Library functions without an Aeneas model are modelled by hand from the Rust documentation:
`<[T] as PartialEq<[U; N]>>::eq` and `ne`, called by `terminal_proof::validate_lifecycle` and
`retirement_proof::flat`, and `Iterator::all` on `slice::Iter`, called by `retirement_proof::zero`,
with the models of the engine's state codec word for word; the default method `Iterator::all`,
called by `flat` on `(392..584).step_by(24)`, from its documentation. `step_by` on a `usize` range
is the Aeneas library's model, with its specifications. `solana_sha256_hasher::hashv`,
`solana_hash::Hash::to_bytes` and the type `solana_hash::Hash` are opaque: the theorems hold
whatever they return. No theorem is about the compiled program.

Choices in the `Shared/Interface/` statements:

1. `Shared/Interface/Hashes.lean`: `feed_policy_hash` returns `to_bytes` of `hashv` on six parts
   whose bytes are stated, in order. `binds` (`Shared/Headline/Hashes.lean`) takes one hypothesis on
   the digest, in its statement: two digests with the same bytes come from parts with the same
   concatenated bytes. With it, two equal results computed with generations of the same length come
   from the same five inputs.
2. `Shared/Interface/TerminalProof.lean`: `validate_lifecycle` equals its specification on data of
   at least 10 market bytes, 364 runtime bytes and 227 view bytes. On shorter data the Rust indexes
   out of range and panics; there the statement says that an `Ok` answer means the test passed. A
   `ProgramError` is read as the `u64` code of `From<ProgramError> for u64`
   (solana-program-error 3.0.1): `Custom(n)` as `n`.
3. `Shared/Interface/RetirementProof.lean`: `flat` and `zero` equal their specifications on any
   data, with no domain: `zero` reads with `get`, and `flat` reads by index after its length tests.
   `Shared/Props/RetirementProof.lean` says what the specifications state about the bytes.
