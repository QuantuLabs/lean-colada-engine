# Trust statement

Every theorem about the Rust is proven on a model extracted automatically from the Rust by an
unverified translator (Charon and Aeneas, nightly 2026-11-25). No theorem here is about the deployed
program as a whole. A theorem holds for the Rust crate `colada-engine` at 8f7606dd (or at the
candidate c28dc4d3, or at the program candidate 006d4f53, for the islands marked so) as far as every
point below is faithful.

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
  in every file it uses, the generated files and the hand models included. Last run on 2026-11-28:
  149 modules, 200 files, exit 0; the 64 theorems of the 17 Instances and the 30 theorems of the
  `secure` proof at 006d4f53 use the three standard axioms (see section 2).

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
- **The post-processing** of the generated Lean: it qualifies `read_discriminant` and renames the
  parameters that shadow a declared name (`error` to `error1`, `secure` to `secure1`). It changes
  no logic.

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
| `cross` | 1 | `RangeInclusive::contains` |
| `state::accounts` helpers | 4 | `RangeInclusive::contains`, `Option<&T>::copied`, `PartialEq` for `Option`, `slice::Iter::all` |
| `oracle::admission`, budget and quality marker | 2 | `Option::ok_or_else`, `PartialEq` for `Option` |
| `oracle::admission`, readers and ticker | 6 | `u8::is_ascii_uppercase`, `u8::is_ascii_digit`, `RangeInclusive::contains`, `Option::and_then`, `Result::ok`, `slice::Iter::all` |
| `oracle::liveness`, `t1` | 1 | `eq` of a slice with an array |
| `oracle::liveness`, helpers | 1 | `slice::Iter::all` |
| candidate c28dc4d3, open cost and pool fee | 6 | `TryFrom<u128> for u64`, `TryFrom<i128> for u64`, `i64::unsigned_abs`, `RangeInclusive::contains`, `Option::ok_or_else`, `Option::and_then` |
| program candidate 006d4f53, `accounting::solvency::step_side` | 2 | `Option::as_mut` (the option, and the write-back of the updated option into its place), `Option::ok_or_else` |
| program candidate 006d4f53, `state::episode` readers | 0 | — |
| program candidate 006d4f53, `secure`, step and breaker | 2 | `u128::abs_diff`, `RangeInclusive::contains` |

That is 89 models. The same Rust function appears in several extractions; its model is then the
same, word for word, except for the two `i64::try_from` models of the session conversions
(section 5, item 10).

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

No theorem unfolds the models 2 to 5. The theorems that use these functions hold whatever the
functions return.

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
   `TradingSessionLaneTopologyInvalid` = 66 at 8f7606dd, and `InvalidOraclePrice` = 29 at c28dc4d3.
4. **Copied reading definitions.** Some statements need a definition that the overlay's proofs use:
   `bytes`, `lane`, `laneCond`, `lanesFrom`, `market`, `inc`, `marketCond` and `marketsFrom`
   (`Interface/Session.lean`), `leValue` and `leNum` (`Interface/Bytes.lean`), `tickerChar` and
   `tickerOk` (`Interface/OracleAdmit.lean`), `magic`, `headerOk` and `t1Rule`
   (`Interface/Liveness.lean`), and the exit-timeout `rule` (`Spec/ExitTimeout.lean`). Each is a
   copy; the Instance proves the copy equal to the overlay's definition, by `rfl`, by unfolding or
   by induction, so a statement here means what the overlay proves.
5. **Abstract account types.** `Interface/Codec.lean`, `Interface/Cross.lean` and
   `Interface/PoolFee.lean` leave the account structures abstract, read through field projections
   that the Instance sets to the Rust struct fields. Their statements describe a call that succeeds:
   they say nothing about when it fails, nor about the encoded bytes.
6. **Panics stated as such.** On data shorter than 140 bytes, `t1` is stated to return
   `fail .panic` (`Interface/Liveness.lean`, `Headline/Readers.lean`), as the extraction does.
7. **Specifications shared with the overlay.** The overlay's equality proofs import five `module`
   specifications of this repository directly (`Spec/SessionM`, `Spec/SessionOrder`,
   `Spec/OracleBudget`, `Spec/CandOpenM`, `Spec/SecureCandidateM`), and the reused files of
   `ColadaEngine/`. Its plain proof
   files use copies of the other specifications and properties; its gate compares each copy with
   the file here, apart from the import lines (25 copies, 0 differences on 2026-11-28). Its
   Instances import `Interface/` and `Headline/`.
8. **Islands without an `Interface/` statement yet.** The equality proofs of `quote`, `policy`,
   `guard`, `funding`, `margin`, `pnl`, `route`, `accounting::pool`, `exposure`, `secure`
   at 8f7606dd, `convert`, and of part of `session` and `state`, are plain Lean files. A `module`
   file cannot import them, and a plain Instance file passes the 2.5 GB memory cap used for this
   work (the import base of a plain file alone passes it). For these islands the link between the
   specifications here and the Rust is made in the overlay, not in `Interface/`.
9. **`import all`.** Five Instances (`CandOpen`, `OracleBudget`, `PoolFee`, `SecureStep`,
   `Session`) use `import all` on the overlay file they restate, to read bodies the module system
   does not export.
   It adds no definition and no axiom.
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

## 6. Not covered

- The wrapper and matcher programs, account decoding by the programs, signer checks and CPI.
- The SBF compilation (rustc, LLVM) and the Solana runtime.
- The engine functions that are not extracted or not proven (`README.md`, coverage table).
- Whether a specification is the right rule. The specifications were written from the Rust and its
  documentation comments; a specification that copies a mistake of the code is still proven equal
  to it.
- For the 11 proven functions whose source changed between 8f7606dd and c28dc4d3, the theorems are
  about 8f7606dd.
- At 006d4f53: the 8 proven functions that are not re-pointed (`README.md`, "At the program
  candidate 006d4f53"), and the 32 whose extracted definitions are identical but whose proofs were
  not run again on the new extraction files.
