# Lean Colada Engine

At the release commit 5b65de6c (engine tree 35112c97), the Rust crate `colada-engine` has 543
functions (every `fn` with a body outside test code). Each is proven on a model extracted
automatically from the Rust by an unverified translator (Charon and Aeneas), in the column of the
table below that its cited theorem supports. The cited theorem of a row is the direct theorem about
the function; its statement, as the build prints it, decides the column. `COVERAGE.md` gives the
table by Rust module and one row per function, with the cited theorem and, for every row outside
the two proven columns, its domain or what its theorem leaves unstated.

<!-- census:begin -->
| Column | Functions |
|---|---:|
| Proven | 244 |
| Proven, on shared models of Rust `core` | 294 |
| For a stated domain | 1 |
| Under a stated hypothesis | 0 |
| On a hand-written model | 0 |
| One direction | 4 |
| On a rewritten form | 0 |
| Not proven | 0 |
| **Total** | **543** |
<!-- census:end -->

- Proven: one cited theorem, about the function's own extracted definition, gives for every input
  the returned value and the exact failure; it takes no premise on the answer of another function,
  no body written by hand is in its chain, and its hypotheses hold for at least one input.
- Proven, on shared models of Rust `core`: the same, where the extraction calls functions of Rust's
  `core` library, which the translator does not translate, through bodies written by hand that are
  each proven equal to the one shared model of that function, or through the shared model itself
  (`Shared/RustCore/`); the shared models are compared with the Rust standard library on test
  vectors, not proven equal to it (294 of the 294 rows rest only on compared models).
- For a stated domain: the cited theorem holds on a stated domain (a length, a bound), the domain is
  named with the row below, and no theorem gives the result outside it or proves that every caller
  respects it.
- Under a stated hypothesis: the cited theorem takes as a premise the answer of another function (an
  encoder kept opaque in its extraction), named with the row below.
- On a hand-written model: a body written by hand for an engine function is in the chain from the
  extraction to the statement, with no proven equality to the extracted body; the model is named
  with the row below.
- One direction: the cited theorem gives what a successful call returns, and not when the call
  fails or everything a refused call returns; what is left unstated is named with the row.
- On a rewritten form: the cited theorem is about a form of the source that the program does not
  hold.
- Not proven: no theorem meets the points above.

Not covered: the translator is not verified, and nothing here is about the deployed program as a
whole; the shared models of Rust `core` are tested against the Rust standard library, not proven
equal to it; the wrapper and matcher programs, the SBF compilation and the Solana runtime are
outside the census; section "What is not covered" below, `NOTES.md` and `TRUST.md` list the rest.

## What "proven" means here

A theorem about a function of the engine is proven on the Lean model that Aeneas generates from
the Rust (through Charon's intermediate form). The translators are not verified: the theorems say
what the generated model does, and that model is taken to behave as the Rust does. Nothing here
states that the engine, the deployed program or Colada as a whole is correct. Each statement relates
a function to a hand-written specification in plain Lean; the specifications were written from the
Rust and its documentation comments, and a specification that copies a mistake of the code is
still proven equal to it.

## What is not covered

- The wrapper and matcher programs, account decoding by the programs, signer checks and CPI.
- The SBF compilation (rustc, LLVM) and the Solana runtime.
- The translators (Charon, Aeneas): not verified.
- The shared models of Rust `core` (`Shared/RustCore/`): compared with the Rust standard library on
  test vectors, not proven equal to it.
- The one row outside the two proven columns: `degraded_close_price` (accounting/close.rs:883),
  stated when a secure reference is given (`Some`); the branch without one is not stated.
- The four rows in the column "One direction": `feed_oi_adjust_funded` (exposure.rs:136),
  `advance_trader_ring` (accounting/ring.rs:34), `classic_live_depth_row`
  (oracle/evidence.rs:413) and `write_array32` (state/cross.rs:255); `COVERAGE.md` names what each
  theorem leaves unstated.
- Whether a specification is the right rule.
- Statements that take another function's answer as a hypothesis, opaque encoders, rewritten loops
  and specifications of functions no longer in the program: `NOTES.md`, section "What is not
  covered", lists each.

## The sources

The census is of the release commit 5b65de6c of the Colada program repository (engine tree
35112c97, directory `programs/engine`, crate `colada-engine`). The directory `Shared/` holds the
same layers for three functions of the crate `colada-shared` (directory `programs/shared`) at the
program candidate edba36ea (`edba36ea65316b7f8f934ab976bb977a4e824379`): `NOTES.md`, section
"colada-shared at the program candidate edba36ea". Some properties in `NOTES.md` were proven at
earlier sources of the engine; each section there names its commit.

The Lean code extracted from the Rust, and the proofs that it satisfies each `Refines` structure,
are kept outside this repository, next to the Rust source they come from. This repository builds
without them. `scripts/link-aeneas.sh` links the Aeneas Lean library that the extraction and this
repository both use; the extraction is reproduced by running Charon and Aeneas (release
`nightly-2026.11.25-fb44cb4`) on the program's source at the release commit.

## How to check

Requirements: elan (it installs the Lean v4.36.0 of `lean-toolchain`), Python 3, and the Lean
backend of the Aeneas release `nightly-2026.11.25-fb44cb4` (directory `backends/lean` of the
release).

```
scripts/link-aeneas.sh <aeneas release>/backends/lean
lake exe cache get
scripts/check.sh
```

`scripts/check.sh` does, in order:

1. `scripts/coverage.py --check`: refuses a `COVERAGE.md`, or a census table of this README, that
   differs from what the script generates from `coverage/census.tsv`.
2. Builds the modules of `modules.txt`, then of `modules/shared.txt`, one Lean process at a time.
3. Runs the comparisons of `tests/rustcore`: each shared model of Rust `core` is evaluated on the
   committed vectors produced by the Rust standard library (`rustc` 1.98.0), and the check fails on
   the first difference.
4. `scripts/scan.py`: reads every Lean file of the module lists with comments and strings left out,
   and refuses `sorry`, `admit`, an `axiom` declaration, `native_decide`, `unsafe`,
   `implemented_by`, `extern`, an option that skips the kernel, an import from outside the roots of
   this repository, Aeneas, Mathlib and Lean's own libraries, a Lean file missing from the lists,
   and lists that differ from `scripts/expected/modules.txt`.
5. `scripts/lint.sh`: the file conventions (header, module description, scoped options, lines of at
   most 100 characters, the constructs not used, `fun` and `<|`).
6. `scripts/axioms.sh`, the axiom check: prints `#print axioms` for every theorem of the lists,
   refuses any axiom other than `propext`, `Classical.choice` and `Quot.sound`, and compares the
   theorems reported with `scripts/expected/theorems.txt`, so that a theorem removed or renamed is
   refused.

`scripts/check.sh shared` builds and checks the modules of `modules/shared.txt` alone.

The check covers the hand-written Lean of this repository: the specifications, their properties,
the `Interface/` statements and the headline theorems, which take the `Refines` statements as
hypotheses. That the extracted Lean satisfies the `Refines` statements, and the census, are checked
with the extraction, outside this repository (`TRUST.md`).

## Layout

| Path | Contents |
|---|---|
| `Spec/`, `ColadaEngine/Spec/` | Hand-written specifications, in plain Lean. |
| `Props/`, `ColadaEngine/Proofs/` | Properties proven on the specifications. |
| `Interface/` | `Model` (extracted signatures) and `Refines` (what each returns); no body. |
| `Headline/` | Headline theorems, each taking `Refines m` as a hypothesis. |
| `Shared/` | `colada-shared`; `Shared/RustCore/`: the shared models of Rust `core`. |
| `tests/rustcore/` | Rust standard library vectors, their generators, the Lean comparisons. |
| `coverage/` | `census.tsv`: the census, one row per function. |
| `scripts/` | Check, scan, lint, axiom check, coverage generator, Aeneas link. |
| `modules.txt`, `modules/` | The module lists the check builds. |

## Files

- `COVERAGE.md`: one row per function of the engine at 5b65de6c, generated.
- `THEOREMS.md`: the headline theorems.
- `TRUST.md`: what a reader must trust.
- `NOTES.md`: statements and limits outside the census.

## History

Earlier states of this repository remain in the git history.

## License

Apache License 2.0: see `LICENSE` and `NOTICE`.
