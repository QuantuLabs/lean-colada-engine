# What the proofs rely on

Each point once. The census of `COVERAGE.md` is of
the Rust crate `colada-engine` at the release commit 5b65de6c (engine tree 35112c97); `NOTES.md`
gives the details of each point, item by item, with the source commit each item was checked at.

## 1. The translation

The Rust is translated to Lean by Charon (with Rust `nightly-2026-09-17`) and Aeneas, release
`nightly-2026.11.25-fb44cb4`, and every theorem about the Rust is proven on the translated code.
The theorems rely on the translation to render the Rust semantics: integer
overflow becomes a `fail`, `as` casts wrap, `>>` on a signed value is arithmetic, an index out of
range panics, and a loop becomes a fixpoint. The Aeneas library's models of Rust primitives
(checked arithmetic, casts, byte conversions, slice copies, range indexing) are trusted; one known
difference, `checked_rem` on `MIN % -1`, is not reached by the engine (`NOTES.md`, section 2). A
post-processing of the generated Lean renames and annotates, and changes no logic; some generated
files are re-indented, and one extraction uses one extra Charon option (`NOTES.md`, section 2).

## 2. Where the extraction is

The Lean code that Aeneas generates from the Rust, and the proofs that each extracted function
satisfies its `Refines` statement of `Interface/`, are kept outside this repository, next to the
Rust source they come from; they are not published here. The extraction is reproduced by running
Charon and Aeneas of the release above on the program's source at the release commit, with the
Aeneas Lean library linked by `scripts/link-aeneas.sh`. Its own check builds every module one at a
time and refuses `sorry`, an `axiom` declaration and `native_decide` in every file it uses. A
reader of this repository alone checks that the headline theorems follow from the `Refines`
statements and that the properties hold for the specifications.

## 3. Lean, Mathlib and the axioms

- Lean v4.36.0 (`lean-toolchain`) and its kernel.
- Mathlib at the revision pinned in `lake-manifest.json`.
- The Aeneas Lean library of the release above.
- The axioms `propext`, `Classical.choice` and `Quot.sound`. The axiom check, `scripts/axioms.sh`,
  prints `#print axioms` for every theorem of the module lists and refuses any other axiom; it
  compares the theorems reported with `scripts/expected/theorems.txt`. The cited theorems of the
  census, which live with the extraction, were read the same way (522 theorems in 217 modules, on
  2026-12-01): the only axioms reached are the same three.
- `decide` is used on finite tables in some files, checked by the kernel; `native_decide` is not
  used (`scripts/scan.py` refuses it).

## 4. The shared models of Rust `core`

Aeneas does not translate Rust's `core` library. The extractions call 77 distinct `core` functions
that the Aeneas library does not define or does not define on a mutable borrow. `Shared/RustCore/`
holds one model for 75 of them, and in `IterMut.lean` four more for iteration over mutable borrows.
Each model has a theorem that characterises it for every input. The models are checked against the
Rust standard library: 16,485 calls in `tests/rustcore/vectors.tsv`,
12,351 in `tests/rustcore/vectors_adt.tsv` and 4,394 in `tests/rustcore/vectors_itermut.tsv`,
produced by `rustc` 1.98.0 from the generators in `tests/rustcore/` and compared by
`scripts/check.sh`; no call differs. With the extraction, each extraction's own copy of a `core`
function is proven equal to the shared model. Two `core` functions have no model and stay opaque
wherever they occur. The 295 rows of the column "Proven, on shared models of Rust `core`" rest on
these compared models. `NOTES.md`, section 3, lists each model.

## 5. Hand-written parts

- The specifications (`Spec/`, `ColadaEngine/Spec/`) are written by hand from the Rust and its
  documentation comments; the theorems prove the code equal to them, and `Props/` and `Headline/`
  prove what the specifications guarantee.
- The statements (`Interface/`, `Headline/`) are written by hand and read by a person; the census
  column of each row is computed from the cited statement as the build prints it.
- Pieces of Rust that Aeneas did not translate faithfully were written by hand. At 5b65de6c the
  only hand-written engine bodies used by a census row are the two `validate_intrinsic` validators,
  in the extractions that do not translate them. Each is proven equal to the extracted validator,
  and the eleven rows that use them rest on that equality (`NOTES.md`, section 4).
- The choices made in the `Interface/` statements (abstract account types, opaque encoders,
  hypotheses on callees) are listed in `NOTES.md`, section 5.
- Lean module descriptions that cite this file for the hand model of the `U256` limb loops, or for
  the copies of the source with rewritten loops ("scratch forms"), refer to `NOTES.md`, section 4
  (items 6 and 17).

## 6. Differential tests

The only differential tests in this repository are the comparisons of the shared models of Rust
`core` with the Rust standard library (section 4). The engine itself is not tested here.

## 7. Out of scope

- The wrapper and matcher programs, account decoding by the programs, signer checks and CPI.
- The SBF compilation (rustc, LLVM) and the Solana runtime.
- The correctness of Charon and Aeneas themselves (section 1).

`NOTES.md`, sections "What is not covered" and 6, give the full list. The crate `colada-shared`,
at the program candidate edba36ea, is covered by `NOTES.md`, section 7.
