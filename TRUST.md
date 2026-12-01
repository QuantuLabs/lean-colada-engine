# What the proofs rely on

The census of `COVERAGE.md` is of the Rust crate `colada-engine` at the release commit 5b65de6c
(engine tree 35112c97). This file says once what is public, how each part is checked, and what
the proofs rely on; `NOTES.md` gives the details item by item, with the source commit of each.

## 1. What is public and what is kept with the Rust source

This repository holds the specifications (`Spec/`, `ColadaEngine/Spec/`), the properties proven
on them (`Props/`, `ColadaEngine/Proofs/`), the statements about the extracted functions
(`Interface/`: `Model`, the extracted signatures; the readings of their types; `Refines`, what
each function returns), the headline theorems (`Headline/`), the crate `colada-shared` and the
shared models of Rust `core` (`Shared/`), the Rust standard library vectors (`tests/rustcore/`)
and the census (`coverage/census.tsv`).

Kept with the Rust source of the program, and not published: the Lean code that Charon and Aeneas
generate from the Rust; the copies of the source in which one construct is written another way
(`NOTES.md`, section 4); the proofs that each extracted function equals its specification; one
instance per `Interface/` file, which sets the fields of `Model` to the extracted functions and
proves `Refines` for them; and the theorems the census cites. Each census row names its theorem
and the file it is in, relative to the extraction.

## 2. What is checked, and where

A reader of this repository alone runs `scripts/check.sh` (`README.md`, "How to check"): the
Lean kernel checks every specification, property, statement and headline theorem; a headline
theorem about an extracted call holds for every model `m` with `Refines m`; the shared models of
Rust `core` are compared with the vectors of the Rust standard library; and every theorem of the
module lists is shown to use the three standard axioms only. The reader sees, for each census
row, the function, its column and the full name of its theorem.

Checked with the extraction: that the extracted functions satisfy `Refines`, and the theorems the
census cites. For each cited theorem, its axioms are listed with `#print axioms` (section 4), and
the code of the modules it imports, the generated code and the hand models included, is searched
for `sorry`, `admit`, a declared `axiom`, `native_decide`, `unsafe`, `implemented_by` and
`extern`. The copies of the plain specifications that the extraction's proofs use are compared
with the files of this repository.

## 3. The translation

The Rust is translated to Lean by Charon (with Rust `nightly-2026-09-17`) and Aeneas, release
`nightly-2026.11.25-fb44cb4`. The theorems rely on the translation to render the Rust semantics:
integer overflow becomes a `fail`, `as` casts wrap, `>>` on a signed value is arithmetic, an index
out of range panics, and a loop becomes a fixpoint. The Aeneas library's models of Rust
primitives (checked arithmetic, casts, byte conversions, slice copies, range indexing) are
trusted; one known difference, `checked_rem` on `MIN % -1`, is not reached by the engine
(`NOTES.md`, section 2).

For each census row, every extracted definition, type and constant that the subject of its
theorem reaches was translated from Rust text identical, byte for byte, to the same item at
5b65de6c: 3,009 of 3,014 items, compared item by item with the release. The five others belong
to one function, `accounting::solvency::aggregate_from_solvency`, whose closure is written
another way at the release. Four rows (`plan_live_close_full`, `plan_live_close`,
`live_close_liability`, `plan_terminal_collect_vnext`) reach the extraction of the release text
through equalities checked by the kernel. Six rows (`plan_live_decrease`,
`aggregate_from_solvency` and the four live-liability candidates) take from the earlier text
only the type of that closure, whose generated declaration is the same text as the one
generated from the release (`NOTES.md`, section 4, item 23). Statements of `NOTES.md` and
`THEOREMS.md` proven at an earlier commit name it.

Each extraction is reproduced from the program's source with these tools: Charon with
`--preset=aeneas`, one translation per function or group of functions (`--start-from`), then
Aeneas with the Lean backend. The commands of each extraction are kept with it. What differs
from one extraction to another:

- one Charon option, `--inline-anon-consts`, for the Mimir price normalisation, and the Cargo
  feature `solana` for the four conversions to `ProgramError` (`NOTES.md`, section 2; section 5,
  item 83);
- the copies of the source with one construct written another way, which the translators accept
  (`NOTES.md`, section 4, items 6, 7, 9 to 14, 17, 19 to 21);
- the post-processing of the generated Lean (`NOTES.md`, section 2): a qualified name, renamed
  parameters and `FnOnce` implementations, one `Bool` annotation, decoders re-indented with their
  tokens unchanged, one field removed from a generated `Iterator` instance (section 4, item 15),
  and the calls of Rust `core` functions sent to the shared models of section 5.

## 4. Lean, Mathlib and the axioms

- Lean v4.36.0 (`lean-toolchain`) and its kernel.
- Mathlib at the revision pinned in `lake-manifest.json`.
- The Aeneas Lean library of the release above.
- The axioms `propext`, `Classical.choice` and `Quot.sound`. The axiom check, `scripts/axioms.sh`,
  prints `#print axioms` for every theorem of the module lists, refuses any other axiom, and
  compares the theorems reported with `scripts/expected/theorems.txt`.
  <!-- cited-theorems-count -->
  The cited theorems of the census, which live with the extraction, were read the same way (524
  theorems in 232 modules, on 2026-12-01): the only axioms reached are the same three.
- `decide` is used on finite tables in some files, checked by the kernel; `native_decide` is not
  used (`scripts/scan.py` refuses it).

## 5. The shared models of Rust `core`

Aeneas does not translate Rust's `core` library. The extractions call 77 distinct `core`
functions that the Aeneas library does not define, or does not define on a mutable borrow.
`Shared/RustCore/` holds one model for 75 of them, and `Shared/RustCore/IterMut.lean` holds four
more for iteration over mutable borrows: the `Iterator` record of an iterator of mutable borrows,
`enumerate`, the `next` of `Enumerate` and the `all` of `IterMut`. Each model has a theorem that
gives its whole answer for every input: the value it returns and, for an iterator, the iterator
it returns. `slice::Iter::rposition` is stated with the slice iterator's own `next` and
`next_back`, the instances the extraction passes. The model of `all` on `IterMut` gives each
element to the closure by value; a closure that writes through the borrow it receives is not
modelled, and no engine function of the census calls `all` on an `IterMut`.

The models are compared with the Rust standard library: 16,485 calls in
`tests/rustcore/vectors.tsv`, 12,351 in `tests/rustcore/vectors_adt.tsv` and 4,394 in
`tests/rustcore/vectors_itermut.tsv`, produced by `rustc` 1.98.0 from the generators in
`tests/rustcore/` and compared by `scripts/check.sh`; no call differs. The proofs rely on each
characterisation stating the documented Rust behaviour, which the vectors test, and on Aeneas
calling the `core` function its name says.
The integer conversion models (`TryFrom`) give the value on success and that the conversion
fails; the error value of the standard library the vectors are produced with, which says which
bound was passed, is not rendered, in the models or in the vectors, and the engine at 5b65de6c
discards it at each of its 49 integer `try_from` calls outside test code (`NOTES.md`, section 3).

Each extraction holds its own copy of each of the 75 functions it calls, and that copy is proven
equal to the shared model with the extraction (`NOTES.md`, section 3, gives the number of copies
per function); the extraction of 5b65de6c calls the four models of `IterMut.lean` by name. Two
`core` functions have no model and stay opaque wherever they occur; no statement uses them. The
rows of the column "Proven, on shared models of Rust `core`" rest on these models.

## 6. Hand-written parts

- The specifications (`Spec/`, `ColadaEngine/Spec/`) are written by hand from the Rust and its
  documentation comments; the theorems prove the code equal to them, and `Props/` and `Headline/`
  prove what the specifications state.
- The statements (`Interface/`, `Headline/`) are written by hand. The column of each census row is
  decided from the printed statement of its cited theorem: its premises, and the declarations
  without a translated body or with a body written by hand in its chain. `scripts/coverage.py`
  checks that `COVERAGE.md` and the table of `README.md` are generated from
  `coverage/census.tsv`; it does not read the theorems.
- Pieces of Rust that Aeneas did not translate faithfully were written by hand. At 5b65de6c the
  only hand-written engine bodies used by a census row are the two `validate_intrinsic`
  validators, in the extractions that do not translate them. Each is proven equal to the extracted
  validator, and the rows that use them rest on that equality (`NOTES.md`, section 4, item 8).
- The choices made in the `Interface/` statements (readings of the account types, encoders kept
  opaque, premises on callees) are listed in `NOTES.md`, section 5.
- Lean module descriptions that cite this file for the hand model of the `U256` limb loops, or for
  the copies of the source with rewritten loops ("scratch forms"), refer to `NOTES.md`, section 4,
  items 6 and 17.

## 7. Differential tests

The differential tests of this repository are the comparisons of the shared models of Rust `core`
with the Rust standard library (section 5). The engine's own tests are in the program repository.

## 8. Out of scope

- The wrapper and matcher programs, account decoding by the programs, signer checks and CPI.
- The SBF compilation (rustc, LLVM) and the Solana runtime.
- Charon and Aeneas themselves (section 3).

`NOTES.md`, section "What is not covered", gives every other limit. The crate `colada-shared` is
covered by `NOTES.md`, section 6.
