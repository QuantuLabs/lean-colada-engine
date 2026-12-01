# Contributing

## Which layer to edit

| Change | Where |
|---|---|
| The rule a Rust function follows, in plain Lean | `Spec/` (`Shared/Spec/` for `colada-shared`) |
| A property of a rule | `Props/` |
| What an extracted function returns, stated for every model | `Interface/` |
| A result a reader will cite | `Headline/` |
| A model of a Rust `core` function | `Shared/RustCore/`, with its vectors in `tests/rustcore/` |
| The census | `coverage/census.tsv` |

`ColadaEngine/` holds specifications and proofs reused unchanged from an earlier state of the
repository. The proofs that the extracted code satisfies an `Interface/` statement are kept with
the extraction (`TRUST.md`, section 1), and a census row cites a theorem proven there.

## Names and statements

Existing declaration names and statements are never changed: the proofs kept with the extraction
import them by name. A stronger or more general result is a new declaration; a statement that
must grow is a new structure, or a new file, beside the old one.

## Witnesses

A headline theorem that carries hypotheses on its inputs comes with a named witness theorem showing
that the hypotheses hold for a concrete input, closed by evaluation. A specification comes with a
negative control: a theorem showing that it rejects a wrong value.

## File conventions

Every `.lean` file opens with the copyright, license and authors block, then its imports, then a
module description `/-! # Title … -/` that says what the file states, the Rust file and function
it follows (path under `programs/engine/src` and the program commit), and what it does not
establish. Every definition has a docstring naming the Rust item it stands for; a theorem a reader
will cite has one too. Prose is impersonal and declarative. Options are scoped to a declaration
(`set_option … in`). Lines are at most 100 characters. `sh scripts/lint.sh` checks these rules and
the constructs that are not used; its header lists them.

## Module lists and expected inventories

- A new module is added to `modules.txt`, or to `modules/shared.txt` for `Shared/`, in import
  order; `scripts/check.sh` builds the lists one module at a time.
- `scripts/expected/modules.txt` holds one line `<list file> <module>` per listed module;
  `scripts/scan.py` refuses lists that differ from it.
- `scripts/expected/theorems.txt` holds one line `<module> <theorem>` per theorem;
  `python3 scripts/axlist.py names <module>…` prints these lines for the given modules. The axiom
  check refuses a theorem missing from the file and a line with no theorem.

## The census

One row of `coverage/census.tsv` per function of the crate: its file and line, its name, its
column, whether its `core` models are compared with the Rust vectors, the full name of the cited
theorem, the file of that theorem, and a note. After editing it,
`python3 scripts/coverage.py --write` regenerates `COVERAGE.md` and the table of `README.md`;
`README.md`, "Reading the table", defines the columns.

## Checking a change

`scripts/check.sh` (or `scripts/check.sh shared`) runs the census check, the builds, the
comparisons with the Rust vectors, the source scan, the lint and the axiom check: `README.md`,
"How to check". When the inputs of a generator of `tests/rustcore/` change, the vectors are
regenerated with the command in the generator's header.

## Commits

One logical change per commit. The message names the file or area (`Census:`, `README:`,
`TRUST:`, `NOTES.md:`) and says what the files now state, in neutral words.
