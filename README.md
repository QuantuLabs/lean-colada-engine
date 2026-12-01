# Lean Colada Engine

Machine-checked proofs, in Lean 4, of the Rust engine of Colada: the crate `colada-engine`, which
holds the arithmetic and the accounting of the exchange (margin, PnL, funding, exposure limits,
quotes, liquidation, solvency, oracle evidence and the account encodings).

<!-- census:begin -->
**543 of 543 functions proven on every input.** 3,229 theorems in 501 modules, no `sorry`,
no axiom beyond the three standard ones of Lean.

| Column | Functions |
|---|---:|
| Proven | 248 |
| Proven, on shared models of Rust `core` | 295 |
| For a stated domain | 0 |
| Under a stated hypothesis | 0 |
| On a hand-written model | 0 |
| One direction | 0 |
| On a rewritten form | 0 |
| Not proven | 0 |
| **Total** | **543** |
<!-- census:end -->

The table counts every function of the crate at the release commit 5b65de6c (engine tree 35112c97):
every `fn` with a body outside test code. [`COVERAGE.md`](COVERAGE.md) gives the table by Rust
module and one row per function, with the full name of the theorem that proves it. Those theorems
are checked with the extraction of the Rust, which is kept with the Rust source; this repository
holds the specifications and the statements they prove ([`TRUST.md`](TRUST.md), sections 1 and 2).

## How it is proven

The Rust source is translated to Lean by [Charon](https://aeneasverif.github.io/charon) and
[Aeneas](https://aeneasverif.github.io/), a verification toolchain for Rust whose translation is
formalized and published (references below). For each function, a specification is written in
plain Lean, and a theorem proves that the translated function equals it on every input: the value
it returns, the inputs it refuses with the error of each, and what it gives back through its
mutable borrows. Properties of the rules themselves are then proven on the specifications, such
as the funding index step: a successful step over `k` slots grows `index · 9000 + carry` by exactly
`rate · k` and keeps the carry strictly between -9000 and 9000
(`Headline.Funding.index_step_conserves`). [`THEOREMS.md`](THEOREMS.md) lists the headline
theorems.

Every proof is checked by the kernel of [Lean 4](https://lean-lang.org). `scripts/check.sh`
rebuilds the repository from a fresh clone and refuses `sorry`, `admit`, a declared axiom,
`native_decide`, and any theorem that depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`.

## Reading the table

- Proven: one theorem about the function's own extracted definition, named in the row, gives for
  every input the value returned on success, the inputs refused with the error of each, and what a
  refused call returns, its mutable borrows included. It takes no premise on the answer of another
  function: a callee or an encoder is read through its own proven statement, and a declaration
  without a translated body counts as such a premise. No body written by hand is in its chain
  unless the chain composes its proven equality to the translated body. Its hypotheses hold for at
  least one input, shown by a witness. A row whose note names a domain (a length, a bound) holds
  on that domain, and the callers in the engine are proven to respect it.
- Proven, on shared models of Rust `core`: the same, for a function that calls Rust's `core`
  library. Each `core` function used has one Lean model (`Shared/RustCore/`), characterised by a
  theorem for every input and checked against the Rust standard library on the vectors of
  `tests/rustcore/`.
- For a stated domain: the theorem holds on a domain (a length, a bound) named with the row.
- Under a stated hypothesis: the theorem takes the answer of another function as a premise.
- On a hand-written model: a body written by hand stands for an engine function in the chain.
- One direction: the theorem gives what an accepted call returns; the inputs a call refuses, or
  what a refused call returns, are named with the row as left to state.
- On a rewritten form: the theorem is about a form of the source that the program does not hold.
- Not proven: no theorem about the function.

A row outside the two proven columns is listed in `COVERAGE.md` with what its theorem leaves to
state.

## Scope

The proofs cover the engine crate. The wrapper and matcher programs (account checks, signers,
CPI), the compilation to SBF and the Solana runtime are outside this repository. `TRUST.md` lists
what the proofs rely on: the Lean kernel, Mathlib, the translation by Charon and Aeneas, and the
models of Rust `core`. [`NOTES.md`](NOTES.md) holds the statements and limits outside the census.
[`CONTRIBUTING.md`](CONTRIBUTING.md) says how a change is made.

## The sources

The census is of the release commit 5b65de6c of the Colada program repository (engine tree
35112c97, directory `programs/engine`, crate `colada-engine`). The directory `Shared/` holds the
same layers for three functions of the crate `colada-shared` and one helper (directory
`programs/shared`), extracted at the program candidate edba36ea
(`edba36ea65316b7f8f934ab976bb977a4e824379`), whose `programs/shared/src` is the same git tree as
at 5b65de6c: `NOTES.md`, section "colada-shared". Some properties in `NOTES.md` were proven at
earlier sources of the engine; each section there names its commit.

The Lean code extracted from the Rust, and the proofs that it satisfies each `Refines` structure,
are kept next to the Rust source they come from, outside this repository. This repository builds
without them. `scripts/link-aeneas.sh` links the Aeneas Lean library that the extraction and this
repository both use; `TRUST.md`, section 3, gives how an extraction is reproduced with Charon and
Aeneas (release `nightly-2026.11.25-fb44cb4`) from the program's source.

## How to check

Requirements: elan (it installs the Lean v4.36.0 of `lean-toolchain`), zsh, Python 3, `shasum`,
and the Lean backend of the Aeneas release `nightly-2026.11.25-fb44cb4` (directory
`backends/lean` of the release; below, `AENEAS` is the directory of the release).

```
scripts/link-aeneas.sh "$AENEAS/backends/lean"
lake exe cache get
scripts/check.sh
```

`scripts/link-aeneas.sh` refuses a directory whose sources do not have the digest of that release.
`scripts/check.sh` needs `modules.txt` and `modules/shared.txt` (missing or empty, it stops), and
does, in order:

1. `scripts/coverage.py --check`: refuses a `COVERAGE.md`, or a census block of this README, that
   differs from what the script generates from `coverage/census.tsv`.
2. The three vector files of `tests/rustcore` must have the digests pinned in
   `scripts/expected/vectors.sha256`.
3. `scripts/scan.py`, a lexical scan: reads every Lean file of the repository and the three runners
   `tests/rustcore/Compare*.lean` with comments and strings left out (the terms of an interpolated
   string kept), and refuses `sorry`, `admit`, an `axiom` declaration, `native_decide`, `unsafe`,
   `implemented_by`, `extern` (inside any attribute list), an option that skips the kernel, an
   import from outside the roots of this repository, Aeneas, Mathlib and Lean's own libraries, a
   Lean file that is in no list and is not a runner, a module listed twice, and lists that differ
   from `scripts/expected/modules.txt` entry by entry, in order. The scan reads text; the check at
   the level of the kernel is step 7, where a `sorry` or a declared axiom appears in the axioms a
   theorem depends on.
4. `scripts/lint.sh`: the file conventions (header, module description, scoped options, lines of at
   most 100 characters, the constructs not used, `fun` and `<|`).
5. Builds the modules of `modules.txt`, then of `modules/shared.txt`, one Lake target invocation at
   a time; a build message "declaration uses 'sorry'" fails the check.
6. Runs the comparisons of `tests/rustcore`: each shared model of Rust `core` is evaluated on the
   committed vectors produced by the Rust standard library (`rustc` 1.98.0; the commands that
   reproduce them byte for byte are in the header of each generator `tests/rustcore/gen*.rs`).
   Each runner prints every line that differs and
   fails at the end when a line differs, names a function it has no model for, or when the file
   has no line.
7. `scripts/axioms.sh`, the axiom check: prints `#print axioms` for every theorem of the lists,
   refuses any axiom other than `propext`, `Classical.choice` and `Quot.sound`, and compares the
   theorems reported with `scripts/expected/theorems.txt`, so that a theorem removed or renamed is
   refused; a listing that does not cover exactly the selected modules, or a failed step, stops
   it.

`scripts/check.sh shared` narrows the build targets and the axiom listing to `modules/shared.txt`
(Lake builds their imports as well); the census, vector, scan and lint steps are the common ones,
the scan reading `Shared/` and the runners. `scripts/check.sh --no-build` runs steps 1 to 4 only.

`scripts/selftest.sh` shows that the check is not vacuous: in a temporary copy of the repository,
it plants a `sorry`, then an `axiom`, removes a module from a list, removes a theorem from
`scripts/expected/theorems.txt`, empties a vector file and changes one vector, and requires the
check to fail on each with the refusal it names (the scan, the vector digests, the axiom listing of
two modules, the runner `CompareIterMut`), after the unchanged copy passed the same steps. It
builds nothing: it needs `Shared.RustCore` built once (`scripts/check.sh shared`), and runs Lean
through `$LAKE` (default: `lake` in this directory).

The check covers the Lean of this repository: the specifications, their properties, the
`Interface/` statements and the headline theorems, which take the `Refines` statements as
hypotheses. That the extracted Lean satisfies the `Refines` statements, and the census, are checked
with the extraction (`TRUST.md`, section 2).

## Layout

| Path | Contents |
|---|---|
| `Spec/`, `ColadaEngine/Spec/` | Specifications, in plain Lean. |
| `Props/`, `ColadaEngine/Proofs/` | Properties proven on the specifications. |
| `Interface/` | `Model` (extracted signatures), readings, `Refines` (what each returns). |
| `Headline/` | Headline theorems; those about an extracted call take `Refines m` as a premise. |
| `Shared/` | `colada-shared`; `Shared/RustCore/`: the shared models of Rust `core`. |
| `tests/rustcore/` | Rust standard library vectors, their generators, the Lean comparisons. |
| `coverage/` | `census.tsv`: the census, one row per function. |
| `scripts/` | Check, scan, lint, axiom check, coverage generator, Aeneas link. |
| `modules.txt`, `modules/` | The module lists the check builds. |

## References

- Son Ho and Jonathan Protzenko, [Aeneas: Rust Verification by Functional
  Translation](https://dl.acm.org/doi/abs/10.1145/3547647), ICFP 2022.
- Son Ho, Aymeric Fromherz and Jonathan Protzenko, [Sound Borrow-Checking for Rust via Symbolic
  Semantics](https://dl.acm.org/doi/10.1145/3674640), ICFP 2024.
- [Mathlib](https://github.com/leanprover-community/mathlib4), the mathematical library of Lean 4,
  used by the proofs.
- Related work on Solana in Lean: [lean-svm](https://github.com/aeyakovenko/lean-svm) and
  [Solanalib](https://github.com/solana-foundation/leanprover-solanalib).

## License

Apache License 2.0: see `LICENSE` and `NOTICE`.
