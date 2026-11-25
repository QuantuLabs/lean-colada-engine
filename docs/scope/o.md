# Scope O: coverage of the Rust by the Lean

This scope adds no Lean. It adds `scripts/coverage.sh`, which lists every item of the seven Rust files and the Lean specification that cites it, and writes `docs/COVERAGE.md`.

| Rust | Lean | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| every item of `src/{math,funding,margin,solvency,discovery}.rs`, `percolator/src/{colada,i128}.rs` outside a `#[cfg]` that is false in the production build | the specification whose docstring cites `file.rs:line` (or opens with the item's name) | none (a tool, not a proof) | `docs/COVERAGE.md` | none |

## How an item is found
- Rust: functions (free, methods, trait methods, trait-impl methods with the trait), constants, statics, structs and each named field, enums and each variant, type aliases (associated `type Output` included), traits, `macro_rules!`, and the anonymous `const _` assertion. Comments, strings and char literals are stripped before braces are counted. A `#[cfg(..)]` is evaluated with `test`, `kani` and every feature off; `#[cfg(not(kani))]` items are kept, `#[cfg(kani)]` and `#[cfg(any(test, feature = "test", kani))]` items are not.
- Lean: `def`, `abbrev`, `structure`, `inductive`, `instance`, `class`; the docstring directly above, plus a `/-! … -/` section header with single-line citations directly above that docstring. Theorems never count as a specification (one exception: the `const _` compile-time assertion may be covered by a theorem).
- Matching: a citation `file.rs:N` covers the item whose doc-comment/attribute header or signature line is within 3 lines of `N`. When the docstring names the item in backticks, a match up to 25 lines away is accepted and reported as a stale citation. A citation inside an item's body is a sub-computation (`(part)`), counted only when the docstring names the item. A docstring with no citation covers the items whose names it opens with (`(name)`), when the name is unique or qualified. Fields and variants are also covered by a member of the same name (case and `_` ignored) in the Lean structure or inductive citing their owner. A citation of a `#[derive(..)]` line by a docstring about a derived impl does not cover the struct.
- `limb`: a declaration in a `Limbs` file also cites the item. `thms`: theorems whose text names the Lean declaration (qualified, or bare inside its namespace or under `open`).

## Open
- Fields renamed in Lean are reported missing: `funding.rs:17` `FundingIndexStep` is specified as `Funding.IndexStep` with fields `index`, `rate`, `carry`, `lastSlot`; the script cannot pair them.
- A Lean value that models a trait impl without naming the method is not paired with it: `Types.lean` `NoOpMatcher` models `colada.rs:636` `NoOpMatcher::execute_match`.
- Bare-name matching of theorem counts can overcount short names (`new`, `get`) when two namespaces are both open.

## Axioms
None: no Lean in this scope.

## Differences found between the Rust and the Lean citations
See `docs/COVERAGE.md` § Stale line citations (18 citations off by 4 to 19 lines, mostly `Percolator/Types.lean` at −9/−10 and `Spec/Secure.lean` at −4/−7; `Secure.breakerAllowsOpenSides` cites `math.rs:629`, which is `secure_breaker_allows_open`) and § Duplicate specifications (43 Rust functions specified by two or three separate Lean definitions, chiefly `Percolator.*` versus `Percolator.Local.*` copies).
