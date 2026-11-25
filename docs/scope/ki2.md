# Scope KI2: the third round of Kani restatements on the integrated model

The seven restatement scopes of round three (P3, Q4, Q5, Q6, Q7, R4, R5) were written on the model
branches before the integration commit f73a75c. This scope brings their 20 files onto `main`,
imports them from `ColadaEngine.lean`, and updates the table `docs/KANI_PERCOLATOR.md`. No theorem
statement was changed; no proof needed repair.

| Rust functions (colada.rs) | Lean specification (model file) | Theorems | Status | Kani harnesses it settles |
|---|---|---|---|---|
| `close_account` success path | `Fees.lean` | `Kani/Part1P3.lean` (2) | proven | 46 (success half) |
| `accrue_funding`, `keeper_crank` (GC budget, `advanced`, caller settle, clock fields) | `Funding.lean`, `Crank.lean` (`KeeperLocal`) | `Kani/Part1P3b.lean` (17), `Part1P3f.lean` (32), `Part1P3g.lean` (31) | proven / restated | 19, 44, 45 |
| `execute_trade` frame, `withdraw` conservation and warmup refusal | `Trading.lean`, `Vault.lean` | `Kani/Part1P3c.lean` (25), `Part1P3d.lean` (20), `Part1P3e.lean` (20) | proven | 2, 11, 25 |
| keeper-crank fee charge, `liquidate_at_oracle` conservation, liquidation fee | `Crank.lean`, `Liquidation.lean` | `Kani/Part2Q4.lean` (11) | partly | 56, 59, 60, 61 |
| `liquidate_at_oracle` (N1, safety, dust), `keeper_crank` cursor and sweep stamp | `Liquidation.lean`, `Warmup.lean`, `Crank.lean` | `Kani/Part2Q5.lean` (87), `Part2Q5b.lean` (15) | proven / partly | 63, 64, 65, 66, 68, 72 |
| `add_account`, `garbage_collect_dust`, `settle_warmup_to_capital`, `deposit` | `Accounts.lean`, `Fees.lean`, `Trading.lean`, `Vault.lean` | `Kani/Part2Q6.lean` (7), `Part2Q6b.lean` (5), `Part2Q6c.lean` (10), `Part2Q6d.lean` (8), `Part2Q6e.lean` (14) | proven / restated / partly | 82, 84, 87, 88, 90 |
| `execute_trade` funding settlement, `close_account` slot, `keeper_crank` `last_crank_slot` | `Trading.lean`, `Fees.lean`, `Crank.lean` | `Kani/Part2Q7.lean` (32), `Part2Q7b.lean` (25), `Part2Q7c.lean` (29) | partly | 92, 96, 97 |
| `set_pnl` (`pnl_pos_tot` bookkeeping) | `Utilities.lean` | `Kani/Part3R4.lean` (5) | proven (building blocks) | 117 (related) |
| `execute_trade` fee credits | `Trading.lean` | `Kani/Part3R5.lean` (34) | partly | 125 (related), 126 |

Counts are theorems per file (`#print axioms` run, below).

## Carried over

All 20 files, 429 theorems. Adaptations, names only:
- `Kani/Part1P3b.lean`, `Part1P3f.lean`, `Part1P3g.lean`, `Part2Q4.lean`, `Part2Q5.lean`,
  `Part2Q5b.lean`, `Part2Q7c.lean`: `Local` → `KeeperLocal` (they are about the wt/h copies in
  `Warmup.lean`, `Crank.lean`, `Funding.lean`, `Liquidation.lean`, renamed by f73a75c).
- Every other file built unchanged.
- Docstrings reworded (statements unchanged): module headers of `Part2Q4.lean` and `Part2Q6b.lean`
  (import notes made obsolete by the integration); `Part2Q6c.lean` header and
  `settle_warmup_to_capital_tot`; `accrue_index_moves` (`Part1P3b.lean`);
  `set_pnl_pnl_pos_tot_exact`, `set_pnl_same_drops_total`, `set_pnl_pair_inside` (`Part3R4.lean`);
  `execute_trade_fee_credits_up` (`Part3R5.lean`) — to the status wording of
  `docs/KANI_PERCOLATOR.md` and to say where each hypothesis comes from.
- The seven scope files: packaging notes (files not imported, import clashes, "blocked by
  integration") updated, and statuses reworded to the wording of `docs/KANI_PERCOLATOR.md`.

Not carried: none.

## Table

`docs/KANI_PERCOLATOR.md` after this scope: 147 harnesses — 77 proven for every value, 11 proven
under a stated hypothesis, 28 partly proven, 6 restated, 25 open (before: 68, 10, 24, 4, 41).
Rows changed: 2, 11, 19, 25, 44, 45, 46, 56, 59, 60, 61, 63, 64, 65, 66, 68, 72, 82, 84, 87, 88,
90, 92, 96, 97, 117, 121, 125, 126. Every cited theorem name was checked by `grep` in
`ColadaEngine/`.

## Open

The 25 harnesses marked `open` in `docs/KANI_PERCOLATOR.md`, with the statements tried in the
seven scope files. Not attempted here: the combined proofs that the integration now makes
importable together (extended `check_conservation` after a liquidation, `AggregatesExact` through
`liquidate_at_oracle` and `keeper_crank`, `CanonInv` after `deposit`).

## Axioms

`#print axioms` on every theorem of the 20 files (429; one scratch file under the lane TMPDIR
importing all 20 modules, `Lean.collectAxioms` over each module's constants): 138 depend on no
axiom, 124 on `[propext]`, 3 on `[Quot.sound]`, 98 on `[propext, Quot.sound]`, 66 on
`[propext, Classical.choice, Quot.sound]`. No `sorryAx`, no `Lean.ofReduceBool`, no `bv_decide`,
no `native_decide`, no custom axiom.

## Differences found between the Rust and the earlier draft or the Kani statements

None new in this scope (it restates no harness itself). The harness-level differences are in each
scope file's own section and in the Note column of `docs/KANI_PERCOLATOR.md` (19, 87: expected
values that hold only within the harness's bounds; 44, 45, 65: instance facts about one concrete
engine, not restated; 121: two of its three trades never reach its assertion).
