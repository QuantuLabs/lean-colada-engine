# Scope KI: the Kani restatements on the integrated model

The eight restatement scopes (P, P2, Q, Q2, Q3, R, R2, R3) were written on the model branches
before the integration commit f73a75c. This scope brings their 27 files onto `main`'s integrated
model, imports them from `ColadaEngine.lean`, and collects the 147 harnesses into one table,
`docs/KANI_PERCOLATOR.md`. No theorem statement was changed; no proof needed repair.

| Rust functions (colada.rs) | Lean specification (model file) | Theorems | Status | Kani harnesses it settles |
|---|---|---|---|---|
| warmup vesting, slope (`withdrawable_pnl`, `update_warmup_slope`) | `Warmup.lean` (`KeeperLocal` copies) | `Kani/Part1b.lean` (12) | proven | 4, 5, 11 (half), 13, 14, 21, 27 |
| equity, deposit, withdraw, insurance top-up, crank gates | `Utilities.lean`, `Trading.lean`, `Vault.lean` | `Kani/Part1a.lean` (6), `Part1c.lean` (42), `Part1d.lean` (16), `Part1f.lean` (28) | proven | 6–10, 12, 16, 20, 22–24, 26, 32–41, 48, 49 |
| `close_account`, `RiskEngine::new` | `Accounts.lean`, `Fees.lean` | `Kani/Part1e.lean` (3) | proven | 46 (half), 47 |
| `settle_maintenance_fee`, `charge_maintenance_fee` | `Fees.lean` | `Kani/Part1P2.lean` (16) | proven under kept hypotheses | 42, 43 (related, see table) |
| maintenance equity at the oracle | `Trading.lean` | `Kani/Part1P2b.lean` (6) | proven | 38 |
| funding `touch_account` snapshot | `Utilities.lean` | `Kani/Part1P2c.lean` (2) | proven | 18 |
| `settle_warmup_to_capital`, `deposit` (`valid_state` clause) | `Trading.lean`, `Vault.lean` | `Kani/Part1P2d.lean` (19) | proven | 28, 31 |
| `execute_trade` gates, `close_account`, `withdraw`, GC per-slot, crank | `Accounts.lean`, `Vault.lean`, `Trading.lean`, `Crank.lean` | `Kani/Part2.lean` (41), `Part2Q2.lean` (18), `Part2Q2b.lean` (34) | proven / partly | 50–55, 62, 69–75, 85, 92, 93 |
| `canonical_inv` through new, add, withdraw commit, warmup, GC | `Accounts.lean`, `Vault.lean`, `Trading.lean` | `Kani/Part2Q3.lean` (10), `Part2Q3b.lean` (28), `Part2Q3c.lean` (7), `Part2Q3d.lean` (4) | proven / partly | 76–78, 83 (related), 84, 87, 88, 90, 91 |
| haircut, aggregates, `set_pnl`/`set_capital`, force close, `new` | `Aggregates.lean`, `Accounts.lean` | `Kani/Part3.lean` (26) | proven | 103, 104, 107 (related), 130–135, 141–144 |
| matcher trust boundary of `execute_trade` | `Trading.lean` | `Kani/Part3b.lean` (6) | proven | 101, 112–116 |
| funding `touch_account`, `accrue_funding` | `Funding.lean` (`KeeperLocal` copies) | `Kani/Part3c.lean` (12) | proven | 109, 137, 140 |
| mark and loss settlement, warmup | `Utilities.lean`, `Trading.lean` | `Kani/Part3d.lean` (30), `Part3e.lean` (17) | proven | 105, 106, 110, 136, 139 |
| trade commit, other LPs untouched, flat withdrawal | `Trading.lean`, `Vault.lean` | `Kani/Part3R2.lean` (5), `Part3R2b.lean` (23), `Part3R2c.lean` (13) | proven / restated | 99, 100, 102, 108 |
| mark overflow, recompute aggregates, fee settle, `touch_account_full` | `Aggregates.lean`, `Trading.lean` | `Kani/Part3R3.lean` (20), `Part3R3b.lean` (28) | proven / partly | 123, 124, 125 (related), 126, 134, 138 |

## Carried over

All 27 files, 472 theorems. Adaptations, names only:
- `Kani/Part1b.lean`, `Kani/Part2Q2b.lean`, `Kani/Part3c.lean`: `Local` → `KeeperLocal` (they are
  about the wt/h copies in `Warmup.lean`, `Crank.lean`, `Funding.lean`, renamed by f73a75c). The
  bridge theorems `local_set_pnl_eq`, `local_setAcct_eq`, `local_acct_eq`, `local_is_used_eq`
  (`Part3c`) still prove the copies equal to the wt/g definitions by `rfl`.
- Every other file built unchanged; wt/i's copies keep the namespace `Local`.
- The hypothesis docstrings of four theorems (`fee_credits_never_inflate`,
  `settle_maintenance_deducts_exactly`, `settle_maintenance_fee_no_mint`, and the `hfit` paragraph
  above `sum_eq_zero_of_count_zero` in `Part3.lean`) were reworded to state where each precondition comes from; the statements are unchanged.

Not carried: none.

## Open

The 41 harnesses marked `open` in `docs/KANI_PERCOLATOR.md`, with the statements tried in the
scope files. Packaging notes in the eight scopes that said two model parts could not be imported
together are obsolete since f73a75c and were updated; the combined proofs they waited for (79–81
with `SlabInv`, 111/118/119 with the crank model) were not attempted in this scope.

## Axioms

`#print axioms` on every theorem of `ColadaEngine/Percolator/Kani/` (472, one scratch file under the
lane TMPDIR importing all 27 modules): 80 depend on no axiom, 145 on `[propext]`, 1 on
`[Quot.sound]`, 177 on `[propext, Quot.sound]`, 59 on `[propext, Classical.choice, Quot.sound]`.
No `sorryAx`, no `Lean.ofReduceBool`, no `bv_decide`, no `native_decide`, no custom axiom.

## Differences found between the Rust and the earlier draft or the Kani statements

None new in this scope (it restates no harness itself). The differences each restating scope found
are in its own file, and the harness-level ones are summarised in the Note column of
`docs/KANI_PERCOLATOR.md` (harnesses 9, 39, 57, 99: expected values that fit only the bounded
inputs; 3, 35, 116: true by construction or for a trivial reason; 23, 42, 125: wording that holds
only in the harness's own setting).
