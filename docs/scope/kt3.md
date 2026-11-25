# Scope KT3: the Kani table after the FM, FN, FO, FQ, FR, FS and FT merges

No Lean file changes. `docs/KANI_PERCOLATOR.md` rows are updated from the merged lanes'
results and from the statements of the cited theorems, each name checked with
`grep -rnE "theorem ([A-Za-z0-9_]+\.)?<name>\b" ColadaEngine/` (every name in the table: 0 missing).
Status rule as stated at the top of the table: a theorem over a concrete fixture or at
`MAX_ACCOUNTS = 4` is `within the harness's bounds`, even when its symbolic inputs are covered
for every value (rows 89, 96, 122).

| Rust function (file:line) | Lean specification | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| `touch_account_full` (colada.rs:2604) | `Local.touch_account_full` | `FM.touch_account_full_only_canon`, `FS.touch_account_full_canon` | proven for every value (harness setting: one used account, no reserve) | 138 |
| `liquidate_at_oracle` (colada.rs:2242) | `liquidate_at_oracle` | `FR.liquidate_canon`, `FR.liqHyp_bounds`, `FR.lp_abs_le_oi`, `FS.touch_for_liquidation_canon`, `FM.liquidation_fee_canon`; fixture `KaniFM.kani86_harness` | proven under `LiqHyp` | 86; `CanonInv` part of 59, 60, 66, 67 (their `check_conservation` clauses stay bounded) |
| `keeper_crank` (colada.rs:1700) | `keeper_crank` | `KaniFM.kani89_keeper_crank_preserves_inv`, `KaniFM.kani97_crank_with_funding_preserves_inv`, `KaniFM.kani56_crank_charges_elapsed_slots`; general `FQ.keeper_crank_canon_steps`, `FQ.keeper_crank_canon`, `KaniFM.kani56_whole_crank` | within the harness's bounds (general parts under a stated hypothesis) | 89, 97, 56 |
| `deposit` → `keeper_crank` → `withdraw` | as named | `KaniFM.kani95_sequence_deposit_crank_withdraw` | within the harness's bounds | 95 |
| `execute_trade` (colada.rs:2978) | `execute_trade` | `TradeCanon.execute_trade_canon`, `TradeInv.execute_trade_slab`, `TradeInv.execute_trade_conserved`; harness theorems `FN.kani79_inv_positions`, `FN.kani96`, `FN.kani122_inv`, `FN.kani117_all`, `FO.harness80`, `FO.harness81`, `kani125_harness`, `kani126_harness` | 80, 81 under a stated hypothesis; 96, 122, 125, 126 within bounds; 79, 117 partly | 79, 80, 81, 96, 117, 122, 125, 126 |
| sequences with a trade and a crank | as named | `FN.kani94`, `FN.kani118_grid`, `FN.kani119_steps34_grid`, `kani145_*`, `kani146_prefix`, `kani147_prefix`, `mark_loss_conserved`, `warmup_withdraw_topup_conserved` | 94 within bounds; 118, 119, 145, 146, 147 partly | 94, 118, 119, 145, 146, 147 |
| `withdraw` (colada.rs:2747) with a position | `withdraw` | `FS.withdraw_canon` | under `PnlPosRoom`, `ReserveOk` (row 83's status unchanged: its harness account is flat) | 83 (note) |
| `touch_account` (2523), `settle_mark_to_oracle` (2539) | `Local.touch_account`, `Local.settle_mark_to_oracle` | `FS.touch_account_canon`, `FS.settle_mark_canon` | under `PnlPosRoom` and `PnlOk` (status unchanged) | 137, 136 (note) |

## Rows changed (old → new)

| # | old | new | main theorem |
|---|---|---|---|
| 56 | partly proven | within the harness's bounds | `kani56_crank_charges_elapsed_slots`; general `kani56_whole_crank` |
| 59, 60, 66, 67 | within bounds | within bounds (note: `CanonInv` under `LiqHyp`) | `liquidate_canon` |
| 79 | partly proven | partly proven (updated) | `kani79_inv_positions`, `kani79_ok_grid` |
| 80 | partly proven | under a stated hypothesis | `harness80` |
| 81 | partly proven | under a stated hypothesis | `harness81` |
| 83 | every value | every value (note: position case) | `withdraw_canon` |
| 86 | open | under a stated hypothesis | `liquidate_canon` |
| 89 | open | within the harness's bounds | `kani89_keeper_crank_preserves_inv`; general `keeper_crank_canon_steps` |
| 94 | open | within the harness's bounds | `kani94` |
| 95 | open | within the harness's bounds | `kani95_sequence_deposit_crank_withdraw` |
| 96 | partly proven | within the harness's bounds | `kani96`, `kani96_inv` |
| 97 | partly proven | within the harness's bounds | `kani97_crank_with_funding_preserves_inv` |
| 117 | open | partly proven | `kani117_all`, `kani117_ok_grid` |
| 118 | open | partly proven | `kani118_grid` |
| 119 | partly proven | partly proven (updated) | `kani119_steps34_grid` |
| 122 | partly proven | within the harness's bounds | `kani122_inv` |
| 125 | partly proven | within the harness's bounds | `kani125_harness` |
| 126 | partly proven | within the harness's bounds | `kani126_harness` |
| 136, 137 | under a stated hypothesis | unchanged (note: whole INV under `PnlOk`) | `settle_mark_canon`, `touch_account_canon` |
| 138 | partly proven | every value | `touch_account_full_only_canon` |
| 145, 146, 147 | partly proven | partly proven (updated) | `kani145_user_touch`, `kani146_prefix`, `kani147_prefix` |

Summary: 90 every value, 19 within bounds, 22 under a stated hypothesis, 8 partly, 6 restated,
2 open (147).

## Open

- 3 (`i5_warmup_determinism`, not restated) and 98 (`proof_variation_margin_no_pnl_teleport`, not
  attempted by FO).
- 89 / 97 / 95 / 56 for every state: `FQ.keeper_crank_canon_steps` covers a crank whose sweep does
  not complete in the call, given an invariant `R` kept by the visit's steps; at `MAX_ACCOUNTS ≤ 256`
  every crank that starts a sweep completes it, so the harnesses' cranks are covered by the kernel
  runs only.
- 79, 117, 118, 119: prices between the kernel grid points (success of the trade, or the crank).
- 145: `canonical_inv` after the LP's `touch_account_full`; 146, 147: the crank step and the later
  `canonical_inv` assertions.

## Axioms

Recorded by the lanes for the theorems cited (`docs/scope/{fm,fn,fo,fq,fr,fs,ft}.md`): every one
within `propext`, `Classical.choice`, `Quot.sound`. Rechecked here with `#print axioms` on the
main theorems of the changed rows (scratch file under the lane TMPDIR):

| theorem | `#print axioms` |
|---|---|
| `FR.liquidate_canon`, `FM.touch_account_full_only_canon`, `FQ.keeper_crank_canon_steps`, `FS.withdraw_canon`, `FS.touch_account_canon`, `FS.settle_mark_canon` | propext, Classical.choice, Quot.sound |
| `KaniFM.kani56_whole_crank`, `KaniFM.kani56_crank_charges_elapsed_slots`, `KaniFM.kani89_keeper_crank_preserves_inv`, `KaniFM.kani95_sequence_deposit_crank_withdraw`, `KaniFM.kani97_crank_with_funding_preserves_inv` | propext, Classical.choice, Quot.sound |
| `FO.harness80`, `FO.harness81`, `FO.kani145_user_touch` | propext, Classical.choice, Quot.sound |
| `Kani.FN.kani79_inv_positions`, `Kani.FN.kani96`, `Kani.FN.kani117_all`, `Kani.FN.kani118_grid`, `Kani.FN.kani119_steps34_grid`, `Kani.FN.kani122_inv` | propext, Classical.choice, Quot.sound |
| `Kani.FN.kani94`, `FO.kani125_harness`, `FO.kani126_harness` | propext, Quot.sound |
| `FO.kani146_prefix`, `FO.kani147_prefix` | propext |

No `sorryAx`, no custom axiom, no `native_decide`; `./scripts/check.sh` passes (474 jobs).

## Differences found between the Rust and the earlier draft or the Kani statements

- Kani's `canonical_inv` does not include the LP aggregates (`net_lp_pos`, `lp_sum_abs`,
  `lp_max_abs`); Lean's `CanonInv` (`AggregatesExact`) does. Harness 86's fixture is compared after
  `lpSync`; `FQ.keeper_crank_canon` is stated for a crank whose sweep does not complete, because the
  `lp_max_abs` clause is not kept at sweep completion from every state (`docs/scope/fq.md`).
- `FR.liquidate_canon` needs `LpRoom` (`net_lp_pos − position` an `i128`) for the fallback close
  after a slice error; `FR.liqHyp_bounds` discharges it from `total_open_interest < 2^126`
  (`docs/scope/fr.md`).
