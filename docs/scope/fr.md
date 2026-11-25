# Scope FR: a liquidation keeps the canonical invariant for every state

Rust: `colada-engine/percolator` at commit 5a45cbd (`src/colada.rs`, `tests/kani.rs`). Continues
`docs/scope/fm.md` (fee step and harness 86 on its fixture) and `fs.md` (the liquidation touch).
`CanonInv` is Q3's restatement of Kani's `canonical_inv` (`Part2Q3.lean`). Every theorem is about
the specification the differential test runs (`liquidate_at_oracle`, `Liquidation.lean`), for every
`MAX_ACCOUNTS` and every engine; no fixture is evaluated by the kernel. Lean files (namespace
`ColadaEngine.Percolator.FR`, imported by `ColadaEngine.lean`):

- `Proofs/LiqCanon.lean` — keeper warmup equals the trading warmup; position writes; warmup tail.
- `Proofs/LiqCanon2.lean` — the full oracle close.
- `Proofs/LiqCanon3.lean` — the partial oracle close (slice).
- `Proofs/LiqCanon4.lean` — the slice never fails under the LP room hypothesis.
- `Proofs/LiqCanon5.lean` — the whole `liquidate_at_oracle`; the hypothesis `LiqHyp`; its discharge.

## Functions and harnesses

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness settled |
|---|---|---|---|---|
| `settle_warmup_to_capital` (colada.rs:3515–3562; keeper copy) | `KeeperLocal.settle_warmup_to_capital` | `FR.keeper_warmup_eq`, `FR.warm_tail` | proven (PnL an `i128`) | – |
| `oracle_close_position_core` (colada.rs:2162) | `oracle_close_position_core` | `FR.pos_writes_canonBut`, `FR.close_core_canon` | proven under a stated hypothesis (reserve 0, `CloseRoom`) | part of 86 |
| `oracle_close_position_slice_core` (colada.rs:2056) | `oracle_close_position_slice_core` | `FR.slice_core_canon`, `FR.slice_no_error` | proven under a stated hypothesis (reserve 0, `CloseRoom`, `\|pos\| < 2^127`, word bounds, `LpRoom`) | part of 86 |
| `set_current_slot_monotonic` (colada.rs:711) | `set_current_slot_monotonic` | `FR.slot_canon` | proven | part of 86 |
| `charge_liquidation_fee_delta` (colada.rs:2011) | `charge_liquidation_fee_delta` | `FM.liquidation_fee_canon` (reused), `FR.fee_frame` | proven | part of 86 |
| `liquidate_at_oracle` (colada.rs:2242) | `liquidate_at_oracle` | `FR.liquidate_canon`, `FR.fin_modify` | proven under a stated hypothesis (`LiqHyp`) | 86 `proof_liquidate_preserves_inv` (kani.rs:4282), for every state |
| – (aggregate bounds) | `AggregatesExact` | `FR.lp_abs_le_oi`, `FR.liqHyp_bounds` | proven | discharge of the size part of `LiqHyp` |

The liquidation touch (`touch_account_for_liquidation`) is `FS.touch_for_liquidation_canon`
(reused). The close amount is `liquidation_close_amount_spec` (`Proofs/Keeper.lean`, reused).

## Statements

- `FR.liquidate_canon : CanonInv M e → LiqHyp M idx now o e →
  (liquidate_at_oracle M idx now o).exec e = (.ok b, e') → CanonInv M e'`.
- `LiqHyp M idx now o e`, stated once on the states the liquidation reaches:
  - after the slot update `e0`: `I128_MIN ≤ pnl < 2^127` for the account, `PnlPosRoom e0`, and
    `PnlPosRoom` after `touch_account`;
  - after the liquidation touch `et`: `PnlOk e0 idx (pnl at et)`, reserved PnL 0,
    `|position| < 2^127`, `total_open_interest ≤ U128_MAX`, `lp_sum_abs ≤ U128_MAX`,
    `InI 128 net_lp_pos`, `LpRoom et idx`, `CloseRoom` for the full close and every slice;
  - after the first close and its fee: `CloseRoom` for the fallback full close.
- Which steps preserve the hypotheses: the slot update changes no account, no used bit and no
  positive-PnL total (`slot_canon`); the fee changes neither PnL, reserve nor used bits
  (`fee_frame`); the closes keep the reserve at 0 and the PnL in `[0, 2^127)` and leave every other
  account untouched (`close_core_canon`, `slice_core_canon`); the counter update moves no money
  (`fin_modify`).
- Discharge (`FR.liqHyp_bounds`): in a canonical engine with `total_open_interest < 2^126`, a used
  account has `|position| < 2^127`, the open interest and `lp_sum_abs` fit a `u128`, `net_lp_pos`
  fits an `i128`, and `LpRoom` holds. The touch keeps `CanonInv`, so it applies at `et`. With every
  position at most `MAX_POSITION_ABS = 10^20` the bound holds whenever `MAX_ACCOUNTS < 2^59`.

## Open

- Frames of the liquidation touch (position, reserve and aggregates unchanged by
  `touch_account_for_liquidation`) are not proven here, so the `et`-conjuncts of `LiqHyp` are not
  derived from facts about `e`; `liqHyp_bounds` needs the open-interest bound at `et`.
- `CloseRoom` (no saturation of `pnl_pos_tot` by a close) has no discharge from simple bounds yet;
  it holds when `pnl_pos_tot + max(pnl + mark, 0) ≤ 2^127`.
- The reserve-0 conjunct is a hypothesis: no step of the liquidation writes `reserved_pnl` (only
  `set_reserved_pnl`, colada.rs:1407), but a stored reserve from elsewhere is not excluded here.
- The extended `check_conservation` clauses of harnesses 59, 60 and 66 are not part of `CanonInv`
  and are not addressed.

## Axioms

`#print axioms`, run in a scratch file under `TMPDIR` importing `ColadaEngine`:

| Theorem | Axioms |
|---|---|
| `FR.keeper_warmup_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `FR.pos_writes_canonBut` | `propext`, `Classical.choice`, `Quot.sound` |
| `FR.warm_tail` | `propext`, `Classical.choice`, `Quot.sound` |
| `FR.close_core_canon` | `propext`, `Classical.choice`, `Quot.sound` |
| `FR.slice_core_canon` | `propext`, `Classical.choice`, `Quot.sound` |
| `FR.slice_no_error` | `propext`, `Classical.choice`, `Quot.sound` |
| `FR.slot_canon` | `propext` |
| `FR.fee_frame` | `propext` |
| `FR.fin_modify` | `propext` |
| `FR.liquidate_canon` | `propext`, `Classical.choice`, `Quot.sound` |
| `FR.lp_abs_le_oi` | `propext`, `Quot.sound` |
| `FR.liqHyp_bounds` | `propext`, `Quot.sound` |

No `sorry`, `axiom`, `native_decide` or `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- Harness 86 runs on one concrete engine (`MAX_ACCOUNTS = 4`); `liquidate_canon` is the
  every-state statement, and it needs the hypotheses of `LiqHyp`, which the harness's fixture meets
  by construction.
- `CanonInv` is stronger than Kani's `canonical_inv`: it also carries the LP aggregates
  (`net_lp_pos`, `lp_sum_abs`, `lp_max_abs`), which a liquidation of an LP account must keep.
- The keeper's copy of `settle_warmup_to_capital` is not definitionally the trading one; the two
  agree whenever the PnL is an `i128` (`keeper_warmup_eq`).
- The model leaves position sizes unbounded (`Int`); the Rust field is an `i128`, so the slice needs
  `|position| < 2^127` as an explicit hypothesis.
