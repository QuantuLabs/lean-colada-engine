# Scope FN: `canonical_inv` through a trade

Rust: `colada-engine/percolator` at commit 5a45cbd (`src/colada.rs` 2978–3565, `tests/kani.rs`).
Model: `ColadaEngine/Percolator/Trading.lean` (`execute_trade`, `tradeSettle`, `tradeLegs`,
`tradeCommit`, `tradeAfter`, `tradeFill`). Continues `docs/scope/ft.md` (`SlabInv` and
`CrankBounds` through a trade) with the per-account part, hence the whole of Kani's
`canonical_inv` (`CanonInv`, `Part2Q3.lean`). Lean files (imported by `ColadaEngine.lean`):

- `Proofs/TradeCanon.lean` — `SameRes`: no step of a trade writes `reserved_pnl` or the bitmap.
- `Proofs/TradeCanon2.lean` — slope update, loss settlement and profit conversion seen from one account.
- `Proofs/TradeCanon3.lean` — `after_side`: one trader through the after-commit phase.
- `Proofs/TradeCanon4.lean` — `TradeReserveOk` (the reserve hypothesis), `tradeAfter_pa`, `tradeFill_pa`.
- `Proofs/TradeCanon5.lean` — `execute_trade_perAccount`, `execute_trade_canon`, `execute_trade_canon_noReserve`.
- `Proofs/TradeCanon6.lean`, `Proofs/TradeCanon7.lean` — `NoSat` discharged on the input for an
  opening trade (`noSat_flat_at_oracle`, `noSat_flat`).
- `Kani/FinalFN.lean`, `FinalFNb.lean`, `FinalFNc.lean`, `FinalFNd.lean` — harnesses 79, 96, 122, 94.

Namespaces: `ColadaEngine.Percolator.TradeCanon` (proofs), `ColadaEngine.Percolator.Kani.FN` (harnesses).

## The hypothesis on the reserve (stated once)

```lean
def TradeReserveOk (M : Nat) (e : RiskEngine) (l u now o px : Nat) (x : Int) : Prop :=
  ∀ es una lna fee g, tradeSettle M e l u now o = .ok (es, una, lna) →
    tradeLegs (Local.acc es u) (Local.acc es l) o px fee x = .ok g →
    (acct e u).reserved_pnl ≤ clamp_pos_i128 g.new_user_pnl ∧
      (acct e l).reserved_pnl ≤ clamp_pos_i128 g.new_lp_pnl
```

Kani's PA1 (`kani.rs:388`) for the PnL the commit writes (`colada.rs:3350`). A trade never writes
`reserved_pnl` (`tradeSettle_sameRes`, `tradeCommit_sameRes`, `tradeAfter_sameRes`), so the reserve
is the input's. Nothing is assumed of the PnL written by funding or mark during settlement: only
the PnL after the commit matters, because the after-commit phase settles a loss to 0 (PnL becomes
`max(pnl, 0)`, `settleLossCore_max`) and converts at most `pnl − reserved` of profit
(`warmupConvertCore_res`). It is also necessary for PA1 after the trade (see "Open").
`tradeReserveOk_of_zero` discharges it when both reserves are 0, the case of every Kani harness.

## Main statement

```lean
theorem execute_trade_canon {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (hinv : CanonInv M e)
    (hns : ∀ ex, matcher … o size = .ok ex → TradeInv.NoSat M {e with current_slot := now} l u now o ex.price ex.size)
    (hres : ∀ ex, matcher … o size = .ok ex → TradeReserveOk M {e with current_slot := now} l u now o ex.price ex.size)
    (h : execute_trade M matcher e l u now o size = .ok e') : CanonInv M e'
```

For every matcher, every `MAX_ACCOUNTS`, every value. PA2 of the two traders (a hypothesis of
`TradeInv.execute_trade_slab`) comes from `hinv` (a successful trade had both slots used,
`execute_trade_used`). `NoSat` is discharged on the input for an opening trade (both traders flat):
`noSat_flat` needs `pnl_pos_tot + max(pnl_u,0) + max(pnl_l,0) + 2·|oracle − price|·MAX_POSITION_ABS < 2^127`
and open-interest room; at the oracle price (`NoOpMatcher`) `noSat_flat_at_oracle` drops the last term.

## Table

| Rust function (file:line) | Lean specification | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| every step of `execute_trade` (`colada.rs:2978–3449`) | `tradeSettle`, `tradeCommit`, `tradeAfter`, `tradeFill` | `tradeSettle_sameRes`, `tradeCommit_sameRes`, `tradeAfter_sameRes`, `tradeFill_sameRes` (+ step lemmas `*_sameRes`) | proven, no hypothesis | — (frame) |
| `update_warmup_slope` (`colada.rs:2354`) | `Local.update_warmup_slope` | `update_warmup_slope_pa` | proven | PA4 of 79, 96, 117–122 |
| `settle_loss_only` (`colada.rs:3458`) | `settleLossCore` | `settleLossCore_max` | proven | — |
| `settle_warmup_to_capital` profit branch (`colada.rs:3515–3562`) | `warmupConvertCore` | `warmupConvertCore_res` | proven | — |
| after-commit phase (`colada.rs:3428–3449`) | `tradeAfter` | `after_side`, `tradeAfter_pa` | proven under `TradeReserveOk` | — |
| fill (`colada.rs:3076–3449`) | `tradeFill`, `tradeLegs` | `tradeFill_pa`, `tradeLegs_pnl_bounds` | proven under `TradeReserveOk` | — |
| `execute_trade` (`colada.rs:2978`) | `execute_trade` | `execute_trade_perAccount`, `execute_trade_canon`, `execute_trade_canon_noReserve`, `execute_trade_used` | proven under `NoSat` and `TradeReserveOk` | `canonical_inv` part of 79, 94, 96, 117–122 |
| settlement of flat traders (`colada.rs:3079–3122`) | `tradeSettle` | `tradeSettle_flat`, `touch_account_flat`, `settle_mark_flat` (+ `*_samePnl`) | proven | — |
| `NoSat` for an opening trade | `TradeInv.NoSat` | `noSat_flat`, `noSat_flat_at_oracle`, `clamp_add_le`, `clamp_sub_le` | proven | 79, 96, 122 |
| `execute_trade` through `NoOpMatcher` from flat traders | `execute_trade`, `NoOpMatcher` | `FN.execute_trade_noop_flat_canon`, `FN.flat_open_canon`, `FN.flatOpenReady_sound` | proven | 79, 96 |

### Harnesses

| # | Harness (kani.rs line) | Lean theorem(s) (file) | Status | Note |
|---|---|---|---|---|
| 79 | `proof_execute_trade_preserves_inv` (3920) | `FN.kani79_inv_positions`, `FN.h79_ready`, `FN.execute_trade_noop_flat_canon` (FinalFN) | partly proven | proven for every size and every oracle price (Kani: `|size| ≤ 100`, oracle in `[900 000, 1 100 000]`): `canonical_inv` after every successful trade, positions `+size` / `−size`; the harness state's facts (its `canonical_inv`, flat, no reserve, no PnL) by kernel evaluation at `MAX_ACCOUNTS = 4`. Open: the non-vacuity `assert_ok!` (the trade succeeds), ~4·10^7 inputs. |
| 96 | `proof_trade_creates_funding_settled_positions` (4699) | `FN.kani96`, `FN.kani96_inv`, `FN.h96_ready` (FinalFN), `FN.h96_all_ok` (FinalFNb) | proven within the harness's bounds | at `MAX_ACCOUNTS = 4`; the success of the trade is checked by the kernel for each of the 151 sizes in `[50, 200]`; `canonical_inv` after, positions `+size`/`−size` (non-zero) and funding settled hold for every size. The API-built state's `canonical_inv` by evaluation. |
| 117 | `proof_gap3_conservation_trade_entry_neq_oracle` (6233) | — | open | needs `NoSat` for the closing trade (positions open, entry ≠ oracle: the mark writes PnL) and the facts of the state after the opening trade (PnL 0, entry = oracle_1); see "Open". |
| 118 | `proof_gap3_conservation_crank_funding_positions` (6296) | — | open | a crank harness (`keeper_crank` with funding on open positions): not in this scope's reach (LEAN-FM's crank lane). |
| 119 | `proof_gap3_multi_step_lifecycle_conservation` (6354) | (steps 1–2 unchanged: `kani119_inv_after_deposits`, `kani119_inv_after_open`, FinalFF3) | partly proven | steps 3 (crank) and 4 (close trade) open, as 117 and 118. |
| 122 | `proof_gap4_trade_partial_fill_diff_price_no_panic` (6552) | `FN.kani122_inv`, `FN.h122_ready`, `FN.pfdp_gap` (FinalFNc); `TradeCanon.noSat_flat` | proven for every value | for every oracle price and every size (Kani: oracle in `[500 000, 1 500 000]`, size in `[50, 500]`), on the harness's state (checked by evaluation at `MAX_ACCOUNTS = 4`): every successful trade leaves `canonical_inv`. The matcher's price is within 100 000 of the oracle, so `NoSat` holds on the input. The model is total (no panic path), so "no panic" has no separate content here. |
| 94 | `proof_sequence_deposit_trade_liquidate` (4614) | `FN.kani94`, `FN.h94_check` (FinalFNd) | proven within the harness's bounds | the harness has no symbolic input: the whole sequence (deposits succeed, `canonical_inv`; trade of 25 at 10^6 succeeds, `canonical_inv`; `liquidate_at_oracle` returns `Ok`, `canonical_inv`) checked by the kernel at `MAX_ACCOUNTS = 4`. |

## Open

- **Necessity of `TradeReserveOk`.** Not committed as a theorem: if the reserve exceeds the positive
  part of the PnL the commit writes, after the trade that trader's PnL is at most
  `max(pnl_commit, 0)` (loss settled to 0, conversion only lowers it), so PA1 fails. Statement
  tried: `CanonInv M e' → TradeReserveOk …` for a successful fill; it needs the upper bound
  `pnl_after ≤ max(pnl_commit, 0)` through `tradeAfter` (the lower bound is `after_side`), not written.
- **`NoSat` for a trade that is not an opening trade** (117, 119 step 4): settlement writes the
  mark PnL `(oracle − entry)·pos / 10^6` (`mark_pnl_no_overflow`, Keeper.lean) and funding. The
  target is the analogue of `noSat_flat` with `|mark| ≤ |oracle − entry|·|pos|` and settled funding
  (`Q7.Settled`), plus a bound on `pnl_pos_tot` after the opening trade (exact aggregates: PnL 0 on
  both traders).
- **79 non-vacuity** (`assert_ok!`): the trade succeeds for every size in `[−100, 100] \ {0}` and every
  oracle in `[900 000, 1 100 000]`. Needs a liveness argument through every check of
  `execute_trade` (margin with the fee), not attempted; kernel enumeration is out of reach (~4·10^7).
- **118, 119 step 3**: `keeper_crank` with funding on open positions (crank lane).

## Axioms

`#print axioms` (scratch files `ax.lean`, `ax2.lean`, `ax3.lean` under the lane TMPDIR):

| theorem | axioms |
|---|---|
| `execute_trade_canon`, `execute_trade_canon_noReserve`, `execute_trade_perAccount`, `execute_trade_used`, `tradeFill_pa`, `tradeAfter_pa`, `after_side`, `tradeLegs_pnl_bounds`, `settleLossCore_max`, `warmupConvertCore_res` | propext, Classical.choice, Quot.sound |
| `tradeFill_sameRes`, `tradeSettle_sameRes`, `tradeCommit_sameRes`, `tradeAfter_sameRes`, `touch_account_sameRes`, `settle_mark_sameRes`, `update_warmup_slope_pa`, `clamp_lt` | propext, Quot.sound |
| `modAcc_sameRes`, `res_modAcc`, `settle_maintenance_fee_sameRes`, `warmupConvertCore_sameRes`, `lossPayStep_sameRes` | propext |
| `tradeReserveOk_of_zero`, `SameRes.trans` | none |
| `noSat_flat`, `noSat_flat_at_oracle`, `tradeSettle_flat`, `touch_account_flat`, `clamp_add_le` | propext, Quot.sound |
| `settle_mark_flat`, `settle_maintenance_fee_samePnl` | propext |
| `FN.execute_trade_noop_flat_canon`, `FN.flat_open_canon`, `FN.kani79_inv_positions`, `FN.kani96_inv`, `FN.kani96`, `FN.kani122_inv` | propext, Classical.choice, Quot.sound |
| `FN.flatOpenReady_sound`, `FN.kani94`, `FN.pfdp_gap` | propext, Quot.sound |
| `FN.h79_ready`, `FN.h96_all_ok`, `FN.h122_ready`, `FN.h94_check` (`decide +kernel`) | propext |

No `sorryAx`, no custom axiom, no `native_decide`, no `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- `docs/scope/ft.md` "Open" proposed `reserved_pnl = 0` for both traders as the hypothesis of the
  per-account part. The weakest hypothesis is on the PnL after the commit only
  (`TradeReserveOk`): the PnL written by funding and mark during settlement may leave the reserve
  uncovered without consequence, because nothing checks PA1 before the after-commit phase and
  that phase only lowers PnL down to `max(pnl_commit, 0)` minus converted profit `≤ pnl − reserved`.
- PA2 for the two traders, a separate hypothesis of `execute_trade_slab`, is not needed once
  `CanonInv` holds before: a successful trade had both slots used, so their PA2 is in the input.
- `NoSat` (`ft.md`) is a property of intermediate states; for an opening trade it reduces to a
  bound on the input (`noSat_flat`): settlement of a flat account writes no PnL, and the fill's
  PnL is at most `|oracle − price|·|size|`, with `|size| ≤ MAX_POSITION_ABS` already enforced by the
  new-position check (`colada.rs:3146`).
- Kani's 79 and 122 bound the oracle price and size; the Lean statements hold for every oracle
  price and every size on the harness's state.
