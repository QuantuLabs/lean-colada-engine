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
- `Proofs/TradeCanon8.lean`, `Proofs/TradeCanon9.lean` — `NoSat` for a fill at the oracle price
  between traders with settled funding and open positions (`settle_mark_bounded`,
  `noSat_settled_at_oracle`).
- `Proofs/TradeCanon10.lean`, `Proofs/TradeCanon11.lean` — `SameEnt` (no step after the commit
  writes `entry_price`); the state after an opening trade at the oracle (`noop_open_state`).
- `Proofs/TradeCanon12.lean` — `execute_trade_noop_settled_canon`: a trade at the oracle price
  between settled traders keeps `canonical_inv`, every hypothesis on the input.
- `Proofs/TradeCanon13.lean` — the after-commit phase never credits a trader
  (`tradeAfter_pnl_le`); an uncovered reserve stays uncovered (`tradeAfter_reserve_uncovered`).
- `Proofs/TradeCanon14.lean`, `Proofs/TradeCanon15.lean` — `TradeReserveOk` is necessary
  (`tradeFill_reserve_necessary`, `execute_trade_reserve_necessary`).
- `Kani/FinalFN.lean`, `FinalFNb.lean`, `FinalFNc.lean`, `FinalFNd.lean`, `FinalFNe.lean`,
  `FinalFNf.lean`, `FinalFNg.lean`, `FinalFNh.lean`, `FinalFNi.lean`, `FinalFNj.lean`, `FinalFNk.lean`, `FinalFNl.lean`, `FinalFNm.lean` — harnesses
  79, 96, 122, 94, 117, 118, 119.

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
(`warmupConvertCore_res`). It is also necessary for PA1 after the trade: the after-commit phase
leaves each trader's PnL at most `max(pnl_commit, 0)` (`tradeAfter_pnl_le`), so a reserve above the
positive part of the written PnL is still above it afterwards (`tradeAfter_reserve_uncovered`).
Lifted to the trade: `execute_trade_reserve_necessary` — if `canonical_inv` holds before and the
per-account part holds after a trade that fills, the fill's settlement and legs covered both
reserves. So for the fill that happens, `TradeReserveOk` is exactly the condition.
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
For a fill at the oracle price between traders whose funding is settled (as after any trade),
`noSat_settled_at_oracle` needs
`pnl_pos_tot + 2·(max(pnl_u,0) + max(pnl_l,0) + |oracle − entry_u|·|pos_u| + |oracle − entry_l|·|pos_l|) < 2^127`,
the positions within `MAX_POSITION_ABS`, entries and oracle within `MAX_ORACLE_PRICE` (all enforced by
the trade's own checks, `colada.rs:2999–3006`, `3146`) and open-interest room.

## Table

| Rust function (file:line) | Lean specification | theorems | status | Kani harness it settles |
|---|---|---|---|---|
| every step of `execute_trade` (`colada.rs:2978–3449`) | `tradeSettle`, `tradeCommit`, `tradeAfter`, `tradeFill` | `tradeSettle_sameRes`, `tradeCommit_sameRes`, `tradeAfter_sameRes`, `tradeFill_sameRes` (+ step lemmas `*_sameRes`) | proven, no hypothesis | — (frame) |
| `update_warmup_slope` (`colada.rs:2354`) | `Local.update_warmup_slope` | `update_warmup_slope_pa` | proven | PA4 of 79, 96, 117–122 |
| `settle_loss_only` (`colada.rs:3458`) | `settleLossCore` | `settleLossCore_max` | proven | — |
| `settle_warmup_to_capital` profit branch (`colada.rs:3515–3562`) | `warmupConvertCore` | `warmupConvertCore_res` | proven | — |
| after-commit phase (`colada.rs:3428–3449`) | `tradeAfter` | `after_side`, `tradeAfter_pa` | proven under `TradeReserveOk` | — |
| after-commit phase, upper bound (`colada.rs:3428–3449`) | `tradeAfter` | `after_side_pnl_le`, `tradeAfter_pnl_le`, `tradeAfter_reserve_uncovered` | proven | — (necessity of `TradeReserveOk`) |
| `execute_trade` / fill, necessity (`colada.rs:2978`, `3076–3449`) | `execute_trade`, `tradeFill` | `tradeFill_reserve_necessary`, `execute_trade_reserve_necessary` | proven | — (necessity of `TradeReserveOk`) |
| fill (`colada.rs:3076–3449`) | `tradeFill`, `tradeLegs` | `tradeFill_pa`, `tradeLegs_pnl_bounds` | proven under `TradeReserveOk` | — |
| `execute_trade` (`colada.rs:2978`) | `execute_trade` | `execute_trade_perAccount`, `execute_trade_canon`, `execute_trade_canon_noReserve`, `execute_trade_used` | proven under `NoSat` and `TradeReserveOk` | `canonical_inv` part of 79, 94, 96, 117–122 |
| settlement of flat traders (`colada.rs:3079–3122`) | `tradeSettle` | `tradeSettle_flat`, `touch_account_flat`, `settle_mark_flat` (+ `*_samePnl`) | proven | — |
| `NoSat` for an opening trade | `TradeInv.NoSat` | `noSat_flat`, `noSat_flat_at_oracle`, `clamp_add_le`, `clamp_sub_le` | proven | 79, 96, 122 |
| `execute_trade` through `NoOpMatcher` from flat traders | `execute_trade`, `NoOpMatcher` | `FN.execute_trade_noop_flat_canon`, `FN.flat_open_canon`, `FN.flatOpenReady_sound` | proven | 79, 96 |
| `settle_mark_to_oracle` (`colada.rs:2539`) | `Local.settle_mark` | `settle_mark_bounded`, `mark_abs_le`, `clamp_le_abs` | proven | 117 |
| `touch_account` on a settled account (`colada.rs:2523`) | `Local.touch_account` | `touch_account_settled`, `touch_settled_acc`, `FN.touch_settled_noop` | proven | 117 |
| `NoSat` for a fill at the oracle between settled traders | `TradeInv.NoSat` | `noSat_settled_at_oracle` | proven | 117 |
| `execute_trade` through `NoOpMatcher` between settled traders (`colada.rs:2978`) | `execute_trade`, `NoOpMatcher` | `execute_trade_noop_settled_canon`, `execute_trade_oracle_le` | proven (hypotheses on the input: no reserve, settled funding, positions and entries in bounds, positive-PnL room) | 117, 119 step 4 |
| `execute_trade` through `NoOpMatcher` from flat traders, state after | `execute_trade`, `NoOpMatcher` | `noop_open_state`, `tradeAfter_zero`, `tradeAfter_sameEnt` (+ `*_sameEnt`) | proven | 117 |

### Harnesses

| # | Harness (kani.rs line) | Lean theorem(s) (file) | Status | Note |
|---|---|---|---|---|
| 79 | `proof_execute_trade_preserves_inv` (3920) | `FN.kani79_inv_positions`, `FN.h79_ready`, `FN.execute_trade_noop_flat_canon` (FinalFN); `FN.kani79_ok_at_oracles` (FinalFNh), `FN.kani79_ok_grid` (FinalFNk) | partly proven | proven for every size and every oracle price (Kani: size in `[−100, 100]`, oracle in `[900 000, 1 100 000]`): `canonical_inv` after every successful trade, positions `+size` / `−size`; the harness state's facts (its `canonical_inv`, flat, no reserve, no PnL) by kernel evaluation at `MAX_ACCOUNTS = 4`. The non-vacuity `assert_ok!` (the trade succeeds): `FN.kani79_ok_at_oracles` (FinalFNh), `FN.kani79_ok_grid` (FinalFNk), every size in `[−100, 100] \ {0}` at the seventeen oracles `900 000 + 12 500·k` (`k ≤ 16`) by the kernel; prices between grid points are open. |
| 96 | `proof_trade_creates_funding_settled_positions` (4699) | `FN.kani96`, `FN.kani96_inv`, `FN.h96_ready` (FinalFN), `FN.h96_all_ok` (FinalFNb) | proven within the harness's bounds | at `MAX_ACCOUNTS = 4`; the success of the trade is checked by the kernel for each of the 151 sizes in `[50, 200]`; `canonical_inv` after, positions `+size`/`−size` (non-zero) and funding settled hold for every size. The API-built state's `canonical_inv` by evaluation. |
| 117 | `proof_gap3_conservation_trade_entry_neq_oracle` (6233) | `FN.kani117_all`, `FN.execute_trade_size_le` (FinalFNm); `FN.kani117`, `FN.h117_facts`, `FN.h117_ready`, `FN.touch_settled_noop` (FinalFNe); `TradeCanon.noSat_settled_at_oracle`, `TradeCanon.noop_open_state`, `TradeCanon.execute_trade_canon_noReserve` | partly proven | for every pair of oracle prices and every size, with no hypothesis (`kani117_all`: the trade's own bounds follow from its success) (Kani: both oracles in `[800 000, 1 200 000]`, size in `[50, 200]`), on the harness's state (checked by evaluation at `MAX_ACCOUNTS = 4`): if the opening and the closing trade succeed, `canonical_inv` holds after each and `vault ≥ c_tot + insurance`; the two `touch_account` calls leave the state unchanged (funding already settled), so both assertions hold at the end. The success of both trades (`assert!(res.is_ok())`): `FN.kani117_ok_at_oracles` (FinalFNi), `FN.kani117_ok_grid` (FinalFNl), every size at the 25 oracle pairs from `800 000 + 100 000·k` (`k ≤ 4`) by the kernel; other pairs open. |
| 118 | `proof_gap3_conservation_crank_funding_positions` (6296) | `FN.kani118_at_oracles`, `FN.h118Check_sound`, `FN.h118_o0`–`h118_o4` (FinalFNf); `FN.kani118_grid`, `FN.h118_p0`–`h118_p11` (FinalFNj) | partly proven | by the kernel at `MAX_ACCOUNTS = 4`: for every funding rate in `(−50, 50)` at the seventeen oracles `900 000 + 12 500·k` (`k ≤ 16`), the crank succeeds and after both touches `canonical_inv` and `conservation_fast_no_funding` hold. Prices between grid points are open (~2·10^7 inputs, ~37 ms each). |
| 119 | `proof_gap3_multi_step_lifecycle_conservation` (6354) | steps 1–2: `kani119_inv_after_deposits`, `kani119_inv_after_open` (FinalFF3); steps 3–4: `FN.kani119_steps34_at_oracles`, `FN.h119Check_sound` (FinalFNg), `FN.kani119_steps34_grid` (FinalFNj) | partly proven | steps 3–4 by the kernel at `MAX_ACCOUNTS = 4`: for every funding rate in `(−10, 10)` at the seventeen oracles `950 000 + 6 250·k` (`k ≤ 16`), the crank succeeds with `canonical_inv`, the closing trade succeeds with `canonical_inv`, and after both touches `conservation_fast_no_funding` holds. Prices between grid points are open. |
| 122 | `proof_gap4_trade_partial_fill_diff_price_no_panic` (6552) | `FN.kani122_inv`, `FN.h122_ready`, `FN.pfdp_gap` (FinalFNc); `TradeCanon.noSat_flat` | proven for every value | for every oracle price and every size (Kani: oracle in `[500 000, 1 500 000]`, size in `[50, 500]`), on the harness's state (checked by evaluation at `MAX_ACCOUNTS = 4`): every successful trade leaves `canonical_inv`. The matcher's price is within 100 000 of the oracle, so `NoSat` holds on the input. The model is total (no panic path), so "no panic" has no separate content here. |
| 94 | `proof_sequence_deposit_trade_liquidate` (4614) | `FN.kani94`, `FN.h94_check` (FinalFNd) | proven within the harness's bounds | the harness has no symbolic input: the whole sequence (deposits succeed, `canonical_inv`; trade of 25 at 10^6 succeeds, `canonical_inv`; `liquidate_at_oracle` returns `Ok`, `canonical_inv`) checked by the kernel at `MAX_ACCOUNTS = 4`. |

## Open

- **Necessity of `TradeReserveOk` as a universal statement.** `execute_trade_reserve_necessary`
  gives the bound for the fill that happened; `TradeReserveOk` quantifies over every settlement and
  fee, which coincide with it because the model is deterministic, but the equivalence
  `CanonInv M e' ↔ TradeReserveOk …` is not stated as one theorem.
- **`NoSat` for a fill away from the oracle between traders with open positions, or with unsettled
  funding**: `noSat_settled_at_oracle` covers the oracle price with settled funding (every
  `NoOpMatcher` trade after a trade); the general case adds the fill term of `noSat_flat` and the
  funding PnL.
- **Success of the trades** (79 and 117 at other oracle prices): needs a liveness
  argument through every check of `execute_trade` (margin with the fee), not attempted; kernel
  enumeration of the whole range is out of reach (~4·10^7 inputs for 79).
- **118, 119 steps 3–4 at other oracle prices**: no symbolic theorem for `keeper_crank` with funding on
  open positions; kernel enumeration covers a grid of seventeen oracle prices per harness.

## Axioms

`#print axioms` (scratch files `ax.lean`, `ax2.lean`, `ax3.lean` and later re-runs under the lane TMPDIR):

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
| `FN.h79_ready`, `FN.h96_all_ok`, `FN.h122_ready`, `FN.h94_check`, `FN.h117_ready`, `FN.h117_00`–`h117_22`, `FN.h117_q*` (`decide +kernel`) | propext |
| `FN.kani117_all`, `FN.kani118_grid`, `FN.kani119_steps34_grid`, `FN.kani79_ok_grid`, `FN.kani117_ok_grid`; the kernel evaluations `FN.h118_o*`, `FN.h118_p*`, `FN.h119_o*`, `FN.h119_p*`, `FN.h79_o*`, `FN.h79_p*` | propext, Classical.choice, Quot.sound |
| `FN.kani117`, `FN.kani118_at_oracles`, `FN.kani119_steps34_at_oracles`, `FN.kani79_ok_at_oracles`, `noSat_settled_at_oracle`, `settle_mark_bounded`, `noop_open_state` | propext, Classical.choice, Quot.sound |
| `FN.touch_settled_noop`, `touch_account_settled`, `execute_trade_oracle_le`, `FN.execute_trade_size_le` | propext, Quot.sound |
| `execute_trade_noop_settled_canon`, `FN.kani117_ok_at_oracles`, `after_side_pnl_le`, `tradeAfter_pnl_le`, `tradeAfter_reserve_uncovered`, `tradeFill_reserve_necessary`, `execute_trade_reserve_necessary` | propext, Classical.choice, Quot.sound |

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
- Kani's 79, 117 and 122 bound the oracle price and size; the Lean statements of `canonical_inv`
  after a successful trade hold for every oracle price and every size on the harness's state (117:
  within the trade's own bounds `MAX_ORACLE_PRICE`, `MAX_POSITION_ABS`).
- 117's two `touch_account` calls are no-ops on the model: after any trade both traders' funding
  snapshots equal the global index.
