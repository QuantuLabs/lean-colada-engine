# Scope SB: the written specification, clause by clause

Source: `percolator/spec.md` of `colada-engine` at commit 5a45cbd (the specification of
`percolator/src/colada.rs`). The clause-by-clause map is `docs/SPEC_MAP_SB.md`. This scope adds
the theorems for the clauses that had none, against the model definitions the trace replay runs.
Lean files (imported by `ColadaEngine.lean`):

- `Percolator/Proofs/SpecMapSB.lean` — trading-fee ceiling, fee credits and fee debt in margin
  equity, warmup cap, which margin a trade must meet, the monotonic clock, reserved PnL, the
  overflow fail-safe, the notional.
- `Percolator/Proofs/SpecMapSB2.lean` — the fee-debt sweep (§6.3) exactly.
- `Percolator/Proofs/SpecMapSB3.lean` — the profit conversion (§6.2) exactly.

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `execute_trade` fee, `colada.rs:3128–3137` | `tradeFee` (`Percolator/Trading.lean`) | `tradeFee_is_ceiling`, `tradeFee_at_least_one`, `tradeFee_zero_rate` | proven (`tradeFee_is_ceiling` under `notional · bps < 2^128`) | — (no harness states the ceiling) |
| `account_equity_mtm_at_oracle`, `colada.rs:2892` | `account_equity_mtm_at_oracle` (`Percolator/Trading.lean`) | `equity_mtm_credits_ignored`, `equity_mtm_debt_subtracted`, `equity_mtm_overflow_is_zero` | proven | — |
| `is_above_margin_bps_mtm`, `colada.rs:2924` | `is_above_margin_bps_mtm` (`Percolator/Trading.lean`) | `overflow_not_above_margin` | proven | — |
| `warmup_cap_for`, `colada.rs:720` | `Local.warmup_cap_for` (`Percolator/Utilities.lean`) | `warmup_cap_prorata`, `warmup_cap_before_period`, `warmup_cap_after_period` | proven (`T > 0`, from `sanitize_params`) | extends `pnl_withdrawal_requires_warmup` (kani.rs:936) from `elapsed = 0` to every `elapsed < T` |
| `execute_trade` margin, `colada.rs:3280–3297` | `tradeMarginRequired`, `tradeRiskIncreasing` (`Percolator/Trading.lean`) | `flip_requires_initial_margin`, `grow_requires_initial_margin`, `reduce_requires_maintenance_margin` | proven | — |
| `set_current_slot_monotonic`, `colada.rs:711` | `Local.set_current_slot_monotonic` (`Percolator/Utilities.lean`) | `set_current_slot_monotonic_spec` | proven | — |
| `set_reserved_pnl`, `colada.rs:1407` | `set_reserved_pnl` (`Percolator/Fees.lean`) | `set_reserved_pnl_bounded` | proven (slot inside the slab) | — |
| notional, `colada.rs:2928` | `notionalAt` (`Percolator/Trading.lean`) | `notionalAt_exact` | proven (`|pos|·price < 2^128`, `pos ≠ i128::MIN`) | — |
| `settle_warmup_to_capital` conversion, `colada.rs:3515–3562` | `warmupConvertCore` (`Percolator/Trading.lean`) | `conversion_exact` | proven (no fee debt, PnL an `i128`, new capital below `2^128`) | — |
| `pay_fee_debt_from_capital`, `colada.rs:1319` | `Local.pay_fee_debt_from_capital` (`Percolator/Utilities.lean`) | `pay_fee_debt_exact` | proven (`fee_credits > i128::MIN`, no insurance saturation, capital a `u128`) | — |

Helper lemmas (same files): `mul_u128_le_mul`, `chk_add_some`, `mul_u128_eq`, `mul_u128_pos`,
`u128_sat_add_le_max`, `u128_sat_sub_eq`, `neg_i128_to_u128_eq`, `u128_as_i128_small`,
`acc_set_pnl_self'`, `size_set_pnl`, `size_set_capital`.

## Hypotheses and where the Rust enforces them

- `0 < warmup_period_slots`: `sanitize_params` (`colada.rs:666`) floors it at 1 in `new` and
  `init_in_place`; nothing else writes the parameters.
- `notional · trading_fee_bps < 2^128` (`tradeFee_is_ceiling`): above it the Rust saturates and
  `checked_add(9999)` fails, so the trade returns `Overflow` and no fee is charged.
- `pos ≠ i128::MIN`, `|pos|·price < 2^128` (`notionalAt_exact`): positions are bounded by
  `MAX_POSITION_ABS = 10^20` (`colada.rs:3160`) and prices by `MAX_ORACLE_PRICE = 10^15`, product
  below `2^128`.
- `idx < accounts.size` (`set_reserved_pnl_bounded`, `pay_fee_debt_exact`): the slab has
  `MAX_ACCOUNTS` entries and every caller checks `is_used` (false at or above `MAX_ACCOUNTS`).
- `fee_credits > i128::MIN`, insurance + debt `< 2^128` (`pay_fee_debt_exact`): the debt and the
  insurance balance are bounded by the vault's token amounts; see Open.

## Open

- §5.4 / §10.1: "when mark settlement increases `AvailGross` the slope MUST be updated before
  conversion" — not stated as a theorem; it is the order of the definition of
  `touch_account_full`.
- §6.2 with fee debt: `conversion_exact` assumes `fee_credits ≥ 0`; the composed statement
  (conversion followed by `pay_fee_debt_exact`) is not stated.
- §6.2 "conversions are order-independent up to rounding" — no statement attempted.
- §7.1.1 rate-change rule and §10.5 "store the recomputed rate only for the next interval" — the
  order `accrue_funding` then `set_funding_rate_for_next_interval` is the definition of
  `keeper_crank`; no theorem about the composed effect.
- §9.3 "immediately run loss settlement, conversion, sweep" after a liquidation close; §10.1 step 4
  (maintenance fees); §10.4 step 6 (slopes after a trade) — no theorem.
- §12.4 liveness with open interest — no theorem.
- `pay_fee_debt_exact` without the hypothesis `fee_credits > i128::MIN`: not stated (the
  `pay as i128` cast of `colada.rs:1333` is exact only below `2^127`).

## Axioms

`#print axioms` (scratch file under the lane's TMPDIR) for every theorem of the three files:
`propext`, `Quot.sound` for all (including `conversion_exact`), plus `Classical.choice` for `tradeFee_is_ceiling`;
`equity_mtm_credits_ignored`, `warmup_cap_after_period`, `flip_requires_initial_margin`,
`grow_requires_initial_margin`, `equity_mtm_overflow_is_zero`, `overflow_not_above_margin`,
`acc_set_pnl_self'`:
`propext` only. No `sorryAx`, no `Lean.ofReduceBool`, no `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

None in this scope: the clauses map onto the written specification, not onto the earlier draft
or the Kani harnesses. The rows of `docs/SPEC_MAP_SB.md` marked `differs` cite the exact
statement the code satisfies.
