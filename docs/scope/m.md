# Scope M: one Percolator model

The Percolator state machine (`colada-engine/percolator/src/colada.rs`, commit `5a45cbd`) was
modelled in three parts, each building alone:

| part | Rust lines | modules | local helpers |
|---|---|---|---|
| g | 1–1648 | `Arith`, `Types`, `Bitmap`, `Aggregates`, `Accounts`, `Fees`, `Proofs/Accounts` | root namespace |
| h | 1649–2675 | `Warmup`, `Funding`, `Liquidation`, `Crank`, `Proofs/Keeper` | `KeeperLocal` |
| i | 2676–3692 | `Utilities`, `Trading`, `Vault`, `Proofs/Trading` | `Local` |

Every module is now imported from `ColadaEngine.lean` and builds in one environment
(`scripts/check.sh`). `tracecheck` links both dispatches (g + i, then h) natively; the separate
interpreted run is gone.

## Name clashes resolved (30)

| clash | resolution |
|---|---|
| `touch_account_for_force_realize`, `touch_account_for_liquidation` (g `Fees`, h `Liquidation`) | g keeps the root names (it owns line 1340/1362); h's `EngM` versions are `KeeperLocal.*` |
| `Local.{is_used, set_pnl, set_capital, signed_residual, haircut_ratio, effective_pos_pnl, set_current_slot_monotonic, warmup_cap_for, pay_fee_debt_from_capital, settle_maintenance_fee}` (h `Warmup`/`Liquidation`, i `Utilities`/`Trading`) | `Local.*` is i's; h's whole local namespace is `KeeperLocal` |
| 14 lemmas of `Proofs/Keeper` that share a root name with `Proofs/Accounts` (`acct_WF`, `set_pnl_WF`, `gc_scan_WF`, …, `i128_checked_add_some`) | h's are `KeeperLocal.*` (statements unchanged: they are about h's helpers) |
| 6 lemmas of `Proofs/Trading` that share a root name with `Proofs/Accounts` (`u128_sat_add_eq`, `u128_sat_add_le`, `u128_sat_sub_le`, `mul_u128_le`, `check_inflow_ok`, `is_used_lt`) | i's are `Local.*` (statements unchanged; the two sides differ in binders or in `≤ U128_MAX` vs `< 2^128`) |

The 20 h helpers whose `Local.*` name was not taken by i keep that name as an alias (`export`):
`acct setAcct clear_used effective_max_funding_rate_bps_per_slot validate_funding_rate
settle_warmup_to_capital payDebt account_equity_mtm_at_oracle is_above_margin_bps_mtm
is_above_maintenance_margin_mtm charge_maintenance settle_maintenance_fee_best_effort_for_crank
avail_gross_of settle_warmup_to_capital_for_crank free_slot usedWord accountAt isDust gc_scan
garbage_collect_dust`.

Names that changed meaning (a branch that imported h and wrote one of these gets i's copy,
proven equal below except the last): `Local.is_used`, `Local.set_pnl`, `Local.set_capital`,
`Local.signed_residual`, `Local.haircut_ratio`, `Local.effective_pos_pnl`,
`Local.set_current_slot_monotonic`, `Local.warmup_cap_for`, `Local.pay_fee_debt_from_capital`,
`Local.settle_maintenance_fee` (h: `EngM Nat`, i: `Result (RiskEngine × Nat)`).

## Copies proven equal (`Percolator/Proofs/Copies.lean`)

Every statement is about the definitions the trace replay runs. Theorem names are in the root
namespace on purpose: a theorem named `Local.X_copy_eq` opens `Local` in its own statement, so
`@X` there would mean `Local.X` and the equality would be `Local.X = Local.X`.

| Rust | copies | theorem | status |
|---|---|---|---|
| `self.accounts[i]` | `Local.acc` / `acct` | `local_acc_eq_acct` | proven |
| `self.accounts[i] = a` | `Local.setAcc` / `setAcct` | `local_setAcc_eq_setAcct` | proven |
| field update | `Local.modAcc` | `local_modAcc_eq` | proven |
| `colada.rs:836` `is_used` | KeeperLocal / root / Local | `keeper_is_used_copy_eq`, `local_is_used_copy_eq`, `keeper_local_is_used_copy_eq` | proven |
| `:851` `clear_used` | KeeperLocal (`Array.modify`) / root | `keeper_clear_used_copy_eq` | proven |
| `:894` `set_pnl` | KeeperLocal / root / Local | `keeper_set_pnl_copy_eq`, `local_set_pnl_copy_eq`, `keeper_local_set_pnl_copy_eq` | proven |
| `:909` `set_capital` | KeeperLocal / root / Local | `keeper_…`, `local_…`, `keeper_local_set_capital_copy_eq` | proven |
| `:938` `haircut_ratio` | KeeperLocal / root / Local | `keeper_…`, `local_…`, `keeper_local_haircut_ratio_copy_eq` | proven |
| `:959` `signed_residual` | KeeperLocal / root / Local | three theorems | proven |
| `:971` `effective_pos_pnl` | KeeperLocal / root / Local | three theorems | proven |
| `:685` `effective_max_funding_rate_bps_per_slot` | KeeperLocal / root | `keeper_…_copy_eq` | proven |
| `:693` `validate_funding_rate` | KeeperLocal / root | `keeper_validate_funding_rate_copy_eq` | proven |
| `:701` `validate_exec_price_deviation` | Local / root | `local_validate_exec_price_deviation_copy_eq` | proven |
| `:711` `set_current_slot_monotonic` | KeeperLocal / root / Local | three theorems | proven |
| `:720` `warmup_cap_for` | KeeperLocal / root / Local | three theorems | proven |
| `:1030` `check_inflow` | Local / root | `local_check_inflow_copy_eq` | proven |
| `:1205–1240` fee charge | `KeeperLocal.charge_maintenance` / `charge_maintenance_fee` | `keeper_charge_maintenance_copy_eq` | proven |
| `:1257` `settle_maintenance_fee_best_effort_for_crank` | KeeperLocal / root | `keeper_…_copy_eq` | proven |
| `:1319` `pay_fee_debt_from_capital` | KeeperLocal / root / Local | three theorems | proven |
| `:1355` `avail_gross_of` | KeeperLocal / root | `keeper_avail_gross_of_copy_eq` | proven |
| `:1546` `free_slot` | KeeperLocal / root | `keeper_free_slot_copy_eq` | proven |
| `:1654`, `:1665` staleness gates | Local / root (`Crank`) | `local_require_fresh_crank_copy_eq`, `local_require_recent_full_sweep_copy_eq` | proven |
| `:1910` `mark_pnl_for_position` | Local / root (`Liquidation`) | `local_mark_pnl_for_position_copy_eq` | proven |
| `:2354` `update_warmup_slope` | Local / root (`Warmup`) | `local_update_warmup_slope_copy_eq` | proven |
| `:2892` `account_equity_mtm_at_oracle` | KeeperLocal (list `payDebt`) / root (`payDebt3`) | `keeper_account_equity_mtm_at_oracle_copy_eq` | proven |
| `:2924` `is_above_margin_bps_mtm` | KeeperLocal / root (`Trading`) | `keeper_is_above_margin_bps_mtm_copy_eq` | proven |
| `:2941` `is_above_maintenance_margin_mtm` | KeeperLocal / root | `keeper_is_above_maintenance_margin_mtm_copy_eq` | proven |

## `Arith` against `I128.lean` (18 links)

`link_i128_{sat_add, sat_sub, sat_mul, sat_neg, sat_abs, unsigned_abs, checked_add, checked_sub,
checked_mul, checked_div}` and `link_u128_{sat_add, sat_mul, checked_add, checked_mul,
checked_div, wrapping_add}` hold for every input. `link_u128_sat_sub` and `link_u128_checked_sub`
need the minuend to be a `u128` (`a ≤ U128_MAX`, true of every stored amount). Without it they
differ: `u128_sat_sub (2^128) 0 = 2^128 − 1` but `U128.saturatingSub (2^128) 0 = 2^128`;
`u128_checked_sub (2^128) 0 = none` but `U128.checkedSub (2^128) 0 = some (2^128)`.
Not linked: `i128_wrapping_add` / `I128.wrappingAdd` (two formulations of the two's-complement
wrap; not attempted to the end).

## Open

Same type, equal on the 20,012 replayed steps (both copies run against the Rust), not yet
proven for all inputs. Each was tried with `simp only` on both bodies; what is left is a
`do`-block in `Except` on one side against nested `match`es on the other, which needs a
case split per `Option`:

* `@Local.settle_account_funding = @settle_account_funding` (`colada.rs:2479`)
* `@Local.touch_account = @touch_account` (`:2523`; follows from the previous one, proven
  modulo it)
* `@Local.settle_mark_to_oracle = @settle_mark_to_oracle` (`:2539`)
* `@KeeperLocal.settle_warmup_to_capital = @settle_warmup_to_capital` (`:3490`)
* `@Local.maintenanceFeeCharge = @charge_maintenance_fee` (one combined field write against two
  successive writes; stuck on the out-of-bounds case `default.fee_credits`)

Different types, so stated through `EngM.exec` / `toplevel`; not attempted:

* `KeeperLocal.settle_maintenance_fee` (`EngM`, keeps the state written before
  `Undercollateralized`) against `Local.settle_maintenance_fee` and the root model with
  `is_above_mm := is_above_maintenance_margin_mtm`.
* `touch_account_full` (`EngM`, `Liquidation.lean`) against `Local.touch_account_full` (`Result`).
* `KeeperLocal.touch_account_for_force_realize` / `_for_liquidation` (`EngM`) against the root
  models with their function arguments instantiated.
* `KeeperLocal.gc_scan` / `garbage_collect_dust` (`EngM`) against the root models. Not equal
  for every input: h panics when `used[block]` or `accounts[idx]` is past the end, g reads `0`
  / `default`. Equal under `used.size ≥ ⌈M/64⌉ ∧ accounts.size ≥ M` (the masked index is `< M`),
  which every engine built by `RiskEngine.new` satisfies.
* `KeeperLocal.settle_warmup_to_capital_for_crank` against the root model with the adapter
  `fun e i => StResult.ofResult e ((settle_warmup_to_capital M e i).map (·, ()))`.

## Still duplicated, and why

No copy was deleted. The `KeeperLocal` copies that are equal by `rfl` (same text) could be
replaced by the root ones, but `Proofs/Keeper` (4,520 lines) unfolds them by name; switching
`Warmup` to import `Accounts`/`Fees` and dropping them is the next step, with the trace replay
as the regression test. The `Local` copies are written with `acc`/`modAcc`; `Proofs/Trading`
and the Kani branches use those lemmas, so they stay, linked by the theorems above.

## Axioms

`#print axioms` for every theorem of `Proofs/Copies.lean`: 31 use none; the others use only
`propext`, `Classical.choice`, `Quot.sound` (from `simp`/`omega`/`funext`). No `sorry`,
`native_decide`, `bv_decide`.

## Differences found between copies

None. Every pair compared is equal on all inputs (or, for `u128` subtraction, on all `u128`
inputs); the only input-dependent difference is the out-of-bounds read in `gc_scan` above, which
no engine of the right size reaches.
