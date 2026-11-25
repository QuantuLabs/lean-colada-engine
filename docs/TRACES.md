# Percolator vectors and state-machine traces

`diff/src/percolator*.rs` (binary `percolator-vectors` of the `diff/` crate) drives
`colada-engine/percolator` (crate `colada`, commit `5a45cbd`): per-function vectors for
`percolator/src/i128.rs` and for the pure readers of `colada.rs`, and traces of the
`RiskEngine` state machine. A Lean checker replays each trace and must reproduce every `out`
and every `state`, bit for bit.

```
CARGO_NET_OFFLINE=true cargo build --release --offline --manifest-path diff/Cargo.toml
diff/target/release/percolator-vectors                       # 20,000 vectors/function + 200,000 trace steps into diff/vectors/
diff/target/release/percolator-vectors --steps 2000000       # more trace steps
diff/target/release/percolator-vectors --count 200000 --no-traces
diff/target/release/percolator-vectors --only I128.          # vector files whose name contains the text
diff/target/release/percolator-vectors --sample diff/sample  # refresh diff/sample/percolator.* + PERCOLATOR_COVERAGE.md
```

`--out DIR` changes the output folder. 200,000 steps take about 1.3 GB.

## MAX_ACCOUNTS

| build | MAX_ACCOUNTS | how |
|---|---|---|
| default | 64 | `diff` feature `percolator-64` (on by default) enables the engine's `test` feature |
| production | 4096 | `--no-default-features` (the op `add_fee_credits` does not exist there and is not drawn) |
| Kani | 4 | not buildable here: `MAX_ACCOUNTS = 4` only under `cfg(kani)`, which also needs the `kani` crate (`extern crate kani`) and swaps `I128`/`U128` for a different representation |

Every header carries `max_accounts`.

## Values

As in `docs/VECTORS.md`: integers are decimal strings; `bool` is `true`/`false`; `()` is `null`.
In addition: `[u8; 32]` is ONE lowercase hex string of 64 characters; `Option<T>` is `null` or
`T`; `Ordering` is `"Less"`/`"Equal"`/`"Greater"`; a tuple is an array. Outcomes are
`{"ok": V}`, `{"err": "RiskErrorVariant"}`, `{"panic": "message before the first ."}`.

## Per-function vectors

`percolator.<Type>.<function>.jsonl`, header
`{"seed","function","engine_commit","max_accounts","count"}` then `{"in": {...}, "out": ...}`.

`I128.*` and `U128.*`: every inherent function, every trait method, the constants (`consts`,
`default`). Inputs `self` (the value inside), `rhs` (`i128`/`u128`, or the other operand's value for
`*_i128`/`*_u128`/`add_I128`/... taking `I128`/`U128`), `val`. Outputs: the resulting value
(`set`, `add_assign_*`: the value after the call). `fmt_debug`/`fmt_display`: the string.
`div_*` with `rhs = 0` panics `attempt to divide by zero`; `I128.mul_i128` exists only in the
non-Kani representation. `Clone`/`Copy`/`PartialEq` are derived (`eq` is covered).

`RiskEngine.*` readers: `self` lists ONLY the fields the function reads, by Rust path
(`"insurance_fund.balance"`, `"params.maintenance_margin_bps"`); every other field is
irrelevant. `account` lists only the `Account` fields read. Files: `mark_pnl_for_position
{pos,entry,oracle}`, `signed_residual {vault,c_tot,insurance}` -> `[solvent, abs]`,
`haircut_ratio` -> `[h_num,h_den]`, `effective_pos_pnl {pnl}`, `effective_equity`,
`withdrawable_pnl`, `compute_liquidation_close_amount {oracle_price}` -> `[close_abs, is_full]`,
`account_equity`, `account_equity_mtm_at_oracle`, `is_above_margin_bps_mtm {bps}`,
`is_above_maintenance_margin_mtm`, `require_fresh_crank {now_slot}`,
`require_recent_full_sweep {now_slot}`, `risk_reduction_threshold`, `is_used {used, idx}`,
`new {params}` -> `{params (sanitized), max_crank_staleness_slots}` or panic (the two
`assert!`s of `sanitize_params`), `init_in_place {params, nonzero}` run on an all-zero engine where
`nonzero` is `null` or `{field, index}` naming one of the 16 checked fields set non-zero
(`used`: bit `index%64` of word `index%words`; `next_free[index]` = 1; others: 1, or -1 for the
signed fields). `Account.is_lp/is_user/has_valid_kind {kind}`, `AccountKind.as_u8 {self}`.

## Trace files

`percolator.trace.<seed>.jsonl`. `seed` = FNV-1a 64 of `percolator.trace.<mix>.<k>` and seeds the
xorshift64 generator of `docs/VECTORS.md`.

Line 1, header: `{"seed","engine_commit","max_accounts","mix","init","params","steps"}`.
`mix`: `a_uniform` (uniform ops, edge arguments 15 %), `b_realistic` (fund LPs and users, trade,
crank before staleness, oracle random walk with 3 % jumps of up to 20 %, funding, liquidate,
withdraw, close; no test setters), `c_stress` (edge arguments 35 %, prices near 1 or
`MAX_ORACLE_PRICE`, slot jumps past staleness / warmup / 31,536,000, slab full),
`d_directed` (60 % of draws among methods with an outcome not yet seen).
`init`: `new` or `init_in_place` (on an all-zero engine).

Line 2, step 0: `{"step":"0","op":"new"|"init_in_place","args":{"params":...},"out":...,"rolled_back_state_differed":false,"state":S}`.

Lines 3..: `{"step":"n","op":OP,"args":{...},"out":OUT,["matcher_called":bool,]"rolled_back_state_differed":bool,"state":S}`.

- On `err` or `panic` the engine is restored to its state before the call (a failed instruction
  is rolled back), so `state` equals the previous state; `rolled_back_state_differed` tells
  whether the Rust had changed anything before failing. A checker must compare the rolled-back
  state only, and may check its own pre-failure mutations against the flag.
- `op` starting with `view.` is a `&self` reader: no `rolled_back_state_differed`, no `state`
  (unchanged).
- `matcher_called` appears only for `execute_trade`.

### Mutating ops (every public `&mut self` method) and their `args`

| op | args (Rust names, types) | ok |
|---|---|---|
| init_in_place | params: RiskParams | null |
| set_pnl | idx: usize, new_pnl: i128 | null (panics if idx >= MAX_ACCOUNTS) |
| set_capital | idx: usize, new_capital: u128 | null (same) |
| recompute_aggregates | - | null |
| add_user | fee_payment: u128 | u16 |
| add_lp | matching_engine_program: [u8;32], matching_engine_context: [u8;32], fee_payment: u128 | u16 |
| settle_maintenance_fee | idx: u16, now_slot: u64, oracle_price: u64 | u128 |
| set_owner | idx: u16, caller: [u8;32], owner: [u8;32] | null |
| set_reserved_pnl | idx: u16, reserved_pnl: u64 | null |
| deposit_fee_credits | idx: u16, amount: u128, now_slot: u64 | null |
| add_fee_credits | idx: u16, amount: u128 | null (64-account build only) |
| set_risk_reduction_threshold | new_threshold: u128 | null |
| close_account | idx: u16, now_slot: u64, oracle_price: u64 | u128 |
| garbage_collect_dust | - | u32 |
| keeper_crank | caller_idx: u16, now_slot: u64, oracle_price: u64, funding_rate_bps_per_slot: i64, allow_panic: bool | CrankOutcome object, Rust field names |
| liquidate_at_oracle | idx: u16, now_slot: u64, oracle_price: u64 | bool |
| update_warmup_slope | idx: u16 | null |
| accrue_funding | now_slot: u64, oracle_price: u64 | null |
| set_funding_rate_for_next_interval | new_rate_bps_per_slot: i64 | null |
| accrue_funding_with_rate | now_slot: u64, oracle_price: u64, funding_rate_bps_per_slot: i64 | null |
| touch_account | idx: u16 | null |
| settle_mark_to_oracle | idx: u16, oracle_price: u64 | null |
| touch_account_full | idx: u16, now_slot: u64, oracle_price: u64 | null |
| deposit | idx: u16, amount: u128, now_slot: u64 | null |
| withdraw | idx: u16, amount: u128, now_slot: u64, oracle_price: u64 | null |
| execute_trade | lp_idx: u16, user_idx: u16, now_slot: u64, oracle_price: u64, size: i128, fill, fill_kind | null |
| settle_loss_only | idx: u16 | null |
| settle_warmup_to_capital | idx: u16 | null |
| top_up_insurance_fund | amount: u128 | bool |
| advance_slot | slots: u64 | null |

`execute_trade`: the `MatchingEngine` is scripted: whenever the engine calls `execute_match`, it
returns `fill` (`{"ok":{"price":u64,"size":i128}}` or `{"err":"Variant"}`), whatever its
arguments. `fill_kind` is informative only: `honest` (price within `max_exec_deviation_bps`,
same sign, |size| <= requested), `zero_size`, `wrong_sign`, `oversize`, `price_zero`,
`price_above_max`, `price_out_of_band`, `size_min`, `size_above_max`, `matcher_error`.

### Views (`view.*`, readers on the current state)

`is_used {idx: usize}`, `haircut_ratio {}`, `effective_pos_pnl {pnl}`, `effective_equity {idx}`,
`withdrawable_pnl {idx}`, `compute_liquidation_close_amount {idx, oracle_price}`,
`account_equity {idx}`, `account_equity_mtm_at_oracle {idx, oracle_price}`,
`is_above_margin_bps_mtm {idx, oracle_price, bps}`, `is_above_maintenance_margin_mtm {idx, oracle_price}`,
`require_fresh_crank {now_slot}`, `require_recent_full_sweep {now_slot}`,
`risk_reduction_threshold {}`, `check_conservation {oracle_price}`. `idx` here is always
`< MAX_ACCOUNTS` and the reader gets `&accounts[idx]` (used or not).

### State `S` (every field of `RiskEngine`, in declaration order)

`vault`, `insurance_fund {balance, fee_revenue}`, `params {warmup_period_slots,
maintenance_margin_bps, initial_margin_bps, trading_fee_bps, max_accounts,
max_exec_deviation_bps, new_account_fee, risk_reduction_threshold, maintenance_fee_per_slot,
max_crank_staleness_slots, max_funding_rate_bps_per_slot, liquidation_fee_bps,
liquidation_fee_cap, liquidation_buffer_bps, min_liquidation_abs}`, `current_slot`,
`funding_index_qpb_e6`, `last_funding_slot`, `funding_rate_bps_per_slot_last`,
`last_crank_slot`, `max_crank_staleness_slots`, `total_open_interest`, `c_tot`, `pnl_pos_tot`,
`liq_cursor`, `gc_cursor`, `last_full_sweep_start_slot`, `last_full_sweep_completed_slot`,
`crank_cursor`, `sweep_start_idx`, `lifetime_liquidations`, `lifetime_force_realize_closes`,
`net_lp_pos`, `lp_sum_abs`, `lp_max_abs`, `lp_max_abs_sweep`, `used` (the `BITMAP_WORDS`
words), `num_used_accounts`, `next_account_id`, `free_head`,
`next_free` (SPARSE: `[[i, next_free[i]], ...]` for every `i` where `next_free[i]` differs from
its initial value `i+1`, or `65535` for the last slot),
`accounts` (SPARSE: every slot that is used OR differs from the empty account, ascending, each
`{idx, account_id, capital, kind, pnl, reserved_pnl, warmup_started_at_slot,
warmup_slope_per_step, position_size, entry_price, funding_index, matcher_program,
matcher_context, owner, fee_credits, last_fee_slot}`; every other slot is the empty account:
all zero, kind 0).

Coverage of every op outcome, the methods that mutate before failing, the panics and the
harness's own invariant checks are in `diff/sample/PERCOLATOR_COVERAGE.md`.
