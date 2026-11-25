# Trace check: the Lean model of the Percolator state machine against the Rust

`percolator-vectors` (`diff/`, format in `docs/TRACES.md`) runs the Rust engine
(`colada-engine/percolator`, commit `5a45cbd`) and writes per-function vectors and state-machine
traces. `tracecheck` reads them and runs the Lean model on the same inputs. A step agrees when
the model returns the same outcome (`ok` value, `err` variant, or a panic) and the same complete
engine state, field by field.

```
scripts/trace-check.sh DIR              # check the files already in DIR
scripts/trace-check.sh DIR --generate   # first generate 20,000 trace steps into DIR (cargo, offline)
lake build tracecheck && .lake/build/bin/tracecheck DIR
```

Keep `DIR` outside the repository. 20,000 steps plus the vector files take about 400 MB.

## What is checked

| input | model | comparison |
|---|---|---|
| `percolator.I128.*`, `percolator.U128.*` | `Percolator/I128.lean` (meaning over `Int`/`Nat`) AND `Percolator/I128Limbs.lean` (`I128Bpf`/`U128Bpf`, the deployed `[lo, hi]` halves) | each vector against both; it mismatches if either differs |
| `percolator.RiskEngine.*`, `percolator.Account.*`, `percolator.AccountKind.*` | the model's readers. `self` gives only the fields the reader reads. Every other field is zero. | the `ok` value / `err` variant / panic |
| `percolator.trace.*` | the model's operations, starting from `RiskEngine.new` or from `init_in_place` on an all-zero engine | outcome, and the complete state after the step |

Trace replay, per step:

* The model's operation runs on the model state with the step's `args`. In `execute_trade`, the
  matcher is scripted: it returns the step's `fill` whatever it is asked.
* `err` / `panic`: the runtime rolls the instruction back. The model's state after a failure is
  its state before the step, so it is compared with the rolled-back Rust state. Where the model
  exposes the state it reached before failing (the `EngM` operations of `wt/h`, and
  `accrue_funding_with_rate`), that state is also compared with the `rolled_back_state_differed`
  flag.
* A `panic` step agrees only if the model panics too. `set_pnl` / `set_capital` panic for
  `idx ≥ MAX_ACCOUNTS` (an out-of-bounds index), which the model does not otherwise state.
* State comparison: every field of `RiskEngine` and every field of every account slot. The
  sparse `next_free` / `accounts` of the trace are decoded first. The first 40 differing fields
  are printed with both values.
* After every step, the replay continues from the Rust state decoded into the model. That is the
  model's own state when the step agreed. After a divergence it resynchronises, so one
  divergence does not hide the next ones.
* `view.*` steps compare the reader's outcome. The state is unchanged.

Output: one line per vector file (`vector <file> <count> <mismatches>`, or `not_wired`). Then
`op steps ok result_mismatch state_mismatch not_wired` per op and per view, the first 5
divergences in full, and a final line:

```
ops=<n>/30 steps=<n> result_mismatches=<n> state_mismatches=<n> vector_files=<n>/<n> vector_mismatches=<n> not_wired=<list>
```

Every divergence is also printed on stderr, one line each. The exit code is non-zero on any
mismatch or decoding error. An op with no model is `not_wired`, never skipped silently.

## Two runs: why

The three model branches do not compile into one Lean environment yet:

* `touch_account_for_force_realize` and `touch_account_for_liquidation` are defined both in
  `Fees.lean` (`wt/g`) and in `Liquidation.lean` (`wt/h`).
* `Warmup.lean`/`Liquidation.lean` (`wt/h`) and `Utilities.lean`/`Trading.lean` (`wt/i`) both
  define these helpers in `ColadaEngine.Percolator.Local`: `is_used`, `set_pnl`, `set_capital`,
  `signed_residual`, `haircut_ratio`, `effective_pos_pnl`, `set_current_slot_monotonic`,
  `warmup_cap_for`, `pay_fee_debt_from_capital`, `settle_maintenance_fee`.

So `tracecheck` (native, `TraceCheck.lean`) links `wt/g` + `wt/i`
(`DiffPercolator/Ops.lean`). The `wt/h` operations (`keeper_crank`, `liquidate_at_oracle`,
`accrue_funding`, `set_funding_rate_for_next_interval`, `accrue_funding_with_rate`, and their own
`update_warmup_slope`, `touch_account`, `settle_mark_to_oracle`, `touch_account_full`) go through
the same replay code (`DiffPercolator/Replay.lean`), with the dispatch `DiffPercolator/OpsH.lean`,
run by the interpreter (`lake env lean --run ColadaEngine/DiffPercolator/RunH.lean DIR`, about
460 MB). In the native run, `update_warmup_slope`, `touch_account`, `settle_mark_to_oracle` and
`touch_account_full` use the `wt/i` copies in `Local` (`Utilities.lean`, `Trading.lean`), so both
copies are checked. Once the names are disjoint, `Ops.lean` can import `Crank` and dispatch to
`applyOpH` / `applyViewH`, and the second run goes away.

Two `wt/g` operations take a function argument for something defined elsewhere.
`settle_maintenance_fee` gets `is_above_maintenance_margin_mtm` (`Trading.lean`), and
`close_account` gets `Local.touch_account_full` (`Trading.lean`).

## Not checked

* `matcher_called` (`execute_trade`): the model does not say whether it called the matcher.
* `rolled_back_state_differed` for operations whose model returns only `Result` (on an error the
  model returns no state).
* The Kani build (`MAX_ACCOUNTS = 4`), which is not buildable outside Kani.

## Production account count

The model and the vector checker take `MAX_ACCOUNTS` from each file's header, so the same
executable checks a production build (`MAX_ACCOUNTS = 4096`, 29 operations: `add_fee_credits`
does not exist there):

```bash
(cd diff && cargo build --release --no-default-features --bin percolator-vectors)
diff/target/release/percolator-vectors --out D4096 --steps 2000
.lake/build/bin/tracecheck D4096
```

A 2,000-step run (about 260 MB of traces, each step records 4096 accounts) replays with no
mismatch.
