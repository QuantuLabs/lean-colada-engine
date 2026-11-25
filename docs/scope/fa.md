# Scope FA: final round, Kani harnesses 3 11 23 29 30 37 42 43 44 45 (part 1)

Rust: `percolator/tests/kani.rs` and `percolator/src/colada.rs` of the public crate at 5a45cbd.

| # | Harness | Rust function (file:line) | Lean specification | Theorems (file) | Status | Hypotheses beyond the harness's own |
|---|---|---|---|---|---|---|
| 42 | `proof_fee_credits_never_inflate_from_settle` (kani.rs:2215) | `settle_maintenance_fee` colada.rs:1190 | `settle_maintenance_fee`, `charge_maintenance_fee` (Fees.lean) | `fee_credits_never_inflate_flat`, `settle_flat_ok`, `due_lt` (Kani/FinalFA1.lean); reuses `fee_credits_never_inflate` (Part1P2) | proven under a stated hypothesis: `maintenance_fee_per_slot < 2^63` | `hfee` (the harness: fee 1); `hc0` credits ≥ 0 (the harness: 0) |
| 43 | `proof_settle_maintenance_deducts_correctly` (kani.rs:2246) | `settle_maintenance_fee` colada.rs:1190 | same | `settle_maintenance_deducts_flat`, `charge_keeps` (Kani/FinalFA1.lean); reuses `settle_maintenance_deducts_exactly` (Part1P2) | proven under a stated hypothesis: `maintenance_fee_per_slot < 2^63` | `hfee`; `hins` insurance + capital ≤ u128::MAX (conservation) |

Every assertion of 42 and 43 is stated: success (`unwrap()`/`is_ok()`, from `settle_flat_ok`: a used, flat slot never fails), the
returned amount (= `fee · dt`), `last_fee_slot == now` (`charge_keeps`), capital − due, insurance + due, credits 0 (43) and
credits never rise (42). The lane-P2 hypothesis `fee · elapsed < 2^127` is now derived from the parameter bound
`maintenance_fee_per_slot < 2^63` and the elapsed time being a `u64` (`u64_sat_sub_lt`, `due_lt`).

## Open

## Axioms

| Theorem | `#print axioms` |
|---|---|
| `u64_sat_sub_lt`, `due_lt`, `settle_flat_ok` | propext, Quot.sound |
| `charge_keeps` | propext |
| `fee_credits_never_inflate_flat`, `settle_maintenance_deducts_flat` | propext, Classical.choice, Quot.sound |

No `bv_decide`, no `native_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- 42/43: the harnesses run with `maintenance_fee_per_slot = 1`. The statements need the per-slot fee below `2^63`
  (so that `fee · dt`, `dt` a `u64`, fits the signed cast of `colada.rs:1218`); the crate does not bound this parameter
  itself, so the bound is a stated hypothesis on the market's parameters.
- 42: with pre-existing fee debt (credits < 0) the settlement repays debt from capital and the credits move toward 0; the
  general form is `fee_credits_never_inflate` (credits' ≤ max(credits, 0)); the harness's literal form needs credits ≥ 0.
