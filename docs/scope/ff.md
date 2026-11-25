# Scope FF — Kani harnesses 111, 117–122 of `percolator/tests/kani.rs`

Lean: `ColadaEngine/Percolator/Kani/FinalFF.lean` (120, 121, the shared checker),
`FinalFF2.lean` (111), `FinalFF3.lean` (119, steps 1–2), `FinalFF4.lean` (122, low oracles); namespace `ColadaEngine.Percolator.Kani`.
Model: `execute_trade` (`Trading.lean`), `keeper_crank` (`Crank.lean`), `deposit`, `add_user`,
`add_lp`, `RiskEngine.new`, `recompute_aggregates`, as integrated on main.

## Method

These harnesses build their engine from concrete values. The whole harness (setup, operations,
assertions) is run by Lean's kernel on the executable model (`decide +kernel`, no
`native_decide`: the kernel itself reduces the model, no compiled code is trusted). The
assertion checked is `CanonInv 4 e` (`Kani/Part2Q3.lean`, Kani's `canonical_inv`), through a
decidable sufficient condition proven sound once:

- `freeWalk`, `freeWalk_chain`: walking `next_free` produces the `FreeChain` witness.
- `CanonParts`, `canonCheck`, `canonCheck_sound`: every conjunct of `SlabInv`, `CrankBounds`
  and `PerAccountInv` (the per-account clause read over `i < M`, which `is_used_lt` justifies);
  `canonCheck M e = true → CanonInv M e`.
- `okCanon_sound`, `isUndercollateralized_sound`, `allFrom_sound` (finite enumeration).

`MAX_ACCOUNTS = 4`: the value `kani.rs` is compiled with (`colada.rs:28`, `#[cfg(kani)]`) and
the `max_accounts` of `test_params` (`kani.rs:43`); Kani's S0 clause (`params.max_accounts =
MAX_ACCOUNTS`, part of `CanonInv`) holds for these states only when `MAX_ACCOUNTS = 4`.

## Harnesses

| # | Rust (kani.rs) | Lean specification | Theorems | Status | Kani harness settled |
|---|---|---|---|---|---|
| 111 | kani.rs:6019 | `h111Pre`, `h111Check`, `keeper_crank` | `kani111_crank_with_fees_preserves_inv`, `h111Check_all`, `h111Check_sound`, `h111_c0`…`h111_c24` (FinalFF2) | proven for every value (`fee_credits ∈ (−500, 500)`, the harness's own assumption, enumerated in 25 chunks) | `proof_gap1_crank_with_fees_preserves_inv` |
| 117 | kani.rs:6233 | — | — | open | `proof_gap3_conservation_trade_entry_neq_oracle` |
| 118 | kani.rs:6296 | — | — | open | `proof_gap3_conservation_crank_funding_positions` |
| 119 | kani.rs:6354 | `h119Deposits`, `h119Open` | `kani119_inv_after_deposits`, `kani119_inv_after_open` (FinalFF3) | partly proven (steps 1–2) | `proof_gap3_multi_step_lifecycle_conservation` |
| 120 | kani.rs:6417 | `h120Setup`, `h120Trade` | `kani120_min_price`, `kani120_standard_price`, `kani120_max_price` (FinalFF) | proven for every value (no symbolic input) | `proof_gap4_trade_extreme_price_no_panic` |
| 121 | kani.rs:6485 | `h121Setup`, `h121Trade` | `kani121_min_size`, `kani121_half_max_size_refused`, `kani121_max_size_refused` (FinalFF) | proven for every value (no symbolic input) | `proof_gap4_trade_extreme_size_no_panic` |
| 122 | kani.rs:6552 | `PartialFillDiffPriceMatcher`, `h122Setup`, `h122Trade` | `kani122_low_oracle_refused`, `execute_trade_pfdp_refused`, `deviation_refused` (FinalFF4) | partly proven (oracle ∈ [500 000, 999 000]: the trade is refused, every size) | `proof_gap4_trade_partial_fill_diff_price_no_panic` |

What each proven theorem states:

- 111: for every `fee_credits` in `(−500, 500)`: the deposits and the opening trade succeed, the
  pre-state satisfies `CanonInv 4` (Kani's pre-crank assertion), the crank at slot 150 succeeds,
  and after it `CanonInv 4`, Kani's `conservation_fast_no_funding` (`conservationFast`, the
  solvent flag of `signed_residual`) and `last_crank_slot > 50` hold. Stronger than the harness:
  the crank's success is proven, not assumed.
- 120: each of the three trades (price 1, 10^6, `MAX_ORACLE_PRICE`) succeeds and leaves
  `CanonInv 4`. Stronger than the harness (`if r.is_ok()`): success is proven.
- 121: the trade of size 1 succeeds and leaves `CanonInv 4`; the trades of `MAX_POSITION_ABS/2`
  and `MAX_POSITION_ABS` return `Undercollateralized` (exactly), so the harness's INV branch is
  not reached for them.
- 122: for every oracle in `[500 000, 999 000]` and every size, the trade is not `Ok` (the fill
  price `oracle − 100 000` deviates by `⌊10^9 / oracle⌋ ≥ 1 001` bps > 1 000), so Kani's
  assertion branch is never reached there; `execute_trade_pfdp_refused` holds for every state.
- 119: both deposits succeed with `CanonInv 4` ("INV after deposits"), and the opening trade
  succeeds with `CanonInv 4` ("INV after open trade").

## Open

- **122, oracle ∈ [999 001, 1 500 000]** (≈ 2.3·10^8 inputs with the sizes): the trade succeeds
  (checked by evaluation at oracle 999 001, size 100) and needs the general trade theorem below.
- **117** (oracle_1, oracle_2 ∈ [8·10^5, 1.2·10^6], size ∈ [50, 200]: ≈ 2.4·10^13 inputs),
  **122** (oracle ∈ [5·10^5, 1.5·10^6], size ∈ [50, 500]), **119 steps 3–4** (oracle_2 ∈
  [9.5·10^5, 1.05·10^6], rate ∈ (−10, 10)) and **118** (oracle_2 ∈ [9·10^5, 1.1·10^6],
  rate ∈ (−50, 50)): too many inputs to enumerate in the kernel (≈ 10–40 ms per case measured on
  111), and no general theorem "a successful `execute_trade` / `keeper_crank` keeps `CanonInv`"
  exists yet (`r4.md`, `r5.md`: blocked on the `pnl_pos_tot` saturation bound through every
  `set_pnl`). Statement needed, for the trade:
  `CanonInv M e → (∀ writes, pnl_pos_tot + max(pnl, 0) ≤ u128::MAX) →
   execute_trade M m e l u now o size = .ok e' → CanonInv M e'`; for the crank, the same with
  `(keeper_crank M c now o r ap).exec e = (.ok _, e')`.
- 118 / 119 step 3: the `funding_rate` argument cannot move money in that crank:
  `accrue_funding` (`Funding.lean:27`, `colada.rs` accrue) uses the STORED rate
  (`funding_rate_bps_per_slot_last`, 0 in both harnesses) and only then stores the new one. A
  frame lemma "the crank's result does not depend on `funding_rate` except in the stored field"
  would leave only the oracle symbolic (2·10^5 values for 118); not attempted in the time box.
  The oracle itself still enters the state (mark-to-market PnL, `entry_price := oracle`), so a
  symbolic proof over it is needed either way.

## Axioms (`#print axioms`, scratch file under the lane TMPDIR)

| Theorem | Axioms |
|---|---|
| `kani120_min_price`, `kani120_standard_price`, `kani120_max_price`, `kani121_min_size`, `kani119_inv_after_deposits`, `kani119_inv_after_open`, `okCanon_sound`, `canonCheck_sound` | propext, Quot.sound |
| `kani121_half_max_size_refused`, `kani121_max_size_refused` | propext |
| `kani111_crank_with_fees_preserves_inv` | propext, Classical.choice, Quot.sound |
| `allFrom_sound` | propext, Quot.sound |
| `kani122_low_oracle_refused` | propext, Classical.choice, Quot.sound |
| `execute_trade_pfdp_refused`, `deviation_refused` | propext, Quot.sound |
| `freeWalk_chain` | none |

No `sorry`, `native_decide`, `bv_decide`, `axiom`, `partial`, `unsafe`, `opaque`,
`implemented_by`. `decide +kernel` adds no axiom (the kernel reduces the model term itself).

## Differences found between the Rust and the earlier draft or the Kani statements

- 120/121/111: the harnesses assert the invariant only `if result.is_ok()`; the Lean theorems also
  prove the operations succeed (except the two refused 121 trades, whose refusal is proven).
- 121: the trades at `MAX_POSITION_ABS/2` and `MAX_POSITION_ABS` are refused `Undercollateralized`
  (initial margin 10 % of a notional of 5·10^19 and 10^20, capital 10^18), proven exactly.
- 120 at price 1: the notional `100 · 1 / 10^6` floors to 0, so `tradeFee` (`Trading.lean:215`)
  charges no fee and insurance stays 10 000; at 10^6 the fee is 1, at 10^15 it is 10^8.
- 122: the price-deviation check floors `diff · 10 000 / oracle`, so a fill 100 000 below the
  oracle passes for every oracle ≥ 999 001 (deviation 1 000 bps after flooring, actual
  1.0009 %), not only from 10^6 as the 10 % reading suggests.
- 118/119: the symbolic `funding_rate` of the harness does not reach any account in the crank it
  is passed to (it is stored for the next interval), so these harnesses exercise funding
  settlement only with a zero index move.
