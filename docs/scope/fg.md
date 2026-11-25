# Scope FG — Kani harnesses 125, 126, 127, 138, 145, 146, 147 (final round)

About the integrated model (`Percolator/Fees.lean` for `deposit_fee_credits`) and wt/i's trade
model (`Percolator/Trading.lean`, `Local` copies, equal to the integrated helpers by
`Proofs/Copies.lean`). Files: `Percolator/Kani/FinalFG.lean`, `FinalFGb.lean`, `FinalFGc.lean`,
`FinalFGd.lean`, `FinalFGe.lean`.

| # | Harness | Rust function | Lean specification | Theorems (file) | Status | Kani preconditions dropped | Hypotheses kept |
|---|---|---|---|---|---|---|---|
| 127 | proof_gap5_deposit_fee_credits_conservation (kani.rs:6819) | `colada.rs:1426` `deposit_fee_credits` | `deposit_fee_credits` (Fees.lean) | `deposit_fee_credits_deltas` (FinalFG) + `deposit_fee_credits_inv` (Proofs/Accounts) | proven | capital 10 000, vault 10 000, amount ≤ 10 000, MAX_ACCOUNTS = 4 | `SlabInv` before (Kani: `sync_engine_aggregates` + assumed conservation) |
| 125 | proof_gap5_fee_credits_trade_then_settle_bounded (kani.rs:6701), trade half | `colada.rs:2978` `execute_trade` | `execute_trade` (Trading.lean) | `execute_trade_fee_credits_up_none_due`, `settle_maintenance_fee_none_due`, `tradeSettle_up_none_due`, `tradeFill_up_none_due` (FinalFGb) | trade half proven for every fee rate (was: only rate 0); settle half proven before (`settle_maintenance_fee_no_mint`); conservation of the trade proven under `CommitCounted` (`execute_trade_conserved`, FinalFGe); `canonical_inv` aggregates/per-account clauses open → partly proven | fee rate 1, capitals, vault, trade size/price, MAX_ACCOUNTS | `now_slot ≤ last_fee_slot` for user and LP (harness: both opened/funded at slot 100, `colada.rs:1104, 1165`, trade at slot 100); prior credits an `i128` |
| 126 | proof_gap5_fee_credits_saturating_near_max (kani.rs:6766) | `execute_trade` | `execute_trade` | `execute_trade_fee_credits_up` (Part3R5) + `execute_trade_conserved` (FinalFGe) | credits proven (r5); conservation clause of `canonical_inv` proven under `CommitCounted`; aggregates/per-account clauses open → partly proven | credits = i128::MAX − 100, size 50, price 10⁶, capitals | r5's `maintenance_fee_per_slot = 0`; `CommitCounted` |
| 138 | proof_touch_account_full_preserves_inv (kani.rs:7327) | `colada.rs:2604` | `Local.touch_account_full` | unchanged (r3, r5) | partly proven (not reworked here) | — | — |
| 145 | proof_lifecycle_trade_then_touch_full_conservation (kani.rs:7682) | `execute_trade` → `accrue_funding` → `touch_account_full` ×2 | — | trade step: `execute_trade_conserved` (FinalFGe); touch step: `touch_account_full_preserves` (Part3R3b, single account) | partly proven: the trade keeps `c_tot + insurance ≤ vault` under `CommitCounted`; `accrue_funding` and the two touches as a chain, and the `canonical_inv` aggregates, open | deposits, oracle/funding ranges | `CommitCounted` |
| 146 | proof_lifecycle_trade_crash_settle_loss_conservation (kani.rs:7754) | `execute_trade` → `keeper_crank` → `settle_mark_to_oracle` → `settle_loss_only` | — | trade step: `execute_trade_conserved`; loss step: `settle_loss_only_conserved` (Proofs/Trading) | partly proven (trade step and last step); crank and chain open | deposits, crash range | `CommitCounted` |
| 147 | proof_lifecycle_trade_warmup_withdraw_topup_conservation (kani.rs:7813) | `execute_trade` ×2 → crank → warmup → withdraw → top-up | — | both trades: `execute_trade_conserved`; warmup: `settle_warmup_to_capital_conserved` (Proofs/Trading) | partly proven (both trades, the warmup step); crank, withdraw/top-up chain open | deposits, oracle range, amounts | `CommitCounted` |

## The conservation of `execute_trade` (shared by 122, 125, 126, 145–147)

`execute_trade_conserved` (FinalFGe): for every engine with `c_tot + insurance ≤ vault`,
`vault < 2^128`, `accounts.size = MAX_ACCOUNTS`, and the user's and the LP's capital disjoint parts
of `c_tot`, every matcher, size, price and slot, a successful trade keeps `c_tot + insurance ≤ vault`
and both capitals inside `c_tot`. `user ≠ LP` comes from `tradeChecks_ok`.

Built from:
- `MStep i` (FinalFGc): a step moving money only through account `i` (vault and other capitals
  fixed, `i`'s capital does not grow, insurance gains at most what `i`'s capital loses, `c_tot`
  moves by exactly `i`'s capital change). Proven for `set_pnl`, `modAcc`, `set_capital` down,
  capital → insurance, `pay_fee_debt_from_capital`, `fundingPayStep`, `touch_account`,
  `settle_mark_to_oracle`, `update_warmup_slope`, `restartWarmupIf`, `maintenanceFeeCharge`,
  `settle_maintenance_fee`, `lossPayStep`, `settleLossCore`, `settle_loss_only`.
- `CP2 e u l` and `CP2.step`: two-account conservation, kept by every `MStep` of `u` or `l`.
- `tradeSettle_cp2`, `tradeCommit_cp2` (FinalFGc): no hypothesis.
- `tradeAfter_cp2` (FinalFGd): needs, at the start of the post-fill phase, both sides' positive PnL
  disjoint parts of `pnl_pos_tot` and both PnL `i128` values. Loss settlement keeps the pair fact
  (`settleLossCore_pair`, `set_pnl_pair_nonpos`: it only writes over non-positive PnL, the total
  grows by `max(p,0)` or saturates at `u128::MAX ≥ 2·i128::MAX`); the user's conversion is backed by
  the haircut (`warmupConvertCore_cp2`, reusing `haircut_y_le`) and leaves the LP's positive PnL in
  `pnl_pos_tot` whether or not the update saturates (`warmupConvertCore_other_pp`), so the LP's
  conversion is backed too.
- `tradeFill_cp2`, `execute_trade_conserved` (FinalFGe): the composition. Kept hypothesis
  `CommitCounted`: after this fill's commit (`colada.rs:3350–3375`) the user's and the LP's positive
  PnL are disjoint parts of `pnl_pos_tot` — the two-account restriction of `canonical_inv`'s
  `pnl_pos_tot = Σ max(pnl, 0)` at that point. `tradeCommit_counted` (FinalFGe) proves it whenever,
  after the settle phase, both sides' positive PnL are counted in `pnl_pos_tot` and
  `pnl_pos_tot + max(new_user_pnl, 0) + max(new_lp_pnl, 0) < 2^128` (the commit's update is then
  exact).

## Open

- **`CommitCounted` from the input.** Tried: carrying the pair fact `posPart pnl_u + posPart pnl_l ≤
  pnl_pos_tot` through `tradeSettle` (four `set_pnl`) and the commit's `projectPnlPosTot`. It is
  kept by every step whose `pnl_pos_tot + max(new, 0)` does not saturate; when it saturates the
  total becomes `u128::MAX − old`, which can be below `posPart new + posPart other` once three
  `i128`-sized positive values meet. No bound on the input alone excludes this (each PnL may move to
  `i128::MAX` within the call), so the fact is kept as the hypothesis above.
- **`canonical_inv` aggregates / per-account clauses** after `execute_trade` (125, 126, 145–147):
  not attempted; need `c_tot = Σ capital` and `pnl_pos_tot = Σ max(pnl,0)` through each step
  (`set_capital_aggregates`, `set_pnl_aggregates` in Proofs/Accounts are the building blocks, both
  under a no-saturation hypothesis).
- **145–147 chains**: `accrue_funding`, `keeper_crank`, `withdraw`, `top_up_insurance_fund` steps
  of the lifecycle not chained here.
- **138 aggregates half**: unchanged from r5.

## Axioms (`#print axioms`, scratch file under TMPDIR)

| Theorem | Axioms |
|---|---|
| deposit_fee_credits_deltas | propext, Quot.sound |
| execute_trade_fee_credits_up_none_due | propext, Classical.choice, Quot.sound |
| settle_maintenance_fee_none_due, tradeSettle_up_none_due | propext, Quot.sound |
| tradeSettle_cp2, tradeCommit_cp2, settleLossCore_pair, warmupConvertCore_other_pp | propext, Quot.sound |
| tradeAfter_cp2, warmupConvertCore_cp2, tradeFill_cp2, execute_trade_conserved | propext, Classical.choice, Quot.sound |
| tradeCommit_counted | propext, Quot.sound |

No `sorry`, `native_decide`, `bv_decide`, `axiom`, `partial`, `unsafe`, `opaque`, `implemented_by`.

## Differences found between the Rust and the earlier draft or the Kani statements

- **125, trade half**: Kani's `trade_credit >= 0` holds with its maintenance fee rate (1) because
  the trade is in the slot where both sides' fee was last settled; the general statement needs
  `now_slot ≤ last_fee_slot` (with a later slot the trade first charges the accrued fee,
  `colada.rs:3125–3126`). Proven in that form; r5's form needed rate 0.
- **127**: the credit increase is exact (`credits + amount`, checked, `colada.rs:1430–1433`), so
  Kani's `saturating_add` never saturates on a successful call; both forms are proven.
- **Conservation of a trade** does not need `pnl_pos_tot` exact through the settle phase or the
  commit's margin checks; it needs only the two traded accounts' positive PnL counted after the
  commit, and the loss settlement and the first conversion preserve what the second conversion
  needs even when `pnl_pos_tot` saturates.
