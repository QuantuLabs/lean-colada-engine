# Scope FS: settlement of an account that holds a position keeps `canonical_inv`

Rust: `colada-engine/percolator` at commit 5a45cbd (`src/colada.rs`, `tests/kani.rs`). Continues
`docs/scope/fd.md` (which covers an account with no position). `CanonInv` is Q3's restatement of
Kani's `canonical_inv` (`Part2Q3.lean`: `SlabInv` ∧ `CrankBounds` ∧ `PerAccountInv`). Lean files
(imported by `ColadaEngine.lean`), namespace `ColadaEngine.Percolator.FS`:

- `ColadaEngine/Percolator/Proofs/SettleInv.lean` — imports `Kani/FinalFDc`; the hypothesis
  definitions, the funding and mark steps. Build: `lake build ColadaEngine.Percolator.Proofs.SettleInv`.
- `SettleInv2.lean` — imports `SettleInv`; the warmup restart and the full settlement
  `touch_account_full`. Build: `lake build ColadaEngine.Percolator.Proofs.SettleInv2`.
- `SettleInv3.lean` — imports `SettleInv2`; `withdraw`. Build:
  `lake build ColadaEngine.Percolator.Proofs.SettleInv3`.

## Hypotheses (each stated once, as a definition in `SettleInv.lean`)

| Definition | Statement | Why |
|---|---|---|
| `PnlPosRoom e` | `e.pnl_pos_tot ≤ 2^127` | the no-saturation hypothesis on the positive-PnL aggregate: `set_pnl` (colada.rs:894–898) adds the new positive part (an `i128`, below `2^127`) with `saturating_add` before it subtracts the old one; from an aggregate `≤ 2^127` the addition is exact. Same text as the hypothesis of harnesses 136/137 in `docs/scope/r.md`. Needed only at the states whose PnL is written. |
| `PnlOk e i p` | `(acct e i).reserved_pnl ≤ max(p, 0) ∧ p ≠ i128::MIN` | PA1 and PA2 of `canonical_inv` (kani.rs:388–399) for the PnL a settlement step writes. `touch_account_canon_iff` proves that, under `PnlPosRoom`, the invariant after the funding step holds exactly when this does. |

## Functions

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `settle_account_funding` (colada.rs:2479), `touch_account` (2523) | `Local.fundingPayStep`, `Local.settle_account_funding`, `Local.touch_account` (Utilities.lean) | `FS.fundingPayStep_shape`, `FS.touch_account_shape`, `FS.touch_account_canon`, `FS.touch_account_canon_iff`, `FS.touch_account_acct` | proven | 137 `proof_touch_account_preserves_inv` (kani.rs:7267): INV, vault, `c_tot` and insurance unchanged |
| `settle_mark_to_oracle` (colada.rs:2539) | `Local.settle_mark_to_oracle` (Utilities.lean) | `FS.settle_mark_shape`, `FS.settle_mark_canon`, `FS.settle_mark_acct` | proven | 136 `proof_settle_mark_to_oracle_preserves_inv` (kani.rs:7202): INV, vault, `c_tot` and insurance unchanged |
| `set_pnl` (colada.rs:894) after a checked PnL computation | `Local.set_pnl` | `FS.pnlWrite_frame`, `FS.pnlWrite_canon`, `FS.pnlStep_acct` | proven | (step lemma) |
| `update_warmup_slope` (colada.rs:2354), the conditional restart (2624) | `Local.update_warmup_slope`, `Local.restartWarmupIf` | `FS.slope_write_canon`, `FS.restartWarmupIf_canon` | proven | (step lemma) |
| `touch_account_full` (colada.rs:2604) | `Local.touch_account_full` (Trading.lean) | `FS.touch_account_full_canon` | proven | 138 `proof_touch_account_full_preserves_inv` (kani.rs:7327); settlement half of 83 with a position |
| `withdraw` (colada.rs:2747) | `withdraw`, `withdrawCommit` (Vault.lean) | `FS.withdraw_canon` | proven | 83 `proof_withdraw_preserves_inv` (kani.rs:4140) for every position (FD proved it for a flat account) |
| `deposit` (colada.rs:2684) | `deposit` (Vault.lean) | `FD.deposit_canon` (FinalFD.lean, unchanged) | proven | 82; `deposit` settles no funding or mark, and `FD.deposit_canon` has no position hypothesis |
| `liquidate_at_oracle` | — | — | open | 86 |
| `keeper_crank` | — | — | open | 89 |

## Statements

- `FS.touch_account_canon`: `CanonInv M e → PnlPosRoom e → Local.touch_account M e i = .ok e' →
  PnlOk e i (acct e' i).pnl → CanonInv M e' ∧ is_used M e' i ∧ e'.vault = e.vault ∧
  e'.c_tot = e.c_tot ∧ e'.insurance_fund = e.insurance_fund`.
- `FS.touch_account_canon_iff`: under `CanonInv M e`, `PnlPosRoom e` and a successful
  `touch_account`, `CanonInv M e' ↔ PnlOk e i (acct e' i).pnl`.
- `FS.settle_mark_canon`: as `touch_account_canon`, for `Local.settle_mark_to_oracle M e i o`.
- `FS.touch_account_full_canon`: with `ef`, `em` the states after the settlement's funding step
  (`Local.touch_account M {e with current_slot := now} i = .ok ef`) and mark step
  (`Local.settle_mark_to_oracle M ef i o = .ok em`): `CanonInv M e → I128_MIN ≤ pnl → pnl < 2^127 →
  PnlPosRoom e → PnlPosRoom ef → PnlPosRoom em → PnlOk e i (acct ef i).pnl →
  PnlOk e i (acct em i).pnl → Local.touch_account_full M e i now o = .ok et →
  CanonInv M et ∧ is_used M et i ∧ et.vault = e.vault`.
- `FS.withdraw_canon`: the same hypotheses, `withdraw M e i amount now o = .ok e'` →
  `CanonInv M e' ∧ e'.vault + amount = e.vault ∧ ∃ et, touch_account_full … = .ok et ∧
  capital' + amount = capital(et)`.

How a harness proof uses them: 136/137 — build the harness state, show `CanonInv` (the harness
assumes it), `PnlPosRoom` (its `pnl_pos_tot` is 0) and `PnlOk` for the one settled value
(`touch_account_shape` / `settle_mark_shape` give the PnL as the checked funding or mark result;
the harness bounds make it small and the reserve is 0). 138/83 — the same for `ef` and `em`.
79/80/86/89 call these settlement steps on accounts with positions: each step lemma composes with
the frame lemmas of `Part1P3c.lean` for the other account.

## Open

- **The full settlement without the intermediate PA1/PA2 conditions.** Tried:
  `touch_account_full_canon` with `PnlOk e i (acct ef i).pnl` and the `p ≠ i128::MIN` half of
  `PnlOk e i (acct em i).pnl` dropped (the loss settlement writes a negative PnL back to 0, so the
  final state needs only `reserved ≤ max(PnL after mark, 0)`). Stuck: the step lemmas go through
  `CanonInv` at every intermediate state; the version without them needs `CanonInv` with account
  `i`'s PA1/PA2 relaxed, carried through the mark, restart, fee and warmup lemmas (Q6's
  `settle_warmup_negative_canon` uses PA2 of the input for `pnl > i128::MIN`).
- **86** (`liquidate_at_oracle`), **89** (`keeper_crank`), **79–81** (`execute_trade`): not
  attempted here; their settlement steps are the lemmas above.

## Axioms

| Theorem | `#print axioms` |
|---|---|
| `FS.okOr_chkI`, `FS.pnlWrite_frame`, `FS.pnlStep_acct` | propext |
| `FS.fundingPayStep_shape` | propext, Quot.sound |
| `FS.touch_account_shape`, `FS.settle_mark_shape`, `FS.pnlWrite_canon`, `FS.modAcc_inert_canon` | propext, Classical.choice, Quot.sound |
| `FS.touch_account_canon`, `FS.touch_account_canon_iff`, `FS.settle_mark_canon` | propext, Classical.choice, Quot.sound |
| `FS.slope_write_canon`, `FS.restartWarmupIf_canon` | propext, Classical.choice, Quot.sound |
| `FS.touch_account_full_canon`, `FS.withdraw_canon` | propext, Classical.choice, Quot.sound |

No `sorry`, `native_decide`, `bv_decide`.

## Differences found between the Rust and the earlier draft or the Kani statements

- The earlier draft (`formal-aristotle2/lemmas/Colada.lean`) states no lemma on the percolator
  settlement path; nothing to compare.
- Kani's harnesses 136–138 assume `canonical_inv` on a fresh account (no reserve, PnL at most a
  few thousand) and check it after the call. The Lean statements hold for every state; they make
  explicit the two per-account conditions on the settled PnL (`PnlOk`: it covers the reserve and
  is not `i128::MIN`), which the harness settings satisfy, and `touch_account_canon_iff` shows they
  are exactly what the invariant after the funding step requires.
- `PnlPosRoom` is the no-saturation hypothesis of `docs/scope/r.md` (136, 137) stated once as a
  definition; the full settlement needs it at the three states whose PnL it writes.
