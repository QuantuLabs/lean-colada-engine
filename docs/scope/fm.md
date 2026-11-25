# Scope FM: the canonical invariant through full settlement, liquidation and the crank

Rust: `colada-engine/percolator` at commit 5a45cbd (`src/colada.rs`, `tests/kani.rs`). Continues
`docs/scope/fs.md` (settlement with a position), `fk.md` (crank frames) and `fl.md` (liquidation).
`CanonInv` is Q3's restatement of Kani's `canonical_inv` (`Part2Q3.lean`). Lean files (imported by
`ColadaEngine.lean`):

- `ColadaEngine/Percolator/Proofs/CrankInv.lean` — namespace `ColadaEngine.Percolator.FM`; imports
  `Proofs/SettleInv5`. Build: `lake build ColadaEngine.Percolator.Proofs.CrankInv`.
- `ColadaEngine/Percolator/Kani/FinalFM.lean` (86), `FinalFMb.lean` (89), `FinalFMc.lean` (97),
  `FinalFMd.lean` + `FinalFMd1.lean` … `FinalFMd10.lean` + `FinalFMe.lean` (95), `FinalFMf.lean` (56 within bounds),
  `FinalFMg.lean` (56 for every state, in namespace `ColadaEngine.Percolator.KaniFM` too) —
  namespace `ColadaEngine.Percolator.KaniFM`. Build: `lake build ColadaEngine.Percolator.Kani.FinalFMe`
  (and likewise for the others). The ten `FinalFMd<k>` files hold the kernel-checked chunks of
  harness 95 (49 chunks of 100 deposits each, about 75 s and 0.9 GB per file); every chunk file sets
  `Elab.async false` so that its chunks are checked one after the other within the memory budget.

## Functions and harnesses

| Rust function (file:line) | Lean specification | Theorems | Status | Kani harness it settles |
|---|---|---|---|---|
| `touch_account_full` (colada.rs:2604) | `Local.touch_account_full` (Trading.lean) | `FM.touch_account_full_only_canon`, `FM.room_of_only`, `FM.touch_account_used`, `FM.settle_mark_used` (CrankInv.lean), on `FS.touch_account_full_canon` | proven for every value | 138 `proof_touch_account_full_preserves_inv` (kani.rs:7327): `inv_aggregates`, `inv_per_account` (the whole `canonical_inv`) after the call |
| `liquidate_at_oracle` (colada.rs:2242) | `liquidate_at_oracle` (Liquidation.lean) | `KaniFM.kani86_harness`, `KaniFM.lpSync` (FinalFM.lean); fee step for every state: `FM.liquidation_fee_canon`, `FM.capital_to_insurance_canon` (CrankInv2.lean) | proven within the harness's bounds (the harness has no symbolic input; `MAX_ACCOUNTS = 4`) | 86 `proof_liquidate_preserves_inv` (kani.rs:4282) |
| `keeper_crank` (colada.rs:1700) | `keeper_crank` (Crank.lean) | `KaniFM.kani89_keeper_crank_preserves_inv` (FinalFMb.lean) | proven within the harness's bounds (every `now ∈ [100, 200]`) | 89 `proof_keeper_crank_preserves_inv` (kani.rs:4416): INV and `last_crank_slot = now`, `Ok` forced |
| `deposit` → `keeper_crank` → `withdraw` | `deposit`, `keeper_crank`, `withdraw` | `KaniFM.kani95_sequence_deposit_crank_withdraw` (FinalFMe.lean); `KaniFM.canon_of_same`, `KaniFM.sameView_sound`, `KaniFM.h95CheckOf_sound`, `KaniFM.allFrom_append` (FinalFMd.lean); `FD.deposit_canon`, `FD.withdraw_flat_canon`, `KaniFL.withdrawCommit_ok_flat` (existing) | proven within the harness's bounds (every deposit `1000 < d < 50 000`, every withdrawal `0 < w < d/2`) | 95 `proof_sequence_deposit_crank_withdraw` (kani.rs:4649): INV at each of the four points, each call succeeds |
| `keeper_crank` with a funding rate | `keeper_crank` | `KaniFM.kani97_crank_with_funding_preserves_inv` (FinalFMc.lean) | proven within the harness's bounds (every rate `−100 < r < 100`) | 97 `proof_crank_with_funding_preserves_inv` (kani.rs:4755): INV before and after, `Ok`, `last_crank_slot = 100` |
| `keeper_crank` maintenance charge | `keeper_crank` | `KaniFM.kani56_crank_charges_elapsed_slots` (FinalFMf.lean); `KaniFM.kani56_whole_crank`, `KaniFM.fee_step`, `KaniFM.H56_after_fee`, `KaniFM.accrue_Fr`, `KaniFM.setRate_Fr`, `KaniFM.charge_frame2` (FinalFMg.lean), on `KaniFK.crank_loop_H56`, `KaniFK.gc_ins`, `kani56_charge_exact` | insurance delta proven for every value (every `MAX_ACCOUNTS`, state, slot, oracle and rate, with the harness's one flat fee-free account as hypothesis); every assertion proven within the harness's bounds (every `now ∈ [1, 1000]`) | 56 `proof_keeper_crank_charges_elapsed_slots_without_forgiveness` (kani.rs:2699): `Ok`, `slots_forgiven = 0`, `last_fee_slot = now`, `caller_settle_ok` and `Δinsurance = now` |

## Statements

- `FM.touch_account_full_only_canon`: `CanonInv M e → I128_MIN ≤ pnl → pnl < 2^127 →
  OnlyUsed M e i → (acct e i).reserved_pnl = 0 → Local.touch_account_full M e i now o = .ok et →
  CanonInv M et ∧ is_used M et i ∧ et.vault = e.vault`, for every `M`, position, PnL, slot and
  price. `OnlyUsed M e i` (slot `i` is the only used slot) and the zero reserve are the harness's
  setting (one `add_user` on a new engine, kani.rs:7333; the fresh account's reserve is 0,
  colada.rs:1094). Under `OnlyUsed` the exact aggregate `pnl_pos_tot` is the account's own positive
  PnL, below `2^127` (`room_of_only`), which discharges `PnlPosRoom` at the three states the
  settlement writes; the zero reserve discharges `ReserveOk`.
- `KaniFM.kani86_harness`: on the harness's engine, `CanonInv 4 (lpSync 4 e)`,
  `(liquidate_at_oracle 4 u 100 10^6).exec e = (.ok true, e')` and `CanonInv 4 (lpSync 4 e')`.
- `KaniFM.kani89_keeper_crank_preserves_inv`, `kani97_crank_with_funding_preserves_inv`: for every
  value of the harness's one input, `CanonInv 4` before, the crank returns `Ok`, `CanonInv 4` after,
  `last_crank_slot` as the harness asserts.
- `KaniFM.kani95_sequence_deposit_crank_withdraw`: for `1000 < d < 50 000` and `0 < w < d/2`, each of
  deposit, crank and withdrawal returns `Ok` and `CanonInv 4` holds at all four points.
- `KaniFM.kani56_crank_charges_elapsed_slots`: for `0 < now ≤ 1000`, `Ok`, `slots_forgiven = 0`,
  `last_fee_slot = now`, `caller_settle_ok = true`, `insurance' = insurance + now`.
- `KaniFM.kani56_whole_crank`: for `0 < M`, `caller < M`, `is_used M e caller`, `Single M caller e.used`
  (no other slot used), the caller flat with `fee_credits = 0` and `last_fee_slot ≤ now`, `now < 2^64`,
  the bounds of `kani56_charge_exact` on `fee × (now − last_fee_slot)`, and `crank_cursor < M`: every
  `(keeper_crank M caller now o rate ap).exec e = (.ok out, e')` has
  `e'.insurance = e.insurance + fee_per_slot × (now − last_fee_slot)`. The prologue (clock, sweep start,
  `accrue_funding`, `set_funding_rate_for_next_interval`, `last_crank_slot`) keeps the accounts, the
  bitmap, the insurance fund, the parameters and the cursor (`accrue_Fr`, `setRate_Fr`, `scm_eq`); the
  caller's fee is exactly `charge_maintenance` over the elapsed slots (`fee_step`) and establishes the
  loop invariant (`H56_after_fee`); the scan and the dust pass then move no insurance
  (`crank_loop_H56`, `gc_ins`).
- `KaniFM.canon_of_same`: a state that agrees with a `CanonInv` state on the accounts, the bitmap,
  the free list, the aggregates, the vault, the insurance balance and the account cap, with its
  cursors in range, satisfies `CanonInv` (for every `M`).
- `FM.capital_to_insurance_canon`: `CanonInv M e`, `is_used M e idx`, `pay ≤ capital` → the state
  with `pay` moved from the account's capital (`set_capital`) into the insurance balance and fee
  revenue (`saturating_add`) satisfies `CanonInv M` (no saturation hypothesis).
- `FM.liquidation_fee_canon`: `CanonInv M e`, `is_used M e idx`,
  `(charge_liquidation_fee_delta idx t o p).exec e = (.ok r, e')` → `CanonInv M e'`.

## Open

- **86 for every value**: `CanonInv M e → (liquidate_at_oracle M i now o).exec e = (.ok b, e') →
  CanonInv M e'` under `PnlPosRoom`/`ReserveOk`. Not proven. Read off the model, it needs, beyond
  `FS.touch_for_liquidation_canon`: (i) the reserve condition after each mark write inside the
  closes (`oracle_close_position_core`/`_slice_core` write `i128_sat_add pnl mark` before the
  warmup settlement; a zero reserve suffices); (ii) room for the LP aggregates in the slice close
  (`i128_checked_sub net_lp_pos pos` then `+ new_pos`: the intermediate value must be an `i128`);
  (iii) a frame through the slice-to-full fallback, which restarts from the partly written state
  of a slice that failed with `Overflow`. The walk through `closeRest`/`sliceRest` exceeds the
  heartbeat budget with the generic step macro (see `docs/scope/fl.md`); not written in the time box.
  Proven toward it, for every state: the liquidation fee step keeps `CanonInv`
  (`FM.liquidation_fee_canon`, CrankInv2.lean), since it only moves at most the account's capital
  into the insurance fund.
- **89 / 95 / 97 for every value** (`keeper_crank` keeps `CanonInv` for every state): not proven.
  The per-visit steps are proven (`FS.fee_best_effort_canonBut`, `FS.keeper_touch_account_canon`,
  `FS.touch_for_liquidation_canon`); a crank-level induction needs the liquidation step above and a
  predicate on the engine that each visit preserves and that implies the steps' hypotheses
  (`PnlPosRoom` at each written state, `ReserveOk` for each settled PnL). Candidate predicate: every
  used account has `reserved_pnl = 0` (only `set_reserved_pnl`, colada.rs:1407, writes a nonzero
  reserve; no crank step does) together with `pnl_pos_tot + 2^127 ≤ u128::MAX + 1`-style room;
  the second part is not preserved by a step that raises one account's PnL while others hold
  positive PnL, so it must be assumed at every visited state. Not stated as a theorem.
- **56, the other assertions for every state**: `slots_forgiven = 0` is `kani56_crank_no_forgiveness`
  (Part2Q4) and `Ok` is `keeper_crank_is_ok` (FinalFK); `last_fee_slot = now` after the whole crank is
  carried by the loop invariant `H56` up to the dust pass but not stated after it (`gc_ins` states only
  insurance). Within the harness's bounds every assertion is proven (FinalFMf).

## Axioms

| Theorem | `#print axioms` |
|---|---|
| `FM.sum_map_le_of_all_eq` | propext, Quot.sound |
| `FM.room_of_only`, `FM.touch_account_used`, `FM.touch_account_full_only_canon` | propext, Classical.choice, Quot.sound |
| `KaniFM.kani86_harness` | propext, Quot.sound |
| `KaniFM.canon_of_same` | propext |
| `KaniFM.kani89_keeper_crank_preserves_inv`, `KaniFM.kani97_crank_with_funding_preserves_inv` | propext, Classical.choice, Quot.sound |
| `KaniFM.kani95_sequence_deposit_crank_withdraw` | propext, Classical.choice, Quot.sound |
| `KaniFM.kani56_crank_charges_elapsed_slots`, `KaniFM.kani56_whole_crank` | propext, Classical.choice, Quot.sound |
| `KaniFM.fee_step`, `KaniFM.accrue_Fr` | propext |
| `KaniFM.H56_after_fee` | propext, Quot.sound |
| `FM.u128_sat_add_le` | propext, Quot.sound |
| `FM.capital_to_insurance_canon`, `FM.liquidation_fee_canon` | propext, Classical.choice, Quot.sound |

No `sorry`, `native_decide`, `bv_decide`. The within-bounds proofs use `decide +kernel` (the kernel
evaluates the model; no compiler trust).

## Differences found between the Rust and the earlier draft or the Kani statements

- Kani's `canonical_inv` (kani.rs:441) does not check the LP aggregates `net_lp_pos`, `lp_sum_abs`,
  `lp_max_abs` (`inv_aggregates`, kani.rs:420, checks `c_tot`, `pnl_pos_tot` and open interest), and
  harness 86 writes LP positions directly and calls `sync_engine_aggregates` (kani.rs:453), which
  does not recompute them: the harness's pre-state has `net_lp_pos = 0` against an LP position of
  `−5·10^6`. Lean's `CanonInv` includes the LP aggregates, so on 86 it is compared after `lpSync`
  (the three fields set to their sums), which is exactly Kani's `canonical_inv`. Harnesses 89, 95,
  97 and 56 build their states through the public API or with no LP, and `CanonInv` holds there
  without `lpSync`.
- Harness 56's insurance assertion is conditional on `caller_settle_ok`; on the harness's state the
  caller's settlement succeeds for every `now`, so the Lean statement asserts it and the exact delta
  unconditionally.
- Harness 56's whole-crank insurance delta (left open in `docs/scope/fk.md`) holds for every state with
  the harness's account as hypothesis; nothing beyond the setting is needed.
- Harness 138 needs no hypothesis beyond its own setting: the no-saturation and reserve hypotheses
  of `FS.touch_account_full_canon` follow from one used account and a zero reserve.
- The earlier draft (`formal-aristotle2/lemmas/Colada.lean`) states no lemma on liquidation or the
  crank; nothing to compare.
