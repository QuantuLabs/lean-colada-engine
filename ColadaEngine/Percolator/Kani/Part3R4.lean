/-
  Kani harnesses 111, 117–121 (`percolator/tests/kani.rs`): the `pnl_pos_tot` bookkeeping that
  every conservation statement about `execute_trade` and `keeper_crank` rests on.

  Model: `ColadaEngine/Percolator/Utilities.lean` `Local.set_pnl` (`colada.rs:894`), the copy that
  `execute_trade` (`Trading.lean`) calls. See `docs/scope/r4.md`.
-/
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.Kani
open ColadaEngine.Percolator ColadaEngine.Percolator.Local

/-- `u128::saturating_add` lands exactly on `u128::MAX` when the exact sum does not fit. -/
theorem u128_sat_add_of_not_fit {a b : Nat} (h : 2 ^ 128 ≤ a + b) : u128_sat_add a b = 2 ^ 128 - 1 := by
  unfold u128_sat_add satU; split <;> (try split) <;> omega

/-- **While the profit total fits a `u128`, every PnL write keeps it exact.**
    If the account's positive PnL is part of `pnl_pos_tot` and `pnl_pos_tot + max(new, 0)` fits
    a `u128`, `set_pnl` moves `pnl_pos_tot` by exactly `max(new,0) − max(old,0)`
    (stated without truncated subtraction: new total + old profit = old total + new profit): the haircut
    denominator then stays the true total of unrealized profit.
    Hypotheses: `hle` — the account's profit is inside the total (true when the aggregate is the
    exact sum, which `recompute_aggregates` establishes and Kani's `inv_aggregates` checks);
    `hfit` — no saturation of the `u128` sum (`set_pnl_same_drops_total` covers the other case). -/
theorem set_pnl_pnl_pos_tot_exact (e : RiskEngine) (i : Nat) (p : Int)
    (hle : posPart (acc e i).pnl ≤ e.pnl_pos_tot) (hfit : e.pnl_pos_tot + posPart p < 2 ^ 128) :
    (set_pnl e i p).pnl_pos_tot + posPart (acc e i).pnl = e.pnl_pos_tot + posPart p := by
  unfold set_pnl
  simp only [modAcc_pnl_pos_tot]
  rw [u128_sat_add_eq hfit, u128_sat_sub_spec hfit]
  omega

/-- **Above saturation, a PnL write is not exact on the total.** When `pnl_pos_tot` plus the
    account's own positive PnL exceeds `u128::MAX`, writing the same PnL back (as the funding and
    mark steps do when nothing is due) sets `pnl_pos_tot` to `u128::MAX − max(pnl,0)`, strictly
    below its previous value. This is why the no-saturation hypothesis `hfit` of
    `set_pnl_pnl_pos_tot_exact` is kept.
    Hypotheses: `hp` — the PnL is an `i128` (`RiskEngine.WF`); `hsat` — the saturating case
    itself. -/
theorem set_pnl_same_drops_total (e : RiskEngine) (i : Nat)
    (hp : (acc e i).pnl ≤ I128_MAX)
    (hsat : 2 ^ 128 ≤ e.pnl_pos_tot + posPart (acc e i).pnl) :
    (set_pnl e i (acc e i).pnl).pnl_pos_tot = 2 ^ 128 - 1 - posPart (acc e i).pnl ∧
    (set_pnl e i (acc e i).pnl).pnl_pos_tot < e.pnl_pos_tot := by
  unfold set_pnl
  simp only [modAcc_pnl_pos_tot]
  have h1 := u128_sat_add_of_not_fit hsat
  have h2 := posPart_le_max hp
  rw [h1, u128_sat_sub_spec (by omega)]
  omega

/-- **Below saturation, a no-op PnL write is a no-op on the total.** Writing an account's own PnL
    back leaves `pnl_pos_tot` unchanged exactly when `pnl_pos_tot + max(pnl,0)` fits a `u128`
    (hypotheses as in `set_pnl_pnl_pos_tot_exact`). -/
theorem set_pnl_same_keeps_total (e : RiskEngine) (i : Nat)
    (hle : posPart (acc e i).pnl ≤ e.pnl_pos_tot)
    (hfit : e.pnl_pos_tot + posPart (acc e i).pnl < 2 ^ 128) :
    (set_pnl e i (acc e i).pnl).pnl_pos_tot = e.pnl_pos_tot := by
  have := set_pnl_pnl_pos_tot_exact e i _ hle hfit
  omega

/-- **Both trade parties' profit stays inside the total through a PnL write.** If the user's and
    the LP's positive PnL together are part of `pnl_pos_tot`, they still are after `set_pnl`
    rewrites one of them, as long as `pnl_pos_tot + max(new,0)` fits a `u128`. This is the
    two-account fact a trade needs before each warmup conversion (a conversion is backed only
    when the converted profit is inside `pnl_pos_tot`, `haircut_y_le`).
    Hypotheses: `hul` — two distinct slots (a trade's user and LP are distinct: `tradeChecks`
    requires one `is_lp`, the other `is_user`; for one slot use `set_pnl_pnl_pos_tot_exact`);
    `hpair` — the pair is inside the
    total (exact aggregates); `hfit` — no saturation (see `set_pnl_same_drops_total`). -/
theorem set_pnl_pair_inside (e : RiskEngine) (u l : Nat) (p : Int) (hul : u ≠ l)
    (hpair : posPart (acc e u).pnl + posPart (acc e l).pnl ≤ e.pnl_pos_tot)
    (hfit : e.pnl_pos_tot + posPart p < 2 ^ 128) :
    posPart (acc (set_pnl e u p) u).pnl + posPart (acc (set_pnl e u p) l).pnl ≤
      (set_pnl e u p).pnl_pos_tot := by
  have h1 := set_pnl_pnl_pos_tot_exact e u p (by omega) hfit
  have hl : acc (set_pnl e u p) l = acc e l := by
    unfold set_pnl; rw [acc_modAcc]
    simp only [hul, false_and, ite_false]; rfl
  have hu : posPart (acc (set_pnl e u p) u).pnl ≤ posPart p := by
    unfold set_pnl; rw [acc_modAcc]
    split
    · exact Nat.le_refl _
    · rename_i hn
      have hi : ¬ u < e.accounts.size := fun hi => hn ⟨rfl, hi⟩
      show posPart (acc e u).pnl ≤ posPart p
      rw [acc_oob hi]; simp [empty_account, posPart]
  rw [hl]
  omega

end ColadaEngine.Percolator.Kani
