/-
  Kani harness 107 (`proof_rounding_slack_bound`, `percolator/tests/kani.rs:5628`) in the
  harness's own form, for every engine, every `MAX_ACCOUNTS` and any number of accounts.
  Reuses `Kani.sum_effective_pos_pnl_le_residual` and `Kani.residual_lt_sum_effective_add_count`
  (`Percolator/Kani/Part3.lean`). See `docs/scope/fe.md`.
-/
import ColadaEngine.Percolator.Kani.Part3

namespace ColadaEngine.Percolator.Kani.FinalFE

open ColadaEngine.Percolator
open ColadaEngine.Percolator.Kani

theorem le_sum_map_of_mem (l : List Nat) (f : Nat → Nat) {i : Nat} (hi : i ∈ l) :
    f i ≤ (l.map f).sum := by
  induction l with
  | nil => cases hi
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with h | h
    · subst h; omega
    · have := ih h; omega

/-- One account's positive PnL is at most `pnl_pos_tot` when the aggregate is exact. -/
theorem clamp_pos_le_pnl_pos_tot {M : Nat} (e : RiskEngine) (h : AggregatesExact M e) {i : Nat}
    (hi : i ∈ usedSlots M e) : clamp_pos_i128 (acct e i).pnl ≤ e.pnl_pos_tot := by
  have hagg : e.pnl_pos_tot = ((usedSlots M e).map (fun i => clamp_pos_i128 (acct e i).pnl)).sum :=
    h.2.1
  rw [hagg]
  exact le_sum_map_of_mem _ (fun i => clamp_pos_i128 (acct e i).pnl) hi

/-- Harness 107 (`kani.rs:5628`), both assertions. Positive-PnL holders are never paid more
    than the surplus `vault − c_tot − insurance` (P1), and when the surplus does not cover all
    positive PnL the amount left unpaid by flooring is below the number `K` of positive-PnL
    accounts (P2): rounding withholds less than one unit per profitable account.
    Hypotheses: `vault ≤ u128::MAX` (the vault is a `u128`); exact aggregates (the harness writes
    `pnl_pos_tot = pnl_a + pnl_b` for its two accounts; every engine operation maintains it);
    for P2, some PnL is positive (`pnl_a > 0` in the harness) and
    `pnl_pos_tot · surplus ≤ u128::MAX`, so that the saturating product of
    `effective_pos_pnl` (colada.rs:971) never saturates (the harness's bounds give
    `200 · 400`). -/
theorem rounding_slack_bound {M : Nat} (e : RiskEngine) (hv : e.vault ≤ U128_MAX)
    (h : AggregatesExact M e) :
    let R := e.vault - e.c_tot - e.insurance_fund.balance
    let S := ((usedSlots M e).map (fun i => effective_pos_pnl e (acct e i).pnl)).sum
    let K := ((usedSlots M e).map (fun i => if clamp_pos_i128 (acct e i).pnl = 0 then 0 else 1)).sum
    S ≤ R ∧
      (e.pnl_pos_tot ≠ 0 → R ≤ e.pnl_pos_tot → e.pnl_pos_tot * R ≤ U128_MAX → R - S < K) := by
  intro R S K
  have p1 : S ≤ R := Nat.le_trans (sum_effective_pos_pnl_le_residual e hv h) (Nat.min_le_left _ _)
  refine ⟨p1, fun hp hres hprod => ?_⟩
  have hnum : (haircut_ratio e).1 = R := by
    rw [(haircut_ratio_closed_form e hv hp).1]; exact Nat.min_eq_left hres
  have hfit : ∀ i ∈ usedSlots M e, clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1 ≤ U128_MAX := by
    intro i hi
    rw [hnum]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (clamp_pos_le_pnl_pos_tot e h hi)) hprod
  have := residual_lt_sum_effective_add_count e hv h hp hres hfit
  omega

end ColadaEngine.Percolator.Kani.FinalFE
