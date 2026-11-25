/-
  Kani harness 107 (`proof_rounding_slack_bound`, `percolator/tests/kani.rs:5628`) in the
  harness's own form, for every engine, every `MAX_ACCOUNTS` and any number of accounts.
  Generalizes `Kani.sum_effective_pos_pnl_le_residual` and `Kani.residual_lt_sum_effective_add_count`
  (`Percolator/Kani/Part3.lean`) to the one aggregate the harness sets, reusing their sub-lemmas. See `docs/scope/fe.md`.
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

/-- `Kani.sum_effective_pos_pnl_le_residual` (Part3.lean) with, of the exact aggregates, only the
    part it uses: `pnl_pos_tot = Σ max(pnl, 0)` over the used slots. The harness sets exactly this
    field and leaves `c_tot` unrelated to the (zero) capitals. -/
theorem payouts_le_residual {M : Nat} (e : RiskEngine) (hv : e.vault ≤ U128_MAX)
    (hagg0 : e.pnl_pos_tot = sum_pos_pnl M e) :
    ((usedSlots M e).map (fun i => effective_pos_pnl e (acct e i).pnl)).sum ≤
      min (e.vault - e.c_tot - e.insurance_fund.balance) e.pnl_pos_tot := by
  have hagg : e.pnl_pos_tot = ((usedSlots M e).map (fun i => clamp_pos_i128 (acct e i).pnl)).sum :=
    hagg0
  by_cases hp : e.pnl_pos_tot = 0
  · have := sum_map_le_map (usedSlots M e) (fun i => effective_pos_pnl e (acct e i).pnl)
      (fun i => clamp_pos_i128 (acct e i).pnl) (fun i => effective_pos_pnl_le e _)
    omega
  · obtain ⟨h1, _⟩ := haircut_ratio_closed_form e hv hp
    have s1 := sum_map_le_map (usedSlots M e) (fun i => effective_pos_pnl e (acct e i).pnl)
      (fun i => clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1 / e.pnl_pos_tot)
      (fun i => effective_pos_pnl_le_share e _ hp)
    have s2 := sum_map_div_le (usedSlots M e)
      (fun i => clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1) e.pnl_pos_tot
    rw [sum_map_mul_right, ← hagg, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)] at s2
    rw [← h1]
    exact Nat.le_trans s1 s2

/-- `Kani.residual_lt_sum_effective_add_count` (Part3.lean) with only `pnl_pos_tot = Σ max(pnl, 0)`
    of the exact aggregates (as above). -/
theorem residual_lt_payouts_add_count {M : Nat} (e : RiskEngine) (hv : e.vault ≤ U128_MAX)
    (hagg0 : e.pnl_pos_tot = sum_pos_pnl M e) (hp : e.pnl_pos_tot ≠ 0)
    (hres : e.vault - e.c_tot - e.insurance_fund.balance ≤ e.pnl_pos_tot)
    (hfit : ∀ i ∈ usedSlots M e, clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1 ≤ U128_MAX) :
    e.vault - e.c_tot - e.insurance_fund.balance <
      ((usedSlots M e).map (fun i => effective_pos_pnl e (acct e i).pnl)).sum +
      ((usedSlots M e).map (fun i => if clamp_pos_i128 (acct e i).pnl = 0 then 0 else 1)).sum := by
  obtain ⟨h1, _⟩ := haircut_ratio_closed_form e hv hp
  have hR : (haircut_ratio e).1 = e.vault - e.c_tot - e.insurance_fund.balance := by
    rw [h1]; exact Nat.min_eq_left hres
  have hagg : e.pnl_pos_tot = ((usedSlots M e).map (fun i => clamp_pos_i128 (acct e i).pnl)).sum :=
    hagg0
  have heff : (usedSlots M e).map (fun i => effective_pos_pnl e (acct e i).pnl) =
      (usedSlots M e).map (fun i => clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1 /
        e.pnl_pos_tot) :=
    List.map_congr_left (fun i hi => effective_pos_pnl_eq_share e _ hp (hfit i hi))
  have hcnt : ((usedSlots M e).map (fun i => if clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1 = 0
      then 0 else 1)).sum ≤
      ((usedSlots M e).map (fun i => if clamp_pos_i128 (acct e i).pnl = 0 then 0 else 1)).sum :=
    sum_map_le_map _ _ _ (fun i => by
      by_cases hc : clamp_pos_i128 (acct e i).pnl = 0
      · simp [hc]
      · simp only [hc, ite_false]; split <;> omega)
  have hK1 : 0 < ((usedSlots M e).map
      (fun i => if clamp_pos_i128 (acct e i).pnl = 0 then 0 else 1)).sum := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hp (hagg.trans (sum_eq_zero_of_count_zero _ _ hz))
  have key := sum_le_sum_div_mul_add (usedSlots M e)
    (fun i => clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1) e.pnl_pos_tot
    (Nat.pos_of_ne_zero hp)
  rw [sum_map_mul_right, ← hagg, ← heff] at key
  rw [hR] at key hcnt
  generalize e.vault - e.c_tot - e.insurance_fund.balance = R at *
  generalize ((usedSlots M e).map (fun i => effective_pos_pnl e (acct e i).pnl)).sum = S at *
  generalize ((usedSlots M e).map (fun i => if clamp_pos_i128 (acct e i).pnl = 0 then 0 else 1)).sum
    = K at *
  generalize ((usedSlots M e).map (fun i => if clamp_pos_i128 (acct e i).pnl * R = 0
    then 0 else 1)).sum = K' at *
  generalize e.pnl_pos_tot = P at *
  have hP : 0 < P := Nat.pos_of_ne_zero hp
  have hK : K' * (P - 1) ≤ K * (P - 1) := Nat.mul_le_mul_right _ hcnt
  have h3 : K * (P - 1) < K * P := Nat.mul_lt_mul_of_pos_left (by omega) hK1
  have h4 : P * R < S * P + K * P := by omega
  have : R * P < (S + K) * P := by rw [Nat.add_mul, Nat.mul_comm R P]; exact h4
  exact Nat.lt_of_mul_lt_mul_right this

/-- One account's positive PnL is at most `pnl_pos_tot` when the aggregate is exact. -/
theorem clamp_pos_le_pnl_pos_tot {M : Nat} (e : RiskEngine) (h : e.pnl_pos_tot = sum_pos_pnl M e)
    {i : Nat} (hi : i ∈ usedSlots M e) : clamp_pos_i128 (acct e i).pnl ≤ e.pnl_pos_tot := by
  have hagg : e.pnl_pos_tot = ((usedSlots M e).map (fun i => clamp_pos_i128 (acct e i).pnl)).sum :=
    h
  rw [hagg]
  exact le_sum_map_of_mem _ (fun i => clamp_pos_i128 (acct e i).pnl) hi

/-- Harness 107 (`kani.rs:5628`), both assertions. Positive-PnL holders are never paid more
    than the surplus `vault − c_tot − insurance` (P1), and when the surplus does not cover all
    positive PnL the amount left unpaid by flooring is below the number `K` of positive-PnL
    accounts (P2): rounding withholds less than one unit per profitable account.
    Hypotheses: `vault ≤ u128::MAX` (the vault is a `u128`); `pnl_pos_tot = Σ max(pnl, 0)` over the
    used slots (the harness writes `pnl_pos_tot = pnl_a + pnl_b` for its two accounts; every engine
    operation maintains it); `c_tot` and insurance are arbitrary, as in the harness;
    for P2, some PnL is positive (`pnl_a > 0` in the harness) and
    `pnl_pos_tot · surplus ≤ u128::MAX`, so that the saturating product of
    `effective_pos_pnl` (colada.rs:971) never saturates (the harness's bounds give
    `200 · 400`). -/
theorem rounding_slack_bound {M : Nat} (e : RiskEngine) (hv : e.vault ≤ U128_MAX)
    (h : e.pnl_pos_tot = sum_pos_pnl M e) :
    let R := e.vault - e.c_tot - e.insurance_fund.balance
    let S := ((usedSlots M e).map (fun i => effective_pos_pnl e (acct e i).pnl)).sum
    let K := ((usedSlots M e).map (fun i => if clamp_pos_i128 (acct e i).pnl = 0 then 0 else 1)).sum
    S ≤ R ∧
      (e.pnl_pos_tot ≠ 0 → R ≤ e.pnl_pos_tot → e.pnl_pos_tot * R ≤ U128_MAX → R - S < K) := by
  intro R S K
  have p1 : S ≤ R := Nat.le_trans (payouts_le_residual e hv h) (Nat.min_le_left _ _)
  refine ⟨p1, fun hp hres hprod => ?_⟩
  have hnum : (haircut_ratio e).1 = R := by
    rw [(haircut_ratio_closed_form e hv hp).1]; exact Nat.min_eq_left hres
  have hfit : ∀ i ∈ usedSlots M e, clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1 ≤ U128_MAX := by
    intro i hi
    rw [hnum]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (clamp_pos_le_pnl_pos_tot e h hi)) hprod
  have := residual_lt_payouts_add_count e hv h hp hres hfit
  omega

end ColadaEngine.Percolator.Kani.FinalFE
