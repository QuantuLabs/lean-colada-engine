/-
  `NoSat` for a fill at the oracle price between flat traders, and harness 80
  (`proof_execute_trade_conservation`, `kani.rs:3986`) with `NoOpMatcher`.
-/
import ColadaEngine.Percolator.Kani.FinalFOb

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani ColadaEngine.Percolator.TradeInv

/-- A successful trade passed its checks (`colada.rs:2995–3016`): both slots are used and the
    user is not the LP. -/
theorem execute_trade_checks {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (h : execute_trade M matcher e l u now o size = .ok e') :
    is_used M e l = true ∧ is_used M e u = true ∧ u ≠ l := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, _⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  obtain ⟨hl, hu, _⟩ := tradeChecks_used hc
  obtain ⟨_, _, hul, _⟩ := tradeChecks_ok hc
  exact ⟨hl, hu, hul⟩

/-- **No sum saturates in a fill at the oracle price between flat traders.** When both traders
    hold no position, the settlement phase writes no PnL (`tradeSettle_flat`) and a fill at the
    oracle price books a trade PnL of 0 (`colada.rs:3150–3160`), so `pnl_pos_tot` stays at its
    input value through the whole trade; `NoSat` then follows from the input alone.
    Hypotheses: `ha`, exact aggregates (part of `SlabInv`); `hu`, `hl`, `hul`, the trade's own
    checks (`execute_trade_checks`); `hfu`, `hfl`, both traders flat (fresh accounts, as in
    harnesses 80, 81, 125, 126, 145–147); `hb`, `hM`, the open-interest room
    (`noSat_oi_of_bounds`: every position write is bounded by `MAX_POSITION_ABS`,
    `colada.rs:3146`); `hroom`, `2·pnl_pos_tot < 2^127` — the input total plus the positive PnL
    of the two traders (each at most the total) stays below `2^127`. -/
theorem noSat_flat_oracle {M : Nat} {e : RiskEngine} {l u now o : Nat} {x : Int}
    (ha : AggregatesExact M e) (hu : is_used M e u = true) (hl : is_used M e l = true)
    (hul : u ≠ l) (hfu : (acct e u).position_size = 0) (hfl : (acct e l).position_size = 0)
    (hb : ∀ j, is_used M e j = true → (acct e j).position_size.natAbs ≤ MAX_POSITION_ABS)
    (hM : (M + 2) * MAX_POSITION_ABS ≤ U128_MAX) (hroom : 2 * e.pnl_pos_tot < 2 ^ 127) :
    NoSat M e l u now o o x := by
  have hfu' : (Local.acc e u).position_size = 0 := by rw [tl_acc_eq]; exact hfu
  have hfl' : (Local.acc e l).position_size = 0 := by rw [tl_acc_eq]; exact hfl
  refine ⟨noSat_oi_of_bounds ha hb hM, ?_, ?_⟩
  · intro e1 e2 e3 h1 h2 h3
    have q1 := touch_flat hfu' h1
    have s1 := touch_account_samePos h1
    have q2 := touch_flat (by rw [s1.pos]; exact hfl') h2
    have s2 := touch_account_samePos h2
    have q3 := mark_flat (by rw [s2.pos, s1.pos]; exact hfu') h3
    refine ⟨by omega, by rw [q1.1]; omega, by rw [q2.1, q1.1]; omega,
      by rw [q3.1, q2.1, q1.1]; omega⟩
  · intro es una lna fee g hs hg
    have q := tradeSettle_flat hfu' hfl' hs
    obtain ⟨gu, gl, _⟩ := Kani.tradeLegs_pnl hg
    rw [trade_pnl_at_oracle] at gu gl
    have hp := (pair_le_aggregates ha hu hl hul).2
    rw [gu, gl, q.1, q.2 u, q.2 l, tl_acc_eq]
    simp only [Int.add_zero, Int.sub_zero]
    omega

/-- **Harness 80** (`proof_execute_trade_conservation`, `kani.rs:3986`), for every state of the
    harness's shape: a trade through `NoOpMatcher` (fill at the oracle price) between two flat
    traders, followed by the funding settlement of both, leaves the vault covering all capital plus
    the insurance fund — Kani's `conservation_fast_no_funding`, and the exact inequality behind it.
    Hypotheses: `hinv`, the slab invariant before (the harness assumes conservation after
    `recompute_aggregates`); `hfu`, `hfl`, both traders flat (fresh accounts); `hb`, `hM`, the
    open-interest room (the harness's positions are all 0, `MAX_ACCOUNTS = 4`); `hroom`,
    `2·pnl_pos_tot < 2^127` (the harness's total is 0). Every value of the harness's symbolic
    capitals, size and price is covered, with no bound on them. -/
theorem harness80 {M : Nat} {e e' e1 e2 : RiskEngine} {l u now o : Nat} {size : Int}
    (hinv : SlabInv M e) (hfu : (acct e u).position_size = 0)
    (hfl : (acct e l).position_size = 0)
    (hb : ∀ j, is_used M e j = true → (acct e j).position_size.natAbs ≤ MAX_POSITION_ABS)
    (hM : (M + 2) * MAX_POSITION_ABS ≤ U128_MAX) (hroom : 2 * e.pnl_pos_tot < 2 ^ 127)
    (h : execute_trade M NoOpMatcher e l u now o size = .ok e')
    (h1 : Percolator.touch_account M e' u = .ok e1)
    (h2 : Percolator.touch_account M e1 l = .ok e2) :
    Conserved e2 ∧ conservationFast e2 = true := by
  obtain ⟨hl, hu, hul⟩ := execute_trade_checks h
  have hc : Conserved e2 := by
    refine trade_touch_conserved hinv ⟨by rw [hfu]; decide, by rw [hfl]; decide⟩ ?_ h h1 h2
    intro ex hex
    simp only [NoOpMatcher, Except.ok.injEq] at hex
    subst hex
    exact noSat_flat_oracle (e := { e with current_slot := now }) hinv.1 hu hl hul hfu hfl hb hM
      hroom
  exact ⟨hc, conservationFast_of_conserved hc⟩

end ColadaEngine.Percolator.FO
