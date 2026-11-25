/-
  Conservation chains through a trade (harness 80, `kani.rs:3986`): a successful `execute_trade`
  followed by `touch_account` on both traders keeps `c_tot + insurance ≤ vault`, and the `NoSat`
  hypothesis of the trade theorem holds for a fill at the oracle price between flat traders.
-/
import ColadaEngine.Percolator.Proofs.TradeInvCrank
import ColadaEngine.Percolator.Proofs.SettleInv4
import ColadaEngine.Percolator.Kani.FinalFF2

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani ColadaEngine.Percolator.TradeInv

/-- **A funding settlement moves no money** (`colada.rs:2523`): `touch_account` leaves `c_tot`,
    the insurance fund and the vault unchanged; it only rewrites the account's PnL and funding
    snapshot. -/
theorem touch_money {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : Local.touch_account M e i = .ok e') :
    e'.c_tot = e.c_tot ∧ e'.insurance_fund = e.insurance_fund ∧ e'.vault = e.vault := by
  obtain ⟨_, e1, hw, rfl⟩ := FS.touch_account_shape h
  rcases hw with rfl | ⟨p, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

/-- **Harness 80, every state** (`proof_execute_trade_conservation`, `kani.rs:3986`): after a
    successful trade and the funding settlement of both traders (`touch_account`, the keeper
    copy the harness calls), the vault still covers all capital plus the insurance fund.
    Hypotheses: those of `execute_trade_conserved` — `hinv`, the slab invariant before (Kani
    assumes conservation after `recompute_aggregates`, which makes the aggregates exact);
    `hpos`, PA2 of the two traders; `hns`, `NoSat` for the matcher's fill (discharged for the
    harness's `NoOpMatcher` and fresh accounts by `noSat_flat_oracle`). -/
theorem trade_touch_conserved {M : Nat} {matcher : MatchingEngine} {e e' e1 e2 : RiskEngine}
    {l u now o : Nat} {size : Int} (hinv : SlabInv M e)
    (hpos : (acct e u).position_size ≠ I128_MIN ∧ (acct e l).position_size ≠ I128_MIN)
    (hns : ∀ ex : TradeExecution, matcher (Local.acc e l).matcher_program
      (Local.acc e l).matcher_context (Local.acc e l).account_id o size = .ok ex →
      NoSat M { e with current_slot := now } l u now o ex.price ex.size)
    (h : execute_trade M matcher e l u now o size = .ok e')
    (h1 : Percolator.touch_account M e' u = .ok e1)
    (h2 : Percolator.touch_account M e1 l = .ok e2) : Conserved e2 := by
  have hc := execute_trade_conserved hinv hpos hns h
  rw [FS.keeper_touch_account_eq] at h1 h2
  obtain ⟨a1, b1, c1⟩ := touch_money h1
  obtain ⟨a2, b2, c2⟩ := touch_money h2
  unfold Conserved at *
  rw [a2, b2, c2, a1, b1, c1]; exact hc

/-- Kani's `conservation_fast_no_funding` (`kani.rs:358`, the `solvent` flag of
    `signed_residual`, `colada.rs:959`) holds whenever `c_tot + insurance ≤ vault`: the
    saturating sum it compares is never above the exact one. -/
theorem conservationFast_of_conserved {e : RiskEngine} (h : Conserved e) :
    conservationFast e = true := by
  unfold conservationFast signed_residual Conserved at *
  have : u128_sat_add e.c_tot e.insurance_fund.balance ≤ e.vault :=
    Nat.le_trans (u128_sat_add_le _ _) h
  simp [this]

end ColadaEngine.Percolator.FO
