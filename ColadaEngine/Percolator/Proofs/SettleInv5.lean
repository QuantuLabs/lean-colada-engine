/-
  The liquidation touch `touch_account_for_liquidation` (colada.rs:1362), the first step of
  `liquidate_at_oracle` (colada.rs:2242), keeps Kani's `canonical_inv` (`CanonInv`) for an
  account that holds a position.
-/
import ColadaEngine.Percolator.Proofs.SettleInv4
import ColadaEngine.Percolator.Kani.Part2Q7c

namespace ColadaEngine.Percolator.FS
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3

/-- What a successful liquidation touch (`touch_account_for_liquidation`, colada.rs:1362) does, step
    by step: the keeper's funding step, the saturating mark step, the warmup restart when the
    available profit grew, then the best-effort maintenance fee. -/
theorem liq_touch_steps {M : Nat} {e e' : RiskEngine} {i now o : Nat} {u : Unit}
    (h : (KeeperLocal.touch_account_for_liquidation M i now o).exec e = (.ok u, e')) :
    ∃ ef em ew, Percolator.touch_account M e i = .ok ef ∧
      settle_mark_to_oracle_best_effort M ef i o = .ok em ∧
      (ew = em ∨ Percolator.update_warmup_slope M em i = .ok ew) ∧
      ∃ pay, KeeperLocal.settle_maintenance_fee_best_effort_for_crank M ew i now = .ok (e', pay) := by
  unfold KeeperLocal.touch_account_for_liquidation at h
  obtain ⟨_, e1, h1, h⟩ := Kani.Q7c.ok_bind h
  have h1' := Kani.Q7c.liftStep_ok h1
  obtain ⟨_, e2, h2, h⟩ := Kani.Q7c.ok_bind h
  rw [exec_get] at h2; cases h2
  dsimp only at h
  obtain ⟨_, e3, h3, h⟩ := Kani.Q7c.ok_bind h
  have h3' := Kani.Q7c.liftStep_ok h3
  obtain ⟨_, e4, h4, h⟩ := Kani.Q7c.ok_bind h
  rw [exec_get] at h4; cases h4
  have hfee : ∀ {ew : RiskEngine}, (fee_best_effortM M i now).exec ew = (.ok u, e') →
      ∃ pay, KeeperLocal.settle_maintenance_fee_best_effort_for_crank M ew i now = .ok (e', pay) := by
    intro ew hf
    unfold fee_best_effortM at hf
    obtain ⟨_, e5, h5, hf⟩ := Kani.Q7c.ok_bind hf
    rw [exec_get] at h5; cases h5
    split at hf
    · rename_i e6 pay hs
      rw [exec_set] at hf; cases hf; exact ⟨pay, hs⟩
    · cases hf
  split at h
  · obtain ⟨_, ew, hw, h⟩ := Kani.Q7c.ok_bind h
    exact ⟨e1, e3, ew, h1', h3', Or.inr (Kani.Q7c.liftStep_ok hw), hfee h⟩
  · exact ⟨e1, e3, e3, h1', h3', Or.inl rfl, hfee h⟩

/-- The saturating mark step keeps the account's reserve and keeps its PnL an `i128`. -/
theorem settle_mark_best_effort_acct {M : Nat} {e e' : RiskEngine} {i o : Nat}
    (hsz : i < e.accounts.size) (h : settle_mark_to_oracle_best_effort M e i o = .ok e') :
    (acct e' i).reserved_pnl = (acct e i).reserved_pnl ∧
      (I128_MIN ≤ (acct e i).pnl → (acct e i).pnl < 2 ^ 127 →
        I128_MIN ≤ (acct e' i).pnl ∧ (acct e' i).pnl < 2 ^ 127) := by
  obtain ⟨-, e1, hw, rfl⟩ := settle_mark_best_effort_shape h
  exact pnlStep_acct hsz hw (fun _ => ⟨rfl, rfl⟩)

/-- **The liquidation touch keeps the whole canonical invariant** (the first step of
    `liquidate_at_oracle`, colada.rs:2242, harness 86 `proof_liquidate_preserves_inv`,
    kani.rs:4282, and of the crank's liquidation pass): funding, the saturating mark, the warmup
    restart and the best-effort maintenance fee keep `c_tot + insurance ≤ vault`, the exact
    aggregates, the free list, the cursors and every account's per-account invariant, for every
    state, position, slot and oracle price. `ef` is the state after the funding step.
    Hypotheses: `hinv` — `canonical_inv` before (the harness assumes it); `hmin`, `hw` —
    `RiskEngine.WF` (the account's PnL an `i128`); `hr`, `hrf` — no saturation of the
    positive-PnL aggregate (`PnlPosRoom`) at the two states whose PnL the touch writes (before
    funding, before mark); `hok` — PA1/PA2 for the PnL the touch leaves (the restart and the fee do
    not move PnL or reserve). In the harness the reserve and PnL are 0, `pnl_pos_tot` is 0 and the
    entry price is the oracle, so every one of these holds. -/
theorem touch_for_liquidation_canon {M : Nat} {e e' ef : RiskEngine} {i now o : Nat} {u : Unit}
    (hinv : CanonInv M e) (hmin : I128_MIN ≤ (acct e i).pnl) (hw : (acct e i).pnl < 2 ^ 127)
    (hf : Percolator.touch_account M e i = .ok ef) (hr : PnlPosRoom e) (hrf : PnlPosRoom ef)
    (h : (KeeperLocal.touch_account_for_liquidation M i now o).exec e = (.ok u, e'))
    (hok : PnlOk e i (acct e' i).pnl) :
    CanonInv M e' ∧ is_used M e' i = true := by
  obtain ⟨e1, e3, ew, h1, h3, hwu, pay, h5⟩ := liq_touch_steps h
  rw [hf] at h1; cases h1
  have hfl : Local.touch_account M e i = .ok ef := by rw [← keeper_touch_account_eq]; exact hf
  have hu : is_used M e i = true := (touch_account_shape hfl).1
  have hsz : i < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  obtain ⟨c1, hu1⟩ := touch_account_canonBut (canonBut_of_canon hinv hu) hr hfl
  obtain ⟨hr1, hb1⟩ := touch_account_acct hsz hfl
  obtain ⟨hmin1, hw1⟩ := hb1 hmin hw
  have hsz1 : i < ef.accounts.size := c1.1.2.2.2.1 ▸ is_used_lt hu1
  obtain ⟨c3, hu3⟩ := settle_mark_best_effort_canonBut c1 hrf h3
  obtain ⟨hr3, hb3⟩ := settle_mark_best_effort_acct hsz1 h3
  obtain ⟨-, hw3⟩ := hb3 hmin1 hw1
  have c4 : CanonBut M ew i ∧ is_used M ew i = true ∧
      (acct ew i).reserved_pnl = (acct e3 i).reserved_pnl := by
    rcases hwu with rfl | hwu
    · exact ⟨c3, hu3, rfl⟩
    · rw [keeper_update_warmup_slope_eq] at hwu
      obtain ⟨c4, hu4, -, -, hr4⟩ := restartWarmupIf_canonBut (b := true) c3 hu3 hw3 hwu
      exact ⟨c4, hu4, hr4⟩
  obtain ⟨c4, hu4, hr4⟩ := c4
  obtain ⟨c5, hu5, -, hr5⟩ := fee_best_effort_canonBut c4 hu4 h5
  have hre : (acct e' i).reserved_pnl = (acct e i).reserved_pnl := by rw [hr5, hr4, hr3, hr1]
  exact ⟨canon_of_canonBut c5 (by rw [hre]; exact hok.1) hok.2, hu5⟩

end ColadaEngine.Percolator.FS
