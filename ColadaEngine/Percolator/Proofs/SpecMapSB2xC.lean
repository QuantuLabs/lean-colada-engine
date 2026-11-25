/-
  Equity.6, Haircut.5 and Bounds.1 of `percolator/spec.md` on the executable model: the mark
  after variation-margin settlement, the haircut with no profit outstanding, and the oracle
  bounds of the entry points. The clause map is `docs/SPEC_MAP_SB.md`.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon12
import ColadaEngine.Percolator.Proofs.Keeper
import ColadaEngine.Percolator.Proofs.CrankCanon3

namespace ColadaEngine.Percolator.SB2x
open ColadaEngine.Percolator
set_option autoImplicit false

/-! ## Equity.6: `mark_i = 0` after settlement to the oracle -/

/-- `colada.rs:2490` `mark_pnl_for_position` (trading model): a position marked at its own entry
    price has no mark PnL, for every position and price. -/
theorem local_mark_at_entry (pos : Int) (o : Nat) : Local.mark_pnl_for_position pos o o = .ok 0 := by
  unfold Local.mark_pnl_for_position
  split
  · rfl
  · simp [i128_sat_sub, satI, i128_checked_mul, chkI, i128_checked_div, Local.okOr]

/-- The same for the copy the crank and liquidation call (`Liquidation.lean`). -/
theorem mark_at_entry (pos : Int) (o : Nat) : mark_pnl_for_position pos o o = .ok 0 := by
  unfold mark_pnl_for_position
  split
  · rfl
  · simp [i128_sat_sub, satI, i128_checked_mul, chkI, i128_checked_div]

/-- **Equity.6.** After a successful variation-margin settlement of slot `i` at oracle price `o`
    (`settle_mark_to_oracle`, `colada.rs:2539`), the account's mark PnL at `o` is zero: the
    settlement realised the whole mark into PnL, so its MTM equity at `o` equals its realised
    equity and no mark is counted twice. For every state, slot and price; no hypothesis. -/
theorem settle_mark_leaves_zero_mark {M : Nat} {e e' : RiskEngine} {i o : Nat}
    (h : Local.settle_mark_to_oracle M e i o = .ok e') :
    Local.mark_pnl_for_position (Local.acc e' i).position_size (Local.acc e' i).entry_price o = .ok 0 := by
  obtain ⟨_, e1, _, rfl⟩ := FS.settle_mark_shape h
  rw [acc_modAcc]
  split
  · exact local_mark_at_entry _ _
  · rename_i hn
    by_cases hlt : i < e1.accounts.size
    · exact absurd ⟨rfl, hlt⟩ hn
    · have : Local.acc e1 i = empty_account := by
        unfold Local.acc; rw [Array.getElem?_eq_none (by omega)]; rfl
      rw [this]; rfl

/-! ## Haircut.5: `PNL_pos_tot = 0 → h = 1` -/

/-- **Haircut.5** (`colada.rs:938–940`, all three copies of `haircut_ratio`): with no positive
    PnL outstanding the haircut ratio is exactly `1/1`, whatever the vault, capital and
    insurance. -/
theorem haircut_one_of_no_profit (e : RiskEngine) (h : e.pnl_pos_tot = 0) :
    haircut_ratio e = (1, 1) ∧ Local.haircut_ratio e = (1, 1) ∧ KeeperLocal.haircut_ratio e = (1, 1) := by
  simp [haircut_ratio, Local.haircut_ratio, KeeperLocal.haircut_ratio, h]

/-- With no positive PnL outstanding, `effective_pos_pnl` (`colada.rs:971`) pays any positive
    `i128` PnL in full: no profit is cut. The bound is the `i128` range of `pnl`. -/
theorem effective_full_of_no_profit (e : RiskEngine) (h : e.pnl_pos_tot = 0) (p : Int)
    (hp : p < 2 ^ 127) :
    effective_pos_pnl e p = p.toNat ∧ Local.effective_pos_pnl e p = p.toNat ∧
      KeeperLocal.effective_pos_pnl e p = p.toNat := by
  have hm : mul_u128 p.toNat 1 = p.toNat := by
    simp only [mul_u128, u128_sat_mul, satU]
    split
    · omega
    · split <;> omega
  refine ⟨?_, ?_, ?_⟩
  · unfold effective_pos_pnl; simp only [haircut_ratio, h, ite_true]
    split
    · omega
    · simp [hm]
  · unfold Local.effective_pos_pnl; simp only [Local.haircut_ratio, h, ite_true]
    split
    · omega
    · simp [hm]
  · unfold KeeperLocal.effective_pos_pnl; simp only [KeeperLocal.haircut_ratio, h, ite_true]
    split
    · omega
    · simp [hm]

/-! ## Bounds.1: `0 < price ≤ MAX_ORACLE_PRICE` -/

/-- **Bounds.1, trade.** A successful `execute_trade` (`colada.rs:2978`, check at 2999) was
    given an oracle price in `(0, MAX_ORACLE_PRICE]`. -/
theorem execute_trade_oracle_bounds {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (h : execute_trade M matcher e l u now o size = .ok e') :
    0 < o ∧ o ≤ MAX_ORACLE_PRICE := by
  refine ⟨?_, TradeCanon.execute_trade_oracle_le h⟩
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, _, _, hc, _⟩ := h
  unfold tradeChecks at hc
  obtain ⟨_, _, hc⟩ := ex_bind_ok.mp hc
  split at hc
  · cases hc
  split at hc
  · cases hc
  rename_i hn
  omega

/-- **Bounds.1, withdrawal.** A successful `withdraw` (`colada.rs:2747`, check at 2758) was given
    an oracle price in `(0, MAX_ORACLE_PRICE]`. -/
theorem withdraw_oracle_bounds {M : Nat} {e e' : RiskEngine} {i amt now o : Nat}
    (h : withdraw M e i amt now o = .ok e') : 0 < o ∧ o ≤ MAX_ORACLE_PRICE := by
  unfold withdraw at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, _, h⟩ := h
  by_cases hc : o = 0 ∨ o > MAX_ORACLE_PRICE
  · rw [if_pos hc] at h; cases h
  · omega

/-- **Bounds.1, crank.** A successful `keeper_crank` (`colada.rs:1703`, check at 1712) was given
    an oracle price in `(0, MAX_ORACLE_PRICE]`. -/
theorem keeper_crank_oracle_bounds {M caller now o : Nat} {rate : Int} {ap : Bool} {E E' : RiskEngine}
    {out : CrankOutcome} (h : (keeper_crank M caller now o rate ap).exec E = (.ok out, E')) :
    0 < o ∧ o ≤ MAX_ORACLE_PRICE := by
  by_cases hc : o = 0 ∨ o > MAX_ORACLE_PRICE
  · unfold keeper_crank at h
    simp only [hc, ite_true] at h
    rw [exec_bind] at h; cases h
  · omega

/-- **Bounds.1, liquidation.** A liquidation that closed something (`liquidate_at_oracle`
    returning `Ok(true)`, `colada.rs:2242`, check at 2254) was given an oracle price in
    `(0, MAX_ORACLE_PRICE]`. (On an unused slot it returns `Ok(false)` before the check, with
    nothing written but the clock.) -/
theorem liquidate_oracle_bounds {M i now o : Nat} {E E' : RiskEngine}
    (h : (liquidate_at_oracle M i now o).exec E = (.ok true, E')) :
    0 < o ∧ o ≤ MAX_ORACLE_PRICE := by
  have key : FQ.OkR (liquidate_at_oracle M i now o) E
      (fun b _ => b = true → 0 < o ∧ o ≤ MAX_ORACLE_PRICE) := by
    by_cases hc : o = 0 ∨ o > MAX_ORACLE_PRICE
    · unfold liquidate_at_oracle
      refine FQ.OkR_liftStep_bind _ _ _ _ (fun e1 _ => ?_)
      refine FQ.OkR_get_bind _ _ _ ?_
      refine FQ.OkR_ite _ _ _ _ _ (fun _ => FQ.OkR_pure _ _ _ (fun hb => by cases hb)) (fun _ => ?_)
      refine FQ.OkR_ite _ _ _ _ _ (fun _ => FQ.OkR_throw_bind _ _ _ _) (fun hn => absurd hc hn)
    · intro _ _ _ _; omega
  exact key _ _ h rfl

/-! ## Touch.4, Warmup.7: the order of `touch_account_full` -/

/-- **Touch.4 and Warmup.7** (`touch_account_full`, `colada.rs:2604–2650`). Every successful full
    touch is exactly, in this order: the clock (step 1), funding settlement against the stored
    index (step 2), the mark settlement to the oracle (step 3), the warmup restart with a new
    slope when the mark raised the account's unreserved positive PnL (§5.4), the maintenance fee
    (step 4), loss settlement and profit conversion (steps 5–6), and the fee-debt sweep
    (step 7), followed by the maintenance check. So a profit the mark has just realised always
    has its slope recomputed and its clock restarted BEFORE any conversion, and fees are charged
    after the mark and before the conversion. For every state, slot and price; no hypothesis. -/
theorem touch_account_full_steps {M : Nat} {e e' : RiskEngine} {i now o : Nat}
    (h : Local.touch_account_full M e i now o = .ok e') :
    ∃ e1 e2 e3 e4 e5 e6 fee,
      Local.set_current_slot_monotonic e now = .ok e1 ∧
      Local.touch_account M e1 i = .ok e2 ∧
      Local.settle_mark_to_oracle M e2 i o = .ok e3 ∧
      Local.restartWarmupIf M e3 i
        (decide (Local.availGross (Local.acc e3 i) > Local.availGross (Local.acc e2 i))) = .ok e4 ∧
      Local.settle_maintenance_fee M e4 i now o = .ok (e5, fee) ∧
      settle_warmup_to_capital M e5 i = .ok e6 ∧
      e' = Local.pay_fee_debt_from_capital e6 i := by
  unfold Local.touch_account_full at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, ⟨e5, fee⟩, h5, e6, h6, h7⟩ := h
  refine ⟨e1, e2, e3, e4, e5, e6, fee, h1, h2, h3, h4, h5, h6, ?_⟩
  revert h7
  split
  · split
    · intro h; cases h
    · intro h; cases h; rfl
  · intro h; cases h; rfl

end ColadaEngine.Percolator.SB2x
