/-
  `NoSat` (`TradeInv.NoSat`) for a fill at the oracle price between two traders whose funding is
  settled: the settlement phase writes only the mark PnL `(oracle − entry)·pos / 10^6`
  (`colada.rs:2539`), bounded by `|oracle − entry|·|pos|`.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon7
import ColadaEngine.Percolator.Proofs.SettleInv4
import ColadaEngine.Percolator.Proofs.Keeper

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

theorem pnl_modAcc_entry {e : RiskEngine} {i j o : Nat} :
    (Local.acc (Local.modAcc e i fun a => { a with entry_price := o }) j).pnl =
      (Local.acc e j).pnl := Kani.pnl_modAcc (fun _ => rfl)

/-- The mark (`colada.rs:2539`) of an account whose position, entry price and the oracle are in
    the engine's bounds: its PnL moves by exactly `(oracle − entry)·pos / 10^6` (truncated), no
    other PnL moves, and `pnl_pos_tot` grows by at most the new positive PnL. -/
theorem settle_mark_bounded {M : Nat} {e e' : RiskEngine} {i o : Nat}
    (hi : i < e.accounts.size)
    (hp : (Local.acc e i).position_size.natAbs ≤ MAX_POSITION_ABS)
    (he : (Local.acc e i).entry_price ≤ MAX_ORACLE_PRICE) (ho : o ≤ MAX_ORACLE_PRICE)
    (h : Local.settle_mark_to_oracle M e i o = .ok e') :
    (Local.acc e' i).pnl = (Local.acc e i).pnl +
      (((o : Int) - (Local.acc e i).entry_price) * (Local.acc e i).position_size).tdiv 1000000 ∧
    (∀ j, j ≠ i → (Local.acc e' j).pnl = (Local.acc e j).pnl) ∧
    e'.pnl_pos_tot ≤ e.pnl_pos_tot + clamp_pos_i128 (Local.acc e' i).pnl := by
  unfold Local.settle_mark_to_oracle at h
  split at h
  · cases h
  split at h
  · rename_i hp0
    cases h
    refine ⟨?_, fun j _ => pnl_modAcc_entry, Nat.le_add_right _ _⟩
    rw [pnl_modAcc_entry, hp0]; simp
  · simp only [ex_bind_ok, ex_pure_ok, okOr_ok] at h
    obtain ⟨m, hm, np, hnp, rfl⟩ := h
    rw [← FS.mark_pnl_eq, mark_pnl_no_overflow _ _ _ hp he ho] at hm
    cases hm
    have hnp' := i128_checked_add_some hnp
    subst hnp'
    refine ⟨?_, fun j hj => ?_, ?_⟩
    · rw [pnl_modAcc_entry, Q3.set_pnl_acc hi]
    · rw [pnl_modAcc_entry]
      have := Kani.set_pnl_keeps (e := e) (p := (Local.acc e i).pnl +
        (((o : Int) - (Local.acc e i).entry_price) * (Local.acc e i).position_size).tdiv 1000000)
        (Ne.symm hj)
      unfold Kani.Keeps at this; rw [this]
    · rw [pnl_modAcc_entry, Q3.set_pnl_acc hi]
      show (Local.set_pnl e i _).pnl_pos_tot ≤ _
      unfold Local.set_pnl; dsimp only
      show u128_sat_sub _ _ ≤ _
      refine Nat.le_trans (u128_sat_sub_le _ _) (Nat.le_trans Local.u128_sat_add_le ?_)
      rw [TradeInv.posPart_eq_clamp]; exact Nat.le_refl _

/-- Funding settlement of an account already at the global funding index (`colada.rs:2479`)
    writes only the (equal) index back. -/
theorem touch_account_settled {M : Nat} {e e' : RiskEngine} {i : Nat}
    (hs : (Local.acc e i).funding_index = e.funding_index_qpb_e6)
    (h : Local.touch_account M e i = .ok e') :
    e' = Local.modAcc e i (fun a => { a with funding_index := e.funding_index_qpb_e6 }) := by
  unfold Local.touch_account at h
  split at h
  · cases h
  unfold Local.settle_account_funding at h
  simp only [ex_bind_ok, ex_pure_ok, okOr_ok] at h
  obtain ⟨d, hd, e1, h1, rfl⟩ := h
  have hd' := i128_checked_sub_some hd
  rw [hs, Int.sub_self] at hd'
  subst hd'
  unfold Local.fundingPayStep at h1
  rw [if_neg (by simp)] at h1
  simp only [ex_pure_ok] at h1; subst h1; rfl

end ColadaEngine.Percolator.TradeCanon
