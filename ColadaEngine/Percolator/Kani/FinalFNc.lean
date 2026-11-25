/-
  `percolator/tests/kani.rs` harness 122 (`proof_gap4_trade_partial_fill_diff_price_no_panic`):
  the canonical invariant after every successful trade through `PartialFillDiffPriceMatcher`,
  for every oracle price and every size.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon7
import ColadaEngine.Percolator.Kani.FinalFN
import ColadaEngine.Percolator.Kani.FinalFF4

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

theorem h122_ready : flatOpenReady h122Setup = true := by decide +kernel

/-- The matcher's price is never more than 100 000 away from the oracle. -/
theorem pfdp_gap (o : Nat) :
    ((o : Int) - (if o > 100000 then o - 100000 else 1 : Nat)).natAbs ≤ 100000 := by
  split <;> omega

/-- **Harness 122, for every oracle price and every size** (Kani: oracle in
    `[500 000, 1 500 000]`, size in `[50, 500]`): on the harness's state (which satisfies
    `canonical_inv`, checked by evaluation), every successful `execute_trade` through
    `PartialFillDiffPriceMatcher` — half the size, 100 000 below the oracle — leaves
    `canonical_inv` true. The fill books a trade PnL to both sides; it can neither break the
    aggregates nor the vault backing nor any account's bounds. -/
theorem kani122_inv :
    ∃ e user lp, h122Setup = some (e, user, lp) ∧ CanonInv 4 e ∧
      ∀ (o : Nat) (size : Int) (e' : RiskEngine),
        execute_trade 4 PartialFillDiffPriceMatcher e lp user 100 o size = .ok e' →
        CanonInv 4 e' := by
  obtain ⟨e, user, lp, hs, hinv, h1, h2, h3, h4, h5, h6, h7, h8⟩ := flatOpenReady_sound h122_ready
  refine ⟨e, user, lp, hs, hinv, fun o size e' h => ?_⟩
  refine TradeCanon.execute_trade_canon_noReserve hinv h1 h2 (fun ex hx => ?_) h
  unfold PartialFillDiffPriceMatcher at hx
  cases hx
  rw [← tl_acc_eq] at h3 h4 h5 h6
  refine TradeCanon.noSat_flat h3 h4 ?_ (by show e.total_open_interest + _ ≤ _; rw [h8]; decide)
  show e.pnl_pos_tot + clamp_pos_i128 (Local.acc e user).pnl +
    clamp_pos_i128 (Local.acc e lp).pnl + _ < _
  rw [h5, h6, h7]; dsimp only
  have hg := pfdp_gap o
  have hm : (((o : Int) - (if o > 100000 then o - 100000 else 1 : Nat)).natAbs) *
      MAX_POSITION_ABS ≤ 100000 * MAX_POSITION_ABS := Nat.mul_le_mul_right _ hg
  unfold MAX_POSITION_ABS at hm ⊢
  have hz : clamp_pos_i128 0 = 0 := by decide
  rw [hz]
  omega

end ColadaEngine.Percolator.Kani.FN
