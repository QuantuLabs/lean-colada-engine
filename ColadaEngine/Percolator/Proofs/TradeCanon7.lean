/-
  `NoSat` (`TradeInv.NoSat`) for a fill at any price between two traders with no position: the
  settlement phase writes no PnL, and the fill books `±t` with `|t| ≤ |oracle − price| · |size|`.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon6

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

theorem clamp_add_le (a t : Int) : clamp_pos_i128 (a + t) ≤ clamp_pos_i128 a + t.natAbs := by
  unfold clamp_pos_i128; split <;> split <;> omega

theorem clamp_sub_le (a t : Int) : clamp_pos_i128 (a - t) ≤ clamp_pos_i128 a + t.natAbs := by
  unfold clamp_pos_i128; split <;> split <;> omega

/-- **`NoSat` for an opening fill at any price.** When both traders are flat, no `u128` sum of
    the trade saturates as soon as the input's positive-PnL total plus the two traders' positive
    PnL plus twice `|oracle − price| · MAX_POSITION_ABS` (a bound on the fill's PnL `t`,
    `colada.rs:3160`: the fill size is bounded by `MAX_POSITION_ABS` through the new positions,
    `colada.rs:3146`) is below `2^127`, and the open interest has room for two maximal positions. -/
theorem noSat_flat {M : Nat} {e : RiskEngine} {l u now o px : Nat} {x : Int}
    (hu0 : (Local.acc e u).position_size = 0) (hl0 : (Local.acc e l).position_size = 0)
    (hroom : e.pnl_pos_tot + clamp_pos_i128 (Local.acc e u).pnl +
      clamp_pos_i128 (Local.acc e l).pnl + 2 * ((((o : Int) - px).natAbs) * MAX_POSITION_ABS) <
        2 ^ 127)
    (hoi : e.total_open_interest + 2 * MAX_POSITION_ABS ≤ U128_MAX) :
    TradeInv.NoSat M e l u now o px x := by
  refine ⟨hoi, fun e1 e2 e3 h1 h2 h3 => ?_, fun es una lna fee g hs hg => ?_⟩
  · have s1 := touch_account_flat hu0 h1
    have s2 := touch_account_flat (by rw [(touch_account_samePos h1).pos]; exact hl0) h2
    have s3 := settle_mark_flat
      (by rw [(touch_account_samePos h2).pos, (touch_account_samePos h1).pos]; exact hu0) h3
    refine ⟨by omega, by rw [s1.ppt]; omega, by rw [s2.ppt, s1.ppt]; omega,
      by rw [s3.ppt, s2.ppt, s1.ppt]; omega⟩
  · have s := tradeSettle_flat hu0 hl0 hs
    have sp := tradeSettle_samePos hs
    obtain ⟨gu, gl, _⟩ := Kani.tradeLegs_pnl hg
    obtain ⟨hpos, _, hbu, _, _⟩ := tradeLegs_ok hg
    rw [sp.pos, hu0, Int.zero_add] at hpos
    have hx : x.natAbs ≤ MAX_POSITION_ABS := by
      have h1 := TradeInv.sat_abs_toNat (TradeInv.ne_min_of_abs_le hbu)
      rw [hpos] at h1 hbu; omega
    have ht : ((((o : Int) - px) * x).tdiv 1000000).natAbs ≤
        ((o : Int) - px).natAbs * MAX_POSITION_ABS := by
      refine Nat.le_trans (Int.natAbs_tdiv_le_natAbs _ _) ?_
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ hx
    have c1 := clamp_add_le (Local.acc es u).pnl ((((o : Int) - px) * x).tdiv 1000000)
    have c2 := clamp_sub_le (Local.acc es l).pnl ((((o : Int) - px) * x).tdiv 1000000)
    rw [gu, gl]
    rw [s.pnl u] at c1
    rw [s.pnl l] at c2
    rw [s.ppt, s.pnl u, s.pnl l]
    omega

end ColadaEngine.Percolator.TradeCanon
