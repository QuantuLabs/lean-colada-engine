/-
  The slab and crank-bound parts of `canonical_inv` after the `NoOpMatcher` trade between flat
  traders that opens harnesses 125 and 126 (`kani.rs:6701`, `6766`), with no hypothesis on the
  commit.
-/
import ColadaEngine.Percolator.Kani.FinalFOe

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani ColadaEngine.Percolator.TradeInv

/-- **A `NoOpMatcher` trade between flat traders keeps the slab invariant and the crank bounds**
    (harnesses 125, 126: the `SlabInv ∧ CrankBounds` parts of `canonical_inv`, which hold for
    every value of the size and oracle price). `PerAccountInv` (the per-account clauses) is not
    covered here. Hypotheses: `hinv`, `hcb`, the two parts before (the harnesses build their
    state with `add_user`, `add_lp`, `deposit`/`recompute_aggregates`); `hfu`, `hfl`, fresh
    accounts; `hb`, `hM`, the open-interest room (`noSat_oi_of_bounds`); `hroom`,
    `2·pnl_pos_tot < 2^127` (the harnesses' total is 0). -/
theorem noOp_flat_trade_slab {M : Nat} {e e' : RiskEngine} {l u now o : Nat} {size : Int}
    (hinv : SlabInv M e) (hcb : CrankBounds M e) (hfu : (acct e u).position_size = 0)
    (hfl : (acct e l).position_size = 0)
    (hb : ∀ j, is_used M e j = true → (acct e j).position_size.natAbs ≤ MAX_POSITION_ABS)
    (hM : (M + 2) * MAX_POSITION_ABS ≤ U128_MAX) (hroom : 2 * e.pnl_pos_tot < 2 ^ 127)
    (h : execute_trade M NoOpMatcher e l u now o size = .ok e') :
    SlabInv M e' ∧ CrankBounds M e' ∧ conservationFast e' = true := by
  obtain ⟨hl, hu, hul⟩ := execute_trade_checks h
  have hs := execute_trade_slab hinv ⟨by rw [hfu]; decide, by rw [hfl]; decide⟩
    (noSat_noOp_flat hinv.1 hu hl hul hfu hfl hb hM hroom) h
  exact ⟨hs, execute_trade_crankBounds hcb h, conservationFast_of_conserved hs.2.1⟩

end ColadaEngine.Percolator.FO
