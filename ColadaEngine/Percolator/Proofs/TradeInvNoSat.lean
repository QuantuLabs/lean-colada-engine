/-
  `NoSat` (`Proofs/TradeInvFill.lean`): its open-interest clause from per-account bounds.
-/
import ColadaEngine.Percolator.Proofs.TradeInvFill

namespace ColadaEngine.Percolator.TradeInv
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani

theorem sum_map_le_mul {L : List Nat} {f : Nat → Nat} {B : Nat} (h : ∀ x ∈ L, f x ≤ B) :
    (L.map f).sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.succ_mul]; omega

/-- **The open interest has room for a trade** when every used account's position is within
    `MAX_POSITION_ABS` (every position write is bounded there, `colada.rs:3146`) and the slab is
    small enough that `M + 2` maximal positions fit a `u128` (`M` up to about `3.4·10^18`).
    This is the `oi` clause of `NoSat`, from bounds a caller can check on the input. -/
theorem noSat_oi_of_bounds {M : Nat} {e : RiskEngine} (ha : AggregatesExact M e)
    (hb : ∀ j, is_used M e j = true → (acct e j).position_size.natAbs ≤ MAX_POSITION_ABS)
    (hM : (M + 2) * MAX_POSITION_ABS ≤ U128_MAX) :
    e.total_open_interest + 2 * MAX_POSITION_ABS ≤ U128_MAX := by
  have hlen : (usedSlots M e).length ≤ M := by
    unfold usedSlots
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hs : e.total_open_interest ≤ (usedSlots M e).length * MAX_POSITION_ABS := by
    rw [ha.2.2.1]; unfold sum_abs_pos slotSum
    exact sum_map_le_mul (fun j hj => hb j (mem_usedSlots.1 hj))
  have := Nat.mul_le_mul_right MAX_POSITION_ABS hlen
  rw [Nat.add_mul] at hM
  omega

end ColadaEngine.Percolator.TradeInv
