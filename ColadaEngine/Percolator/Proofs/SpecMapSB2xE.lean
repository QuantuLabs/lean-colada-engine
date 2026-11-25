/-
  Liq.3 of `percolator/spec.md` (what runs right after a liquidation close) on the executable
  `oracle_close_position_core` (`Percolator/Liquidation.lean`, `colada.rs:2162`). The clause
  map is `docs/SPEC_MAP_SB.md`.
-/
import ColadaEngine.Percolator.Proofs.CrankCanon3

namespace ColadaEngine.Percolator.SB2x
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.FQ
set_option autoImplicit false

/-- Writing a zero PnL leaves the slot with zero PnL (also past the slab end). -/
theorem acct_set_pnl_zero (e : RiskEngine) (i : Nat) : (KeeperLocal.acct (KeeperLocal.set_pnl e i 0) i).pnl = 0 := by
  unfold KeeperLocal.set_pnl KeeperLocal.acct KeeperLocal.setAcct
  dsimp only
  by_cases hi : i < e.accounts.size
  · simp [Array.getD, Array.setIfInBounds, hi]
  · simp [Array.getD, Array.setIfInBounds, hi]; rfl

/-- **Liq.3, loss part.** Every successful full close at the oracle that closed a position
    (`oracle_close_position_core`, `colada.rs:2162`, used by liquidation, the dust close and
    force-realize) leaves the account with no negative PnL: right after the close the realised
    loss is paid from capital and any part capital cannot cover is written off
    (`settle_warmup_to_capital`, then the write-off at `colada.rs:2219`), so no loss survives the
    liquidation to be charged later. For every state, slot and price; no hypothesis. -/
theorem close_core_no_loss (M i o : Nat) (E : RiskEngine) :
    OkR (oracle_close_position_core M i o) E
      (fun r E' => r.position_was_closed = true → 0 ≤ (KeeperLocal.acct E' i).pnl) := by
  unfold oracle_close_position_core
  refine OkR_get_bind _ _ _ ?_
  refine OkR_ite _ _ _ _ _ (fun _ => OkR_pure _ _ _ (fun h => by cases h)) (fun _ => ?_)
  repeat' (first
    | (refine OkR_get_bind _ _ _ ?_
       refine OkR_ite _ _ _ _ _ (fun hn => OkR_bind _ _ _ _ (fun _ E1 h1 => ?_)) (fun hn => OkR_pure_bind _ _ _ _ ?_)
       · rw [exec_set] at h1; cases h1
         refine OkR_get_bind _ _ _ (OkR_pure _ _ _ (fun _ => ?_))
         rw [acct_set_pnl_zero]; exact Int.le_refl 0
       · refine OkR_get_bind _ _ _ (OkR_pure _ _ _ (fun _ => ?_))
         omega)
    | (refine OkR_bind _ _ _ _ (fun _ _ _ => ?_))
    | (refine OkR_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)))

end ColadaEngine.Percolator.SB2x
