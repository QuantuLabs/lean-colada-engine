/-
  Harness 72 (`crank_bounds_respected`, kani.rs:3614), intermediate step: one visit of the
  keeper-crank loop never moves the loop's slot index or its scanned-slot counter.
-/
import ColadaEngine.Percolator.Kani.Part2Q2b

namespace ColadaEngine.Percolator
open KeeperLocal

/-- The loop record keeps its slot index and scanned-slot counter, and has counted one more
    processed account. -/
def VisitKeeps (i n p : Nat) (s : CrankLoop) : Prop :=
  s.idx = i ∧ s.slots_scanned = n ∧ s.accounts_processed = p

set_option maxHeartbeats 1000000 in
attribute [local irreducible] OkPost in
/-- One visit of an occupied slot (`colada.rs:1773–1858`) only counts the account as processed
    and updates budgets and counters: the loop's slot index and scanned-slot counter are what
    they were, so the cursor arithmetic of the loop (`crank_loop_orbit`) is unaffected by what the
    visit does to the account. For every state, slot, oracle and loop record. -/
theorem crank_visit_keeps (M idx now_slot oracle_price : Nat) (fra : Bool) (s : CrankLoop) :
    OkPost (crank_visit M idx now_slot oracle_price fra s)
      (VisitKeeps s.idx s.slots_scanned (s.accounts_processed + 1)) := by
  simp only [crank_visit]
  repeat' first
    | (intro r hr)
    | (refine OkPost_bind' (OkPost_strict_chkU _ _) ?_)
    | (refine OkPost_bind' (Q := VisitKeeps s.idx s.slots_scanned (s.accounts_processed + 1)) ?_ ?_)
    | (apply OkPost_bind; intro _)
    | (refine OkPost_ite' (fun hc => ?_) (fun hc => ?_))
    | split
    | (apply OkPost_pure; exact ⟨rfl, rfl, rfl⟩)
    | (apply OkPost_pure; unfold VisitKeeps at *; (try dsimp only at *); omega)

end ColadaEngine.Percolator
