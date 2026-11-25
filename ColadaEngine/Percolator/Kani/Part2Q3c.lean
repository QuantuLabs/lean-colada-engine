/-
  `percolator/tests/kani.rs` harnesses 90 and 91 (`proof_gc_dust_preserves_inv`, kani.rs:4453;
  `proof_gc_dust_structural_integrity`, kani.rs:4489): the whole `canonical_inv` after
  `garbage_collect_dust` (`Fees.lean`, `colada.rs:1568`), assembled from wt/g's
  `garbage_collect_dust_inv` (`SlabInv`), `garbage_collect_dust_PAI` (per-account part) and
  `garbage_collect_dust_cursor`, plus the frame proven here (account cap, crank and
  liquidation cursors untouched).
-/
import ColadaEngine.Percolator.Kani.Part2Q3b

namespace ColadaEngine.Percolator.Q3
open ColadaEngine.Percolator

/-- Parameters and the crank and liquidation cursors of a state. -/
def Fr (E E' : RiskEngine) : Prop :=
  E'.params = E.params ∧ E'.crank_cursor = E.crank_cursor ∧ E'.liq_cursor = E.liq_cursor

theorem charge_fr (E : RiskEngine) (idx now dt : Nat) : Fr E (charge_maintenance_fee E idx now dt).1 := by
  unfold charge_maintenance_fee
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem swallow_fr (M : Nat) (E : RiskEngine) (idx now : Nat) :
    Fr E (swallowState (settle_maintenance_fee_best_effort_for_crank M E idx now) E) := by
  unfold swallowState settle_maintenance_fee_best_effort_for_crank
  split
  · rename_i e' _ hr
    split at hr
    · cases hr
    dsimp only at hr
    split at hr
    · have := congrArg Prod.fst (Except.ok.inj hr)
      simp only at this
      rw [← this]; exact ⟨rfl, rfl, rfl⟩
    · have := congrArg Prod.fst (Except.ok.inj hr)
      simp only at this
      rw [← this]; exact charge_fr _ _ _ _
  · exact ⟨rfl, rfl, rfl⟩

theorem snap_fr (E : RiskEngine) (idx : Nat) : Fr E (gc_snap_and_writeoff E idx) := by
  unfold gc_snap_and_writeoff
  dsimp only
  have h1 : Fr E (if (acct E idx).funding_index ≠ E.funding_index_qpb_e6 then
      setAcct E idx { acct E idx with funding_index := E.funding_index_qpb_e6 } else E) := by
    split
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  generalize (if (acct E idx).funding_index ≠ E.funding_index_qpb_e6 then
      setAcct E idx { acct E idx with funding_index := E.funding_index_qpb_e6 } else E) = E1 at h1 ⊢
  split
  · exact h1
  · exact h1

/-- A GC visit writes no parameter and neither the crank nor the liquidation cursor. -/
theorem gc_visit_fields (M : Nat) (E : RiskEngine) (idx : Nat) :
    (gc_visit M E idx).1.params = E.params ∧ (gc_visit M E idx).1.crank_cursor = E.crank_cursor ∧
      (gc_visit M E idx).1.liq_cursor = E.liq_cursor := by
  unfold gc_visit
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  split
  · exact ⟨rfl, rfl, rfl⟩
  have hs := swallow_fr M E idx E.current_slot
  generalize swallowState (settle_maintenance_fee_best_effort_for_crank M E idx E.current_slot) E = E1
    at hs ⊢
  split
  · exact hs
  · obtain ⟨a1, a2, a3⟩ := snap_fr E1 idx
    exact ⟨a1.trans hs.1, a2.trans hs.2.1, a3.trans hs.2.2⟩

theorem gc_scan_fields (M start : Nat) : ∀ (offs : List Nat) (E : RiskEngine) (q : List Nat),
    (gc_scan M start offs E q).1.params = E.params ∧
    (gc_scan M start offs E q).1.crank_cursor = E.crank_cursor ∧
    (gc_scan M start offs E q).1.liq_cursor = E.liq_cursor := by
  intro offs
  induction offs with
  | nil => intro E q; exact ⟨rfl, rfl, rfl⟩
  | cons o rest ih =>
    intro E q
    simp only [gc_scan]
    split
    · exact ⟨rfl, rfl, rfl⟩
    have hf := gc_visit_fields M E ((start + o) &&& ACCOUNT_IDX_MASK M)
    generalize gc_visit M E ((start + o) &&& ACCOUNT_IDX_MASK M) = v at hf
    obtain ⟨e1, b⟩ := v
    obtain ⟨f1, f2, f3⟩ := hf
    obtain ⟨i1, i2, i3⟩ := ih e1 (if b = true then q ++ [(start + o) &&& ACCOUNT_IDX_MASK M] else q)
    exact ⟨i1.trans f1, i2.trans f2, i3.trans f3⟩

theorem free_fold_fields : ∀ (l : List Nat) (E : RiskEngine),
    (l.foldl free_slot E).params = E.params ∧ (l.foldl free_slot E).crank_cursor = E.crank_cursor ∧
      (l.foldl free_slot E).gc_cursor = E.gc_cursor ∧ (l.foldl free_slot E).liq_cursor = E.liq_cursor := by
  intro l
  induction l with
  | nil => intro E; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons h t ih => intro E; exact ih (free_slot E h)

/-- **Garbage collection keeps the whole canonical invariant** (harnesses 90 and 91): wt/g's
    slab invariant and per-account invariant, the account cap and the crank and liquidation
    cursors untouched, the GC cursor inside the slab. For every state, every value and every
    power-of-two `MAX_ACCOUNTS ≤ u16::MAX` (`colada.rs:41` asserts the power of two).
    Hypothesis `hP`: the profit total is a `u128` (`RiskEngine.WF`). -/
theorem garbage_collect_dust_canon {M : Nat} {e : RiskEngine} (hinv : CanonInv M e)
    (hpow : ∃ k, M = 2 ^ k) (hM : M ≤ U16_MAX) (hP : e.pnl_pos_tot ≤ U128_MAX) :
    CanonInv M (garbage_collect_dust M e).1 := by
  obtain ⟨hslab, ⟨c0, c1, _, c3⟩, hpa⟩ := hinv
  have hM' : M ≤ 2 ^ 16 := by unfold Percolator.U16_MAX at hM; omega
  have g4 := gc_scan_fields M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e []
  refine ⟨garbage_collect_dust_inv hslab hpow hM hP, ⟨?_, ?_, garbage_collect_dust_cursor hpow hM', ?_⟩,
    garbage_collect_dust_PAI hslab hpa hpow hP⟩
  all_goals
    unfold garbage_collect_dust
    dsimp only
    generalize gc_scan M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e [] = res at g4 ⊢
    obtain ⟨e1, q⟩ := res
    obtain ⟨f1, f2, _, f4⟩ := free_fold_fields q
      { e1 with gc_cursor := usize_as_u16 ((e.gc_cursor + min ACCOUNTS_PER_CRANK M) &&& ACCOUNT_IDX_MASK M) }
    obtain ⟨s1, s2, s3⟩ := g4
  · rw [f1]; show e1.params.max_accounts = M; rw [s1]; exact c0
  · rw [f2]; exact s2 ▸ c1
  · rw [f4]; exact s3 ▸ c3

end ColadaEngine.Percolator.Q3
