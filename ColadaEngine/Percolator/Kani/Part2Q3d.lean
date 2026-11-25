/-
  `percolator/tests/kani.rs` harnesses 77, 78 and 84 (`proof_inv_preserved_by_add_user`,
  kani.rs:3854; `proof_inv_preserved_by_add_lp`, 3884; `proof_add_user_structural_integrity`,
  4181): the whole canonical invariant across `add_account` (`Accounts.lean`, `colada.rs:1055`,
  `1116`), combining wt/g's `add_account_inv` (`SlabInv`) and `add_account_PAI` (per-account
  part) with the account cap and cursors (proven here), and the used-slot count.
-/
import ColadaEngine.Percolator.Kani.Part2Q3c

namespace ColadaEngine.Percolator.Q3
open ColadaEngine.Percolator

theorem alloc_slot_frame {e e' : RiskEngine} {i : Nat} (h : alloc_slot e = .ok (e', i)) :
    e'.params = e.params ∧ e'.crank_cursor = e.crank_cursor ∧ e'.gc_cursor = e.gc_cursor ∧
      e'.liq_cursor = e.liq_cursor := by
  unfold alloc_slot at h
  split at h
  · cases h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Opening an account keeps the whole canonical invariant** (harnesses 77, 78, 84): wt/g's
    slab and per-account invariants, and the account cap and every cursor unchanged. For users and LPs alike, every fee, every state and value.
    Hypothesis: `MAX_ACCOUNTS ≤ u16::MAX` (colada.rs:41). -/
theorem add_account_canon {M : Nat} {e e' : RiskEngine} {kind : AccountKind} {prog ctx : Bytes32}
    {fee idx : Nat} (hinv : CanonInv M e) (hM : M ≤ U16_MAX)
    (h : add_account e kind prog ctx fee = .ok (e', idx)) :
    CanonInv M e' ∧ is_used M e idx = false ∧ is_used M e' idx = true := by
  obtain ⟨hs, ⟨c0, c1, c2, c3⟩, hpa⟩ := hinv
  obtain ⟨hslab, hfree, hnew⟩ := add_account_inv hs hM h
  have hPA := add_account_PAI hs hpa h
  refine ⟨⟨hslab, ?_, hPA⟩, hfree, hnew⟩
  simp only [add_account] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i e2 i2 halloc
  obtain ⟨f0, f1, f2, f3⟩ := alloc_slot_frame halloc
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨he', rfl⟩ := h
  have p0 : e'.params = e2.params := by rw [← he']; split <;> rfl
  have p1 : e'.crank_cursor = e2.crank_cursor := by rw [← he']; split <;> rfl
  have p2 : e'.gc_cursor = e2.gc_cursor := by rw [← he']; split <;> rfl
  have p3 : e'.liq_cursor = e2.liq_cursor := by rw [← he']; split <;> rfl
  exact ⟨by rw [p0, f0]; exact c0, by rw [p1, f1]; exact c1, by rw [p2, f2]; exact c2,
    by rw [p3, f3]; exact c3⟩

/-- `add_account` changes the occupancy of no slot but the one it allocates. -/
theorem add_account_used_frame {M : Nat} {e e' : RiskEngine} {kind : AccountKind}
    {prog ctx : Bytes32} {fee idx : Nat} (hs : SlabInv M e)
    (h : add_account e kind prog ctx fee = .ok (e', idx)) :
    ∀ j, j ≠ idx → is_used M e' j = is_used M e j := by
  have hfl : FreeListOK M e := hs.2.2.1
  have hus : e.used.size = BITMAP_WORDS M := hs.2.2.2.2.1
  simp only [add_account] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i e2 i2 halloc
  obtain ⟨_, _, _, hother, _⟩ := alloc_slot_fresh (M := M) (by exact hfl) (by exact hus) halloc
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨he', rfl⟩ := h
  have pu : e'.used = e2.used := by rw [← he']; split <;> rfl
  intro j hj
  rw [is_used_congr pu]; exact hother j hj

/-- **Opening an account adds exactly one used slot** (harness 84's `num_used_accounts ==
    before + 1`, and 77's `num_used_accounts ≥ 1`), under the slab invariant and
    `MAX_ACCOUNTS ≤ u16::MAX`. -/
theorem add_account_num_used {M : Nat} {e e' : RiskEngine} {kind : AccountKind}
    {prog ctx : Bytes32} {fee idx : Nat} (hinv : SlabInv M e) (hM : M ≤ U16_MAX)
    (h : add_account e kind prog ctx fee = .ok (e', idx)) :
    e'.num_used_accounts = e.num_used_accounts + 1 := by
  obtain ⟨hs', hfree, hnew⟩ := add_account_inv hinv hM h
  have hfr := add_account_used_frame hinv h
  have hus : e.used.size = BITMAP_WORDS M := hinv.2.2.2.2.1
  have hidx : idx < M := is_used_lt hnew
  have heq : usedSlots M e' = usedSlots M (set_used e idx) := by
    unfold usedSlots
    congr 1
    funext j
    rw [is_used_set_used M e idx j hidx hus]
    by_cases hj : j = idx
    · subst hj; simp [hnew]
    · rw [hfr j hj]; simp [hj]
  rw [hs'.1.2.2.2.2.2.2, hinv.1.2.2.2.2.2.2, heq, usedSlots_length_set_used hidx hus hfree]

end ColadaEngine.Percolator.Q3
