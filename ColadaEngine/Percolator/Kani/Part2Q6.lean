/-
  `percolator/tests/kani.rs` harnesses 79–82, 84, 86, 87, 88, 89, 90 (open halves), continuing
  `docs/scope/q3.md`. Model files: `Accounts.lean`, `Fees.lean` (wt/g) through wt/g's
  `Proofs/Accounts.lean` and the Q3 files.
-/
import ColadaEngine.Percolator.Kani.Part2Q3d

namespace ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator

/-- A free list that never repeats a slot cannot point a slot at itself. -/
theorem freeChain_next_ne {nf : Array Nat} {h : Nat} {l : List Nat} (c : FreeChain nf h l)
    (hnd : l.Nodup) (hne : h ≠ U16_MAX) : nf.getD h 0 ≠ h := by
  intro heq
  obtain ⟨tail, rfl, ct⟩ := c.cons_inv hne
  rw [heq] at ct
  obtain ⟨tail2, rfl, -⟩ := ct.cons_inv hne
  simp at hnd

/-- **Opening an account hands out the free-list head and moves the head on** (harness 84, the
    "free_head advanced" half): the new slot is the old `free_head`, the new `free_head` is that
    slot's `next_free` successor, and it differs from the old head, so the same slot is never
    handed out twice in a row. For every engine meeting wt/g's slab invariant (`SlabInv`, which
    Kani's `inv_structural` asserts on the fresh engine), every fee and every `MAX_ACCOUNTS`.
    Kani's `free_head ≠ u16::MAX` assumption is dropped: success already implies it
    (`alloc_slot`, colada.rs:1005). -/
theorem add_account_free_head {M : Nat} {e e' : RiskEngine} {kind : AccountKind}
    {prog ctx : Bytes32} {fee idx : Nat} (hinv : SlabInv M e)
    (h : add_account e kind prog ctx fee = .ok (e', idx)) :
    idx = e.free_head ∧ e'.free_head = e.next_free.getD e.free_head 0 ∧
      e'.free_head ≠ e.free_head := by
  obtain ⟨-, -, hf, -⟩ := hinv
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
  unfold alloc_slot at halloc
  split at halloc
  · cases halloc
  rename_i hne
  simp only [Except.ok.injEq, Prod.mk.injEq] at halloc
  obtain ⟨rfl, rfl⟩ := halloc
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨he', rfl⟩ := h
  have hFH : e'.free_head = e.next_free.getD e.free_head 0 := by rw [← he']; split <;> rfl
  refine ⟨rfl, hFH, ?_⟩
  obtain ⟨l, hc, hnd, -⟩ := hf
  rw [hFH]
  exact freeChain_next_ne hc hnd hne

/-- The `garbage_collect_dust` scan never changes which slots are used (it only charges fees and
    writes off PnL); freeing happens after the scan. -/
theorem gc_scan_used {M start : Nat} (hM : 0 < M) : ∀ (offs : List Nat) (e : RiskEngine) (q : List Nat),
    SlabInv M e → e.pnl_pos_tot ≤ U128_MAX → (gc_scan M start offs e q).1.used = e.used := by
  intro offs
  induction offs with
  | nil => intro e q _ _; rfl
  | cons o rest ih =>
    intro e q hinv hP
    simp only [gc_scan]
    split
    · rfl
    have hidx : (start + o) &&& ACCOUNT_IDX_MASK M < M :=
      Nat.lt_of_le_of_lt Nat.and_le_right (by unfold ACCOUNT_IDX_MASK; omega)
    obtain ⟨v1, v2, v3, -, -⟩ := gc_visit_spec hinv hP hidx
    generalize hv : gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v at v1 v2 v3
    obtain ⟨e1, b⟩ := v
    exact (ih e1 _ v1 v2).trans v3

theorem u16_sat_sub_one_le (n : Nat) : u16_sat_sub n 1 ≤ n := by
  unfold u16_sat_sub satU; split <;> (try split) <;> omega

theorem u16_sat_sub_one_lt {n : Nat} (h : 0 < n) : u16_sat_sub n 1 < n := by
  unfold u16_sat_sub satU; split <;> (try split) <;> omega

theorem free_fold_num_used : ∀ (q : List Nat) (E : RiskEngine),
    (q.foldl free_slot E).num_used_accounts ≤ E.num_used_accounts := by
  intro q
  induction q with
  | nil => intro E; exact Nat.le_refl _
  | cons j t ih =>
    intro E
    exact Nat.le_trans (ih (free_slot E j)) (u16_sat_sub_one_le _)

/-- **Garbage collection that frees an account lowers the used-account count** (harness 90, the
    `freed > 0` half): if `garbage_collect_dust` reports freeing any slot, `num_used_accounts` ends
    strictly below its value before, so a freed slot is really given back. For every engine meeting
    wt/g's slab invariant and every power-of-two `MAX_ACCOUNTS ≤ u16::MAX`, not only Kani's single
    dust account at `MAX_ACCOUNTS = 4`.
    Hypotheses: `hinv` — Kani's `canonical_inv` (structural and aggregate part) before;
    `hpow`, `hM` — `colada.rs:41` asserts `MAX_ACCOUNTS` is a power of two fitting `u16`;
    `hP` — `pnl_pos_tot` is a `u128` (`RiskEngine.WF`). -/
theorem garbage_collect_dust_num_used {M : Nat} {e : RiskEngine} (hinv : SlabInv M e)
    (hpow : ∃ k, M = 2 ^ k) (hP : e.pnl_pos_tot ≤ U128_MAX)
    (hfreed : 0 < (garbage_collect_dust M e).2) :
    (garbage_collect_dust M e).1.num_used_accounts < e.num_used_accounts := by
  obtain ⟨k, rfl⟩ := hpow
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hn : ((List.range (min ACCOUNTS_PER_CRANK (2 ^ k))).map
      (fun o => (e.gc_cursor + o) &&& ACCOUNT_IDX_MASK (2 ^ k))).Nodup := by
    refine nodup_map_of_inj_on List.nodup_range ?_
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    unfold ACCOUNT_IDX_MASK at hab
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at hab
    exact add_mod_inj (by omega) (by omega) hab
  obtain ⟨g1, -, g3⟩ := gc_scan_spec hpos _ e [] hinv hP List.nodup_nil (by simp) hn (by simp)
  have gu := gc_scan_used hpos (start := e.gc_cursor)
    (List.range (min ACCOUNTS_PER_CRANK (2 ^ k))) e [] hinv hP
  have hN : e.num_used_accounts = (usedSlots (2 ^ k) e).length := hinv.1.2.2.2.2.2.2
  unfold garbage_collect_dust at hfreed ⊢
  dsimp only at hfreed ⊢
  generalize gc_scan (2 ^ k) e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK (2 ^ k))) e [] = res
    at g1 g3 gu hfreed ⊢
  obtain ⟨e1, q⟩ := res
  cases q with
  | nil => simp at hfreed
  | cons j t =>
    have hN1 : e1.num_used_accounts = (usedSlots (2 ^ k) e1).length := g1.1.2.2.2.2.2.2
    have hU : usedSlots (2 ^ k) e1 = usedSlots (2 ^ k) e := by
      unfold usedSlots; congr 1; funext i; exact is_used_congr gu i
    have hj : is_used (2 ^ k) e1 j = true := (g3 j List.mem_cons_self).1
    have hmem : j ∈ usedSlots (2 ^ k) e1 := by
      unfold usedSlots
      exact List.mem_filter.2 ⟨List.mem_range.2 (is_used_lt hj), hj⟩
    have hpos1 : 0 < e1.num_used_accounts := by
      rw [hN1]; exact List.length_pos_of_mem hmem
    simp only [List.foldl_cons]
    refine Nat.lt_of_le_of_lt (free_fold_num_used t _) ?_
    change u16_sat_sub e1.num_used_accounts 1 < _
    rw [hN, ← hU, ← hN1]
    exact u16_sat_sub_one_lt hpos1

end ColadaEngine.Percolator.Q6
