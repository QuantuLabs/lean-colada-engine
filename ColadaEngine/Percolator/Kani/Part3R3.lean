/-
  Kani harnesses 122–126, 134, 138, 145–147 of `percolator/tests/kani.rs` (continuation of
  `Part3*.lean`), restated for every `MAX_ACCOUNTS` and every value, about the executable model.
  See `docs/scope/r3.md` for the harness ↔ theorem map.
-/
import ColadaEngine.Percolator.Aggregates
import ColadaEngine.Percolator.Trading
namespace ColadaEngine.Percolator.Kani
open ColadaEngine.Percolator

theorem map_filter_eq_filterMap' {α β : Type} (f : α → β) (p : α → Bool) (l : List α) :
    (l.filter p).map f = l.filterMap (fun x => if p x then some (f x) else none) := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

theorem filterMap_congr' {α β : Type} {f g : α → Option β} {l : List α}
    (h : ∀ x ∈ l, f x = g x) : l.filterMap f = l.filterMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- One bitmap word: the slots its loop visits are the used slots of its 64-slot block. -/
theorem word_block (M k a : Nat) (W : Nat → Nat) (hW : W k = a) :
    (word_bits a).filterMap (fun b => if k * 64 + b < M then some (k * 64 + b) else none) =
    (List.range' (k * 64) 64).filter
      (fun i => decide (i < M) && (W (i / 64)).testBit (i % 64)) := by
  unfold word_bits
  rw [List.filterMap_filter, List.range'_eq_map_range, List.filter_map,
    map_filter_eq_filterMap']
  apply filterMap_congr'
  intro b hb
  have hb' : b < 64 := List.mem_range.mp hb
  have h1 : (k * 64 + b) / 64 = k := by omega
  have h2 : (k * 64 + b) % 64 = b := by omega
  simp only [Function.comp, h1, h2, hW, Nat.testBit_mod_two_pow, hb', decide_true, Bool.true_and]
  by_cases hm : k * 64 + b < M <;> by_cases ht : a.testBit b <;> simp [hm, ht]

theorem words_blocks (M : Nat) (W : Nat → Nat) :
    ∀ (l : List Nat) (k : Nat), (∀ j (h : j < l.length), l[j] = W (k + j)) →
    (l.zipIdx k).flatMap (fun (p : Nat × Nat) =>
        (word_bits p.1).filterMap
          (fun b => if p.2 * 64 + b < M then some (p.2 * 64 + b) else none)) =
      (List.range' (k * 64) (l.length * 64)).filter
        (fun i => decide (i < M) && (W (i / 64)).testBit (i % 64))
  | [], _, _ => by simp
  | a :: l, k, h => by
    have ha : W k = a := by have := h 0 (by simp); simpa using this.symm
    have ht := words_blocks M W l (k + 1) (fun j hj => by
      have := h (j + 1) (by simp; omega); simp at this; rw [this]; congr 1; omega)
    rw [List.zipIdx_cons, List.flatMap_cons, ht, word_block M k a W ha]
    have : (a :: l).length * 64 = 64 + l.length * 64 := by rw [List.length_cons, Nat.succ_mul]; omega
    rw [this, ← List.range'_append, List.filter_append]
    rw [show k * 64 + 1 * 64 = (k + 1) * 64 by omega]

theorem range_filter_cut (Q : Nat → Bool) (a b : Nat) (h : ∀ i, a ≤ i → Q i = false) :
    (List.range (a + b)).filter Q = (List.range a).filter Q := by
  rw [List.range_add, List.filter_append, List.filter_map]
  have : (List.range b).filter (Q ∘ fun x => a + x) = [] := by
    rw [List.filter_eq_nil_iff]; intro x _; simp [Function.comp, h (a + x) (by omega)]
  rw [this]; simp

theorem getD_out (a : Array Nat) (i : Nat) (h : a.size ≤ i) : a.getD i 0 = 0 := by
  unfold Array.getD; split <;> first | omega | rfl

theorem toList_get_eq_getD (a : Array Nat) (j : Nat) (h : j < a.toList.length) :
    a.toList[j] = a.getD j 0 := by
  unfold Array.getD; split
  · simp
  · simp at h; omega

/-- The Rust bitmap loop (`colada.rs:857/872`) visits exactly the used slots, ascending:
    no slot skipped, none visited twice, none past `MAX_ACCOUNTS`. For every bitmap array. -/
theorem used_indices_eq_usedSlots (M : Nat) (e : RiskEngine) :
    used_indices M e.used = usedSlots M e := by
  let Q : Nat → Bool := fun i => decide (i < M) && (e.used.getD (i / 64) 0).testBit (i % 64)
  have hb := words_blocks M (fun j => e.used.getD j 0) e.used.toList 0 (fun j hj => by
    rw [Nat.zero_add]; exact toList_get_eq_getD e.used j hj)
  have hl : e.used.toList.length = e.used.size := by simp
  unfold used_indices usedSlots
  refine Eq.trans hb ?_
  rw [Nat.zero_mul, ← List.range_eq_range', hl]
  have h1 : (List.range (e.used.size * 64 + M)).filter Q =
      (List.range (e.used.size * 64)).filter Q :=
    range_filter_cut Q _ _ (fun i hi => by
      have : e.used.getD (i / 64) 0 = 0 := getD_out _ _ (by omega)
      simp only [Q, this, Nat.zero_testBit, Bool.and_false])
  have h2 : (List.range (M + e.used.size * 64)).filter Q = (List.range M).filter Q :=
    range_filter_cut Q _ _ (fun i hi => by
      simp only [Q, Bool.and_eq_false_imp, decide_eq_true_eq]; intro h; omega)
  show (List.range (e.used.size * 64)).filter Q = _
  rw [← h1, Nat.add_comm, h2]
  apply List.filter_congr
  intro i hi
  have hi' : i < M := List.mem_range.mp hi
  have key := is_used_iff M e i
  cases hu : is_used M e i
  · have hn : ¬ (e.used.getD (i / 64) 0).testBit (i % 64) = true := fun h =>
      absurd (key.mpr ⟨hi', h⟩) (by simp [hu])
    simp only [Q, hi', decide_true, Bool.true_and]; simpa using hn
  · have := (key.mp hu).2
    simp only [Q, hi', decide_true, Bool.true_and, this]

/-- `u128::saturating_add` is `min(a + b, u128::MAX)`. -/
theorem u128_sat_add_min (a b : Nat) : u128_sat_add a b = min (a + b) U128_MAX := by
  simp only [u128_sat_add, satU, U128_MAX]
  generalize (2 ^ 128 - 1 : Nat) = K
  split
  · omega
  · split <;> omega

theorem recompute_fold (e : RiskEngine) (l : List Nat) (c p : Nat) :
    l.foldl (fun (s : Nat × Nat) idx =>
        (u128_sat_add s.1 (e.accounts.getD idx default).capital,
         if (e.accounts.getD idx default).pnl > 0
         then u128_sat_add s.2 (e.accounts.getD idx default).pnl.toNat else s.2))
      (min c U128_MAX, min p U128_MAX) =
    (min (c + (l.map fun i => (acct e i).capital).sum) U128_MAX,
     min (p + (l.map fun i => clamp_pos_i128 (acct e i).pnl).sum) U128_MAX) := by
  induction l generalizing c p with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have e1 : ∀ x, min (min c U128_MAX + x) U128_MAX = min (c + x) U128_MAX := fun x => by omega
    have e2 : ∀ x, min (min p U128_MAX + x) U128_MAX = min (p + x) U128_MAX := fun x => by omega
    rw [u128_sat_add_min, e1]
    split
    · rename_i hpos
      rw [u128_sat_add_min, e2, ih]
      simp only [acct, clamp_pos_i128, hpos, ite_true, Prod.mk.injEq]; constructor <;> omega
    · rename_i hpos
      rw [show min p U128_MAX = min (p + 0) U128_MAX by simp, ih]
      simp only [acct, clamp_pos_i128, hpos, ite_false, Prod.mk.injEq]; constructor <;> omega

/-- Harness 134 (`kani.rs:7119`), for every engine, every `MAX_ACCOUNTS` and every value.
    After `recompute_aggregates` the two money aggregates equal Kani's `inv_aggregates` sums:
    `c_tot` is the saturating total capital and `pnl_pos_tot` the saturating total positive
    PnL of exactly the used accounts (none skipped, none counted twice), so the haircut and
    the conservation check read the true totals. No hypothesis. -/
theorem recompute_aggregates_correct (M : Nat) (e : RiskEngine) :
    (recompute_aggregates M e).c_tot = min (sum_capital M e) U128_MAX ∧
    (recompute_aggregates M e).pnl_pos_tot = min (sum_pos_pnl M e) U128_MAX := by
  unfold recompute_aggregates for_each_used
  rw [used_indices_eq_usedSlots]
  have := recompute_fold e (usedSlots M e) 0 0
  simp only [Nat.zero_min, Nat.zero_add] at this
  rw [this]; exact ⟨rfl, rfl⟩

/-- Harness 134, exact form: when the true totals fit in `u128` (always, when every token in
    the vault is backed: `c_tot ≤ vault ≤ u128::MAX`), `recompute_aggregates` restores the
    first two aggregate equalities of `AggregatesExact`. The hypotheses are the u128 range of
    the sums, which Rust's saturating sums assume implicitly. -/
theorem recompute_aggregates_exact (M : Nat) (e : RiskEngine)
    (hc : sum_capital M e ≤ U128_MAX) (hp : sum_pos_pnl M e ≤ U128_MAX) :
    (recompute_aggregates M e).c_tot = sum_capital M e ∧
    (recompute_aggregates M e).pnl_pos_tot = sum_pos_pnl M e := by
  have ⟨h1, h2⟩ := recompute_aggregates_correct M e
  exact ⟨by rw [h1]; omega, by rw [h2]; omega⟩

/-- `recompute_aggregates` writes only `c_tot` and `pnl_pos_tot`: accounts, vault, insurance,
    open interest and LP aggregates are untouched (Kani 134 does not recompute OI either). -/
theorem recompute_aggregates_frame (M : Nat) (e : RiskEngine) :
    recompute_aggregates M e =
      { e with c_tot := (recompute_aggregates M e).c_tot,
               pnl_pos_tot := (recompute_aggregates M e).pnl_pos_tot } := rfl


/-! ## Margin at extreme values (harness 123) -/

theorem r3_sat_add_le (a b : Nat) : u128_sat_add a b ≤ a + b := by
  rw [u128_sat_add_min]; omega

theorem r3_sat_sub_le (a b : Nat) : u128_sat_sub a b ≤ a := by
  simp only [u128_sat_sub, satU]
  generalize (2 ^ 128 - 1 : Nat) = K
  split
  · omega
  · split <;> omega

theorem r3_sat_sub_le_max (a b : Nat) : u128_sat_sub a b ≤ U128_MAX := by
  simp only [u128_sat_sub, satU, U128_MAX]
  generalize (2 ^ 128 - 1 : Nat) = K
  split
  · omega
  · split <;> omega

theorem payDebt3_le (p : Nat × Nat × Nat) (d : Nat) :
    (payDebt3 p d).1 ≤ p.1 ∧ (payDebt3 p d).2.1 ≤ p.2.1 ∧ (payDebt3 p d).2.2 ≤ p.2.2 := by
  unfold payDebt3; dsimp only; omega

/-- Harness 123 (`kani.rs:6590`), fail-safe half, for every account, price and margin level:
    an account whose mark-to-market PnL overflows `i128` is valued at 0 and can NEVER pass a
    margin check (initial or maintenance), so an overflow cannot be used to open, withdraw or
    escape liquidation. No hypothesis. -/
theorem mark_overflow_never_above (e : RiskEngine) (a : Account) (o bps : Nat) (err : RiskError)
    (h : Local.mark_pnl_for_position a.position_size a.entry_price o = .error err) :
    account_equity_mtm_at_oracle e a o = 0 ∧ is_above_margin_bps_mtm e a o bps = false := by
  have h0 : account_equity_mtm_at_oracle e a o = 0 := by
    unfold account_equity_mtm_at_oracle; rw [h]
  refine ⟨h0, ?_⟩
  unfold is_above_margin_bps_mtm; simp [h0]

/-- Harness 123 (`kani.rs:6590`), value half, for every engine, account and oracle price: the
    mark-to-market equity a margin check uses never exceeds what the account could actually
    claim — its capital plus its haircut profit (`effective_pos_pnl`, `colada.rs:971`) plus its unrealised gain — and is a `u128`
    (no wrap at extreme capital, PnL, position or price). No hypothesis. -/
theorem account_equity_mtm_le_claims (e : RiskEngine) (a : Account) (o : Nat) (mark : Int)
    (h : Local.mark_pnl_for_position a.position_size a.entry_price o = .ok mark) :
    account_equity_mtm_at_oracle e a o ≤
      a.capital + Local.effective_pos_pnl e a.pnl + clamp_pos_i128 mark ∧
    account_equity_mtm_at_oracle e a o ≤ U128_MAX := by
  unfold account_equity_mtm_at_oracle; rw [h]; dsimp only
  generalize hp1 : payDebt3 (a.capital, Local.effective_pos_pnl e a.pnl, clamp_pos_i128 mark)
    (min a.pnl 0).natAbs = p1
  have b1 := payDebt3_le (a.capital, Local.effective_pos_pnl e a.pnl, clamp_pos_i128 mark)
    (min a.pnl 0).natAbs
  rw [hp1] at b1
  have b2 := payDebt3_le p1 (min mark 0).natAbs
  generalize payDebt3 p1 (min mark 0).natAbs = p2 at b2 ⊢
  refine ⟨?_, r3_sat_sub_le_max _ _⟩
  refine Nat.le_trans (r3_sat_sub_le _ _) ?_
  refine Nat.le_trans (r3_sat_add_le _ _) ?_
  have := r3_sat_add_le p2.1 p2.2.1
  simp only at b1 b2; omega

/-- The haircut used by the margin model (`Local.effective_pos_pnl`, wt/i) is the shared one. -/
theorem local_effective_pos_pnl_eq : Local.effective_pos_pnl = effective_pos_pnl := rfl

end ColadaEngine.Percolator.Kani
