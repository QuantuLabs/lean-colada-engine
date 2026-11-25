/-
  Splitting a loss between its covered and uncovered parts neither creates nor loses money.

  Every theorem is about the specifications in `ColadaEngine/Spec/Partition.lean`. Notation in
  the comments: `D = scale * 2^64`, `P = p_lo * 10^6`; `atoms * P / D` is the exact quote value
  of `atoms` at the low price, `loss * D / P` the exact number of atoms worth `loss`.
-/
import ColadaEngine.Proofs.Rounding
import ColadaEngine.Spec.Partition

namespace ColadaEngine

open Convert Lemmas

/-! ## Reading a successful partition -/

theorem Lemmas.pure_eq_ok {ε α} (x : α) : (pure x : Except ε α) = .ok x := rfl

theorem capQuoteWide_le_value (v cap : Nat) : capQuoteWide v cap ≤ v := by
  unfold capQuoteWide
  split
  · omega
  · exact Nat.mod_le _ _

theorem capQuoteWide_le_cap (v cap : Nat) : capQuoteWide v cap ≤ cap := by
  unfold capQuoteWide
  split
  · omega
  · exact Nat.le_trans (Nat.mod_le _ _) (by omega)

/-- What a successful `final_debit_partition` returns: the theoretical debit
    `ceil(loss * D / P)`; then either it fits the eligible atoms and the whole loss is
    covered by debiting it, or every eligible atom is debited and the covered part is their
    value at `p_lo`, rounded down and capped by the loss. -/
theorem finalDebitPartition_ok {loss d eligible : Nat} {pr : PriceBoundsQ64}
    {r : FinalDebitPartition} (h : finalDebitPartition loss pr d eligible = .ok r) :
    ∃ s, collateralScale d = .ok s ∧ 0 < pr.pLo ∧
      r.theoreticalDebitAtomsWide = ceilDiv (loss * (s * Q64)) (pr.pLo * E6) ∧
      ((r.theoreticalDebitAtomsWide ≤ eligible ∧
          r.debitedAtoms = r.theoreticalDebitAtomsWide ∧
          r.coveredLossQuoteE6 = loss ∧ r.uncoveredLossQuoteE6 = 0) ∨
        (eligible < r.theoreticalDebitAtomsWide ∧ r.debitedAtoms = eligible ∧
          r.coveredLossQuoteE6 = capQuoteWide (eligible * (pr.pLo * E6) / (s * Q64)) loss ∧
          r.uncoveredLossQuoteE6 = loss - r.coveredLossQuoteE6)) := by
  unfold finalDebitPartition at h
  simp only [bind_ok] at h
  obtain ⟨s, hs, t, ht, h⟩ := h
  obtain ⟨s', hs', hp, rfl⟩ := atomsDebitCeilWide_ok ht
  cases scale_unique hs hs'
  refine ⟨s, hs, hp, ?_⟩
  by_cases hc : ceilDiv (loss * (s * Q64)) (pr.pLo * E6) ≤ eligible
  · simp only [decide_eq_true hc, ↓reduceIte, bind_ok, pure_ok, tryU64_ok] at h
    obtain ⟨_, ⟨_, rfl⟩, _, rfl, h⟩ := h
    rw [ite_pos' (Nat.le_refl _)] at h
    simp only [bind_ok, pure_ok] at h
    obtain ⟨_, rfl, rfl⟩ := h
    exact ⟨rfl, Or.inl ⟨hc, rfl, rfl, Nat.sub_self _⟩⟩
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, bind_ok, pure_ok] at h
    obtain ⟨_, rfl, v, hv, _, rfl, h⟩ := h
    obtain ⟨s'', hs'', _, rfl⟩ := quoteE6FloorWide_ok hv
    cases scale_unique hs hs''
    split at h
    · simp only [bind_ok, pure_ok] at h
      obtain ⟨_, rfl, rfl⟩ := h
      exact ⟨rfl, Or.inr ⟨Nat.lt_of_not_le hc, rfl, rfl, rfl⟩⟩
    · rw [bind_ok] at h
      obtain ⟨_, h, _⟩ := h
      exact absurd h (throw_ne_ok _ _)

theorem sub_pos_lt {u c l : Nat} (h : u = l - c) (hu : 0 < u) : c < l := by omega

theorem lt_of_min_lt {v l : Nat} (h : min v l < l) : v < l := by omega

/-! ## Conservation -/

/-- The covered and uncovered parts always add up to the loss: the split creates no money
    and loses none. -/
theorem finalDebitPartition_conserves {loss d eligible : Nat} {pr : PriceBoundsQ64}
    {r : FinalDebitPartition} (h : finalDebitPartition loss pr d eligible = .ok r) :
    r.coveredLossQuoteE6 + r.uncoveredLossQuoteE6 = loss := by
  obtain ⟨s, _, _, _, ⟨_, _, h1, h2⟩ | ⟨_, _, h1, h2⟩⟩ := finalDebitPartition_ok h
  · omega
  · have := capQuoteWide_le_cap (eligible * (pr.pLo * E6) / (s * Q64)) loss
    omega

/-- A user is never debited more atoms than were eligible. -/
theorem finalDebitPartition_debit_le_eligible {loss d eligible : Nat} {pr : PriceBoundsQ64}
    {r : FinalDebitPartition} (h : finalDebitPartition loss pr d eligible = .ok r) :
    r.debitedAtoms ≤ eligible := by
  obtain ⟨_, _, _, _, ⟨h0, h1, _, _⟩ | ⟨_, h1, _, _⟩⟩ := finalDebitPartition_ok h <;> omega

/-- The covered loss is backed: the atoms actually debited are worth, at `p_lo`, at least the
    loss booked as covered. No bad debt can be hidden as "covered". -/
theorem finalDebitPartition_covered_backed {loss d eligible s : Nat} {pr : PriceBoundsQ64}
    {r : FinalDebitPartition} (h : finalDebitPartition loss pr d eligible = .ok r)
    (hs : collateralScale d = .ok s) :
    r.coveredLossQuoteE6 * (s * Q64) ≤ r.debitedAtoms * (pr.pLo * E6) := by
  obtain ⟨s', hs', hp, ht, ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩⟩ := finalDebitPartition_ok h <;>
    cases scale_unique hs hs'
  · rw [h1, h2, ht]
    exact (ceil_bounds _ _ (P_pos hp)).1
  · rw [h1, h2]
    have := capQuoteWide_le_value (eligible * (pr.pLo * E6) / (s * Q64)) loss
    exact Nat.le_trans (Nat.mul_le_mul_right _ this)
      (floor_bounds _ _ (D_pos hs)).1

/-- The uncovered part is zero exactly when the eligible atoms, valued at `p_lo`, are worth at
    least the loss (equivalently, when the theoretical debit fits the eligible atoms). -/
theorem finalDebitPartition_uncovered_zero_iff {loss d eligible s : Nat} {pr : PriceBoundsQ64}
    {r : FinalDebitPartition} (h : finalDebitPartition loss pr d eligible = .ok r)
    (hs : collateralScale d = .ok s) :
    (r.uncoveredLossQuoteE6 = 0 ↔ loss * (s * Q64) ≤ eligible * (pr.pLo * E6)) ∧
    (r.uncoveredLossQuoteE6 = 0 ↔ r.theoreticalDebitAtomsWide ≤ eligible) := by
  obtain ⟨s', hs', hp, ht, hcase⟩ := finalDebitPartition_ok h
  cases scale_unique hs hs'
  have key : r.theoreticalDebitAtomsWide ≤ eligible ↔ loss * (s * Q64) ≤ eligible * (pr.pLo * E6) := by
    rw [ht]; exact ceil_le_iff _ _ _ (P_pos hp)
  rcases hcase with ⟨h0, _, _, h3⟩ | ⟨h0, _, h2, h3⟩
  · exact ⟨⟨fun _ => key.mp h0, fun _ => h3⟩, ⟨fun _ => h0, fun _ => h3⟩⟩
  · have hshort : eligible * (pr.pLo * E6) < loss * (s * Q64) :=
      Nat.lt_of_not_le (fun hle => Nat.not_le_of_lt h0 (key.mpr hle))
    have hv : eligible * (pr.pLo * E6) / (s * Q64) < loss :=
      (Nat.div_lt_iff_lt_mul (D_pos hs)).mpr hshort
    have := capQuoteWide_le_value (eligible * (pr.pLo * E6) / (s * Q64)) loss
    have hu : r.uncoveredLossQuoteE6 ≠ 0 := by omega
    exact ⟨⟨fun e => absurd e hu, fun e => absurd (key.mpr e) (Nat.not_le_of_lt h0)⟩,
      ⟨fun e => absurd e hu, fun e => absurd e (Nat.not_le_of_lt h0)⟩⟩

/-- When the collateral falls short, no recoverable value is left unbooked: every eligible
    atom is debited, and the covered part is their full value at `p_lo` up to less than one
    quote unit, so the uncovered part is as small as the atoms allow. `loss ≤ u64::MAX` is
    the Rust type of the loss. -/
theorem finalDebitPartition_short_covers_all_value {loss d eligible s : Nat}
    {pr : PriceBoundsQ64} {r : FinalDebitPartition}
    (h : finalDebitPartition loss pr d eligible = .ok r) (hs : collateralScale d = .ok s)
    (hl : loss ≤ U64_MAX) (hu : 0 < r.uncoveredLossQuoteE6) :
    r.debitedAtoms = eligible ∧
    eligible * (pr.pLo * E6) < (r.coveredLossQuoteE6 + 1) * (s * Q64) := by
  obtain ⟨s', hs', hp, ht, ⟨_, _, _, h3⟩ | ⟨h0, h1, h2, h3⟩⟩ := finalDebitPartition_ok h
  · omega
  · cases scale_unique hs hs'
    refine ⟨h1, ?_⟩
    have hcov : r.coveredLossQuoteE6 = min (eligible * (pr.pLo * E6) / (s * Q64)) loss := by
      rw [h2, capQuoteWide_eq_min hl]
    have hlt : r.coveredLossQuoteE6 < loss := sub_pos_lt h3 hu
    rw [hcov] at hlt
    have hc : r.coveredLossQuoteE6 = eligible * (pr.pLo * E6) / (s * Q64) := by
      rw [hcov]; exact Nat.min_eq_left (Nat.le_of_lt (lt_of_min_lt hlt))
    rw [hc, Nat.succ_mul]
    exact (floor_bounds _ _ (D_pos hs)).2

/-! ## The display bound for sub-atom rounding -/

/-- A successful `displayed_subatom_impairment_bound_quote_e6` returns
    `ceil(p_hi * 10^6 / (scale * 2^64))`. -/
theorem displayedSubatomImpairmentBoundQuoteE6_ok {pr : PriceBoundsQ64} {d b : Nat}
    (h : displayedSubatomImpairmentBoundQuoteE6 pr d = .ok b) :
    ∃ s, collateralScale d = .ok s ∧ b = ceilDiv (pr.pHi * E6) (s * Q64) := by
  unfold displayedSubatomImpairmentBoundQuoteE6 at h
  simp only [bind_ok, checkU256_ok, shl64_ok, divCeil_ok] at h
  obtain ⟨s, hs, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, rfl⟩ := h
  exact ⟨s, hs, rfl⟩

/-- The display bound is the value of one atom at the high price, rounded up: never below it,
    and above it by less than one quote unit. -/
theorem displayedSubatomImpairmentBoundQuoteE6_bounds {pr : PriceBoundsQ64} {d b s : Nat}
    (h : displayedSubatomImpairmentBoundQuoteE6 pr d = .ok b) (hs : collateralScale d = .ok s) :
    pr.pHi * E6 ≤ b * (s * Q64) ∧ b * (s * Q64) < pr.pHi * E6 + s * Q64 := by
  obtain ⟨s', hs', rfl⟩ := displayedSubatomImpairmentBoundQuoteE6_ok h
  cases scale_unique hs hs'
  exact ceil_bounds _ _ (D_pos hs)

/-- For valid decimals and a `u128` high price the display bound is always computed. -/
theorem displayedSubatomImpairmentBoundQuoteE6_eval {pr : PriceBoundsQ64} {d s : Nat}
    (hs : collateralScale d = .ok s) (hp' : pr.pHi ≤ U128_MAX) :
    displayedSubatomImpairmentBoundQuoteE6 pr d = .ok (ceilDiv (pr.pHi * E6) (s * Q64)) := by
  have h3 : s < 2 ^ 192 := by have := (scale_pos hs).2; omega
  unfold displayedSubatomImpairmentBoundQuoteE6
  rw [hs, ok_bind, checkU256_of_le (Nat.le_trans (Nat.mul_le_mul_right E6 hp') u128_e6_lt),
    ok_bind, shl64_of_lt h3, ok_bind]
  exact divCeil_of_pos (D_pos hs)

/-- When the loss is fully covered, the debited atoms are worth more than the loss by less
    than the displayed sub-atom bound: the rounding charged to the user is never more than
    what the display tells them. `p_lo ≤ p_hi` holds for every `PriceBoundsQ64`. -/
theorem finalDebitPartition_overdebit_lt_display_bound {loss d eligible s b : Nat}
    {pr : PriceBoundsQ64} {r : FinalDebitPartition}
    (h : finalDebitPartition loss pr d eligible = .ok r) (hs : collateralScale d = .ok s)
    (hb : displayedSubatomImpairmentBoundQuoteE6 pr d = .ok b) (hlh : pr.pLo ≤ pr.pHi)
    (hcov : r.uncoveredLossQuoteE6 = 0) :
    r.debitedAtoms * (pr.pLo * E6) < (loss + b) * (s * Q64) := by
  have hfit := ((finalDebitPartition_uncovered_zero_iff h hs).2).mp hcov
  obtain ⟨s', hs', hp, ht, ⟨_, h1, _, _⟩ | ⟨h0, _, _, _⟩⟩ := finalDebitPartition_ok h
  · cases scale_unique hs hs'
    have ⟨_, hc⟩ := ceil_bounds (loss * (s * Q64)) (pr.pLo * E6) (P_pos hp)
    have ⟨hb1, _⟩ := displayedSubatomImpairmentBoundQuoteE6_bounds hb hs
    have hph : pr.pLo * E6 ≤ pr.pHi * E6 := Nat.mul_le_mul_right E6 hlh
    rw [h1, ht, Nat.add_mul]
    omega
  · omega

/-! ## Every valid input succeeds -/

/-- For every `u64` loss and eligible amount, every price band accepted by
    `checked_price_bounds` (`u128` prices) and every valid decimals, the partition succeeds:
    its `InvalidNarrowing` and `U256Underflow` branches are unreachable, including when the
    theoretical debit is wider than `u64`. -/
theorem finalDebitPartition_succeeds {loss d eligible s : Nat} {pr : PriceBoundsQ64}
    (hs : collateralScale d = .ok s) (hp : 0 < pr.pLo) (hp' : pr.pLo ≤ U128_MAX)
    (hl : loss ≤ U64_MAX) (he : eligible ≤ U64_MAX) :
    ∃ r, finalDebitPartition loss pr d eligible = .ok r := by
  have hq : loss * s < 2 ^ 192 := by
    have h1 : loss * s ≤ U64_MAX * 1000000000 := Nat.mul_le_mul hl (scale_pos hs).2
    have h2 : U64_MAX * 1000000000 < 2 ^ 192 := by unfold U64_MAX; decide
    omega
  unfold finalDebitPartition
  rw [hs, ok_bind, atomsDebitCeilWide_eval hs hp hp' hq, ok_bind]
  by_cases hc : ceilDiv (loss * (s * Q64)) (pr.pLo * E6) ≤ eligible
  · simp only [decide_eq_true hc, ↓reduceIte]
    rw [tryU64_of_le (Nat.le_trans hc he), ok_bind]
    simp only [pure, Except.pure, ok_bind, ite_pos' (Nat.le_refl loss)]
    exact ⟨_, rfl⟩
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
    rw [pure_eq_ok, ok_bind, quoteE6FloorWide_eval hs hp he hp', ok_bind, pure_eq_ok, ok_bind,
      ite_pos' (capQuoteWide_le_cap _ _), pure_eq_ok, ok_bind]
    exact ⟨_, rfl⟩

end ColadaEngine
