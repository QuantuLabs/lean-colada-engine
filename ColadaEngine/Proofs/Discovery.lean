/-
  Proofs about the discovery specification (colada-engine/src/discovery.rs).
-/
import ColadaEngine.Spec.Discovery

namespace ColadaEngine

open Discovery (U32_MAX)

/-! ## Point caps (discovery.rs:20-45) -/

/-- A live point leg's cap is three times its depth, saturating at `u128::MAX`; it never falls
    when the depth grows. Holds for every input. -/
theorem livePointCap_eq (d : Nat) : livePointCap d = min (d * 3) U128_MAX := rfl

/-- A live point market's cap is ten times its depth, saturating at `u128::MAX`. -/
theorem livePointMarketCap_eq (d : Nat) : livePointMarketCap d = min (d * 10) U128_MAX := rfl

/-- More depth never lowers a live point cap or a live point market cap. -/
theorem livePointCaps_mono (d₁ d₂ : Nat) (h : d₁ ≤ d₂) :
    livePointCap d₁ ≤ livePointCap d₂ ∧ livePointMarketCap d₁ ≤ livePointMarketCap d₂ := by
  simp only [livePointCap_eq, livePointMarketCap_eq]; omega

/-- Below saturation the sampled caps are exactly 10 % and 25 % of the floor, rounded down.
    Hypothesis: `floor × 2_500` fits in `u128` (else the Rust saturates, see
    `sampledCaps_saturated`). -/
theorem sampledCaps_eq (f : Nat) (h : f * 2500 ≤ U128_MAX) : sampledCaps f = (f / 10, f / 4) := by
  simp only [sampledCaps, Discovery.saturatingMulU128, U128_MAX] at *
  ext <;> simp only <;> omega

/-- Above saturation the Rust's sampled position cap stops at `u128::MAX / 10_000`, below 10 % of
    the floor: the cap is then smaller than its stated ratio (conservative, not a loss).
    Hypothesis: `floor × 1_000` exceeds `u128` (the saturating case). -/
theorem sampledCaps_saturated (f : Nat) (h : U128_MAX < f * 1000) :
    (sampledCaps f).1 = U128_MAX / 10000 ∧ (sampledCaps f).1 ≤ f / 10 := by
  simp only [sampledCaps, Discovery.saturatingMulU128, U128_MAX] at *
  constructor <;> omega

/-- The point caps grow with the floor in both modes, and the position cap never exceeds the
    shared cap: a deeper floor never shrinks what a leg may carry, and one position never gets more
    than the whole leg. Holds for every floor (saturation included). -/
theorem pointCaps_mono_ordered (f₁ f₂ : Nat) (lift : Bool) (h : f₁ ≤ f₂) :
    (pointCaps f₁ lift).1 ≤ (pointCaps f₂ lift).1 ∧ (pointCaps f₁ lift).2 ≤ (pointCaps f₂ lift).2 ∧
      (pointCaps f₁ lift).1 ≤ (pointCaps f₁ lift).2 := by
  have m1 : f₁ * 1000 ≤ f₂ * 1000 := Nat.mul_le_mul_right _ h
  have m2 : f₁ * 2500 ≤ f₂ * 2500 := Nat.mul_le_mul_right _ h
  cases lift <;>
    simp only [pointCaps, sampledCaps, secureCaps, Discovery.saturatingMulU128, U128_MAX,
      Bool.false_eq_true, ite_true, ite_false] <;>
    refine ⟨?_, ?_, ?_⟩ <;> first | omega | exact Nat.div_le_div_right (by omega)

/-! ## Support windows (discovery.rs:91-129) -/

/-- `meet` is commutative: the order in which two legs are combined never changes their common
    window. -/
theorem meet_comm (a b : Support) : meet a b = meet b a := by
  rcases a with _ | ⟨s0, e0⟩ <;> rcases b with _ | ⟨s1, e1⟩ <;>
    simp [meet, Nat.max_comm, Nat.min_comm]

/-- `meet` is associative: grouping legs differently never changes the common window. -/
theorem meet_assoc (a b c : Support) : meet (meet a b) c = meet a (meet b c) := by
  rcases a with _ | ⟨s0, e0⟩ <;> rcases b with _ | ⟨s1, e1⟩ <;> rcases c with _ | ⟨s2, e2⟩ <;>
    simp [meet, Nat.max_assoc, Nat.min_assoc]

/-- `meet` is idempotent: a window combined with itself is unchanged. -/
theorem meet_idem (a : Support) : meet a a = a := by
  rcases a with _ | ⟨s, e⟩ <;> simp [meet]

/-- An unknown window (`None`) is neutral for `meet`, on both sides. -/
theorem meet_none (a : Support) : meet a none = a ∧ meet none a = a := by
  rcases a with _ | ⟨s, e⟩ <;> simp [meet]

/-- The common window of two windows starts no earlier and ends no later than each of them. -/
theorem meet_le (s0 e0 s1 e1 s e : Nat) (h : meet (some (s0, e0)) (some (s1, e1)) = some (s, e)) :
    s0 ≤ s ∧ s1 ≤ s ∧ e ≤ e0 ∧ e ≤ e1 := by
  simp only [meet, Option.some.injEq, Prod.mk.injEq] at h
  omega

/-- `POINT` absorbs: it is idempotent, and meeting it with a window `(s, e)` gives the inverted
    window `(u32::MAX, e)` (empty unless `e = u32::MAX`), which is why `overlap` filters `POINT`
    out before meeting. Hypothesis: the window is made of `u32` endpoints (its Rust type). -/
theorem meet_point (s e : Nat) (hs : s ≤ U32_MAX) (he : e ≤ U32_MAX) :
    meet POINT POINT = POINT ∧ meet POINT (some (s, e)) = some (U32_MAX, e) ∧
      meet (some (s, e)) POINT = some (U32_MAX, e) := by
  simp only [POINT, meet, Nat.max_self, Nat.min_self, Nat.max_eq_left hs, Nat.min_eq_right he,
    Nat.max_eq_right hs, Nat.min_eq_left he, and_self]

/-- `span` succeeds exactly when both endpoints fit in `u32`, and then returns them unchanged; it
    does not require `start ≤ end`. Holds for every pair of integers. -/
theorem span_ok_iff (start «end» : Int) (s e : Nat) :
    span start «end» = .ok (s, e) ↔
      0 ≤ start ∧ start ≤ U32_MAX ∧ 0 ≤ «end» ∧ «end» ≤ U32_MAX ∧ (s : Int) = start ∧
        (e : Int) = «end» := by
  unfold span
  by_cases h1 : start < 0 ∨ start > U32_MAX
  · have : (decide (start < 0) || decide (start > U32_MAX)) = true := by simp; omega
    simp only [this, ite_true, reduceCtorEq, false_iff]; omega
  · have : (decide (start < 0) || decide (start > U32_MAX)) = false := by simp; omega
    simp only [this, Bool.false_eq_true, ite_false]
    by_cases h2 : «end» < 0 ∨ «end» > U32_MAX
    · have : (decide («end» < 0) || decide («end» > U32_MAX)) = true := by simp; omega
      simp only [this, ite_true, reduceCtorEq, false_iff]; omega
    · have : (decide («end» < 0) || decide («end» > U32_MAX)) = false := by simp; omega
      simp only [this, Bool.false_eq_true, ite_false, Except.ok.injEq, Prod.mk.injEq]
      omega

/-- The only error of `span` is `InvalidInput`, raised exactly when an endpoint is outside `u32`. -/
theorem span_error_iff (start «end» : Int) :
    span start «end» = .error .invalidInput ↔
      start < 0 ∨ start > U32_MAX ∨ «end» < 0 ∨ «end» > U32_MAX := by
  unfold span
  by_cases h1 : start < 0 ∨ start > U32_MAX
  · have : (decide (start < 0) || decide (start > U32_MAX)) = true := by simp; omega
    simp only [this, ite_true, Discovery.bad, true_iff]; omega
  · have : (decide (start < 0) || decide (start > U32_MAX)) = false := by simp; omega
    simp only [this, Bool.false_eq_true, ite_false]
    by_cases h2 : «end» < 0 ∨ «end» > U32_MAX
    · have : (decide («end» < 0) || decide («end» > U32_MAX)) = true := by simp; omega
      simp only [this, ite_true, Discovery.bad, true_iff]; omega
    · have : (decide («end» < 0) || decide («end» > U32_MAX)) = false := by simp; omega
      simp only [this, Bool.false_eq_true, ite_false, reduceCtorEq, false_iff]; omega

/-- Folding `meet` over windows yields a window inside every one of them and inside the start
    value. -/
theorem foldl_meet_inside (l : List (Support × Bool)) (acc : Support) (s e : Nat)
    (h : l.foldl (fun acc leg => meet acc leg.1) acc = some (s, e)) :
    (∀ s0 e0, acc = some (s0, e0) → s0 ≤ s ∧ e ≤ e0) ∧
      ∀ leg ∈ l, ∀ s0 e0, leg.1 = some (s0, e0) → s0 ≤ s ∧ e ≤ e0 := by
  induction l generalizing acc with
  | nil =>
    simp only [List.foldl_nil] at h
    subst h
    simp only [Option.some.injEq, Prod.mk.injEq, List.not_mem_nil, false_implies, implies_true,
      and_true]
    omega
  | cons x xs ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨ih1, ih2⟩ := ih _ h
    refine ⟨?_, ?_⟩
    · intro s0 e0 hacc
      subst hacc
      rcases hx : x.1 with _ | ⟨s1, e1⟩
      · rw [hx] at ih1; exact ih1 s0 e0 (by simp [meet])
      · rw [hx] at ih1
        have := ih1 (max s0 s1) (min e0 e1) (by simp [meet])
        omega
    · intro leg hleg s0 e0 hl
      rcases List.mem_cons.1 hleg with rfl | hmem
      · rw [hl] at ih1
        rcases acc with _ | ⟨s1, e1⟩
        · exact ih1 s0 e0 (by simp [meet])
        · have := ih1 (max s1 s0) (min e1 e0) (by simp [meet])
          omega
      · exact ih2 leg hmem s0 e0 hl

/-- Every successful `overlap` returns `POINT` (only when every leg is a point leg), no window, or
    the meet of the non-`POINT` legs. -/
theorem overlap_ok_cases (legs : List (Support × Bool)) (c : Support) (h : overlap legs = .ok c) :
    (c = POINT ∧ legs.filter (fun leg => leg.1 != POINT) = []) ∨ c = none ∨
      c = (legs.filter (fun leg => leg.1 != POINT)).foldl (fun acc leg => meet acc leg.1) none := by
  unfold overlap at h
  simp only at h
  split at h
  · rename_i hc
    cases h
    refine Or.inl ⟨rfl, ?_⟩
    simp only [Bool.and_eq_true, beq_iff_eq, List.length_eq_zero_iff] at hc
    exact hc.1
  · split at h
    · split at h <;> cases h; exact Or.inr (Or.inl rfl)
    · split at h
      · cases h
      · cases h; exact Or.inr (Or.inr rfl)

/-- The window `overlap` returns lies inside the window of every priced (non-`POINT`) leg: no leg
    is ever priced over a time it was not observed. Holds for every list of legs. -/
theorem overlap_inside (legs : List (Support × Bool)) (s e : Nat)
    (h : overlap legs = .ok (some (s, e))) :
    ∀ leg ∈ legs, leg.1 ≠ POINT → ∀ s0 e0, leg.1 = some (s0, e0) → s0 ≤ s ∧ e ≤ e0 := by
  intro leg hleg hp s0 e0 hl
  rcases overlap_ok_cases legs _ h with h1 | h1 | h1
  · have hm : leg ∈ legs.filter (fun leg => leg.1 != POINT) := by
      simp only [List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hleg, hp⟩
    rw [h1.2] at hm; cases hm
  · cases h1
  · have hm : leg ∈ legs.filter (fun leg => leg.1 != POINT) := by
      simp only [List.mem_filter, bne_iff_ne, ne_eq]; exact ⟨hleg, hp⟩
    exact (foldl_meet_inside _ none s e h1.symm |>.2) leg hm s0 e0 hl

end ColadaEngine
