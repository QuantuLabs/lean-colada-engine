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

/-- With a sampled leg that is not alone (more than one priced leg, or a point leg beside it),
    `overlap` only succeeds with a real window of at least 120 s: sampled legs are never combined
    over a shorter, inverted or unknown window. Holds for every list of legs. -/
theorem overlap_sampled_window (legs : List (Support × Bool)) (c : Support)
    (h : overlap legs = .ok c)
    (hs : ((legs.filter (fun leg => leg.1 != POINT)).length > 1 ∨
        (legs.filter (fun leg => leg.1 != POINT)).length < legs.length) ∧
      (legs.filter (fun leg => leg.1 != POINT)).any (fun leg => leg.2) = true) :
    ∃ s e, c = some (s, e) ∧ s + 120 ≤ e := by
  unfold overlap at h
  simp only at h
  have hsb : ((decide ((legs.filter (fun leg => leg.1 != POINT)).length > 1) ||
      decide ((legs.filter (fun leg => leg.1 != POINT)).length < legs.length)) &&
      (legs.filter (fun leg => leg.1 != POINT)).any (fun leg => leg.2)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]; exact hs
  simp only [hsb, Bool.true_and, ite_true] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp only [List.any_eq_true] at hs
    obtain ⟨_, x, hx, _⟩ := hs
    rw [List.length_eq_zero_iff.1 hc.1] at hx; cases hx
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hshort
        cases h
        revert hshort
        generalize List.foldl _ none _ = common
        intro hshort
        rcases common with _ | ⟨s, e⟩
        · simp [Discovery.tooShort] at hshort
        · simp only [Discovery.tooShort, Bool.or_eq_true, decide_eq_true_eq] at hshort
          exact ⟨s, e, rfl, by omega⟩

/-- The two-leg instance of `kani_discovery.rs::sampled_support_requires_120s_common_overlap`,
    for every `u32` window `(s, s + d)` other than the `POINT` tag: a sampled leg and an unsampled
    leg over the same window are accepted exactly when the window lasts at least 120 s.
    Hypothesis: the window is not `(u32::MAX, u32::MAX)`, which the Rust cannot tell apart from
    `POINT` (it would return `Ok(POINT)`). -/
theorem overlap_two_same_legs (s d : Nat) (hp : some (s, s + d) ≠ POINT) :
    overlap [(some (s, s + d), true), (some (s, s + d), false)] =
      if 120 ≤ d then .ok (some (s, s + d)) else .error .invalidInput := by
  have hp' : (some (s, s + d) != POINT) = true := by simp only [bne_iff_ne]; exact hp
  unfold overlap
  simp only [List.filter_cons, hp', ite_true, List.filter_nil, List.length_cons, List.length_nil,
    List.any_cons, List.any_nil, List.foldl_cons, List.foldl_nil, Option.isNone_some]
  simp [meet, Discovery.tooShort, Discovery.bad]
  by_cases hd : 120 ≤ d
  · simp only [hd, ite_true]; rw [if_neg (by omega)]
  · simp only [hd, ite_false]; rw [if_pos (by omega)]

/-! ## Depth budget (discovery.rs:131-143) -/

/-- The multiple is the quarter multiple for exactly one row, else the full one; never more
    than the full multiple. -/
theorem depthMultipleBps_spec (rows : Nat) :
    depthMultipleBps rows ≤ DEPTH_MULTIPLE_BPS ∧ (depthMultipleBps rows = SINGLE_ROW_MULTIPLE_BPS ↔ rows = 1) := by
  unfold depthMultipleBps DEPTH_MULTIPLE_BPS SINGLE_ROW_MULTIPLE_BPS
  by_cases h : rows = 1 <;> simp [h]

/-- No depth budget ever exceeds `DEPTH_BUDGET_CAP` (50 000 quote units). Holds for every input. -/
theorem depthBudget_le_cap (d m b : Nat) (h : depthBudget d m = .ok b) : b ≤ DEPTH_BUDGET_CAP := by
  unfold depthBudget at h
  split at h
  · cases h
  · cases h; exact Nat.min_le_right _ _

/-- `depth_budget` fails exactly when `depth × multiple` exceeds `u128`, and then with
    `InvalidInput`. Holds for every input. -/
theorem depthBudget_error_iff (d m : Nat) :
    (∃ e, depthBudget d m = .error e) ↔ U128_MAX < d * m := by
  unfold depthBudget
  by_cases h : d * m > U128_MAX
  · simp only [h, ite_true]; simp only [Except.error.injEq, exists_eq', true_iff]
  · simp only [h, ite_false]; simp only [reduceCtorEq, exists_false, false_iff]

/-- More depth or a larger multiple never lowers the budget, and never makes it fail where the
    larger one succeeds. Holds for every input. -/
theorem depthBudget_mono (d₁ d₂ m₁ m₂ b₂ : Nat) (hd : d₁ ≤ d₂) (hm : m₁ ≤ m₂)
    (h₂ : depthBudget d₂ m₂ = .ok b₂) : ∃ b₁, depthBudget d₁ m₁ = .ok b₁ ∧ b₁ ≤ b₂ := by
  have hp : d₁ * m₁ ≤ d₂ * m₂ := Nat.mul_le_mul hd hm
  unfold depthBudget at *
  split at h₂
  · cases h₂
  · cases h₂
    rename_i hn
    rw [if_neg (by omega)]
    refine ⟨_, rfl, ?_⟩
    have : d₁ * m₁ / 10000 ≤ d₂ * m₂ / 10000 := Nat.div_le_div_right hp
    omega

/-- With the full multiple the budget is the depth itself, capped at `DEPTH_BUDGET_CAP`.
    Hypothesis: `depth × 10_000` fits in `u128` (else `InvalidInput`, `depthBudget_error_iff`). -/
theorem depthBudget_full (d : Nat) (h : d * 10000 ≤ U128_MAX) :
    depthBudget d DEPTH_MULTIPLE_BPS = .ok (min d DEPTH_BUDGET_CAP) := by
  unfold depthBudget DEPTH_MULTIPLE_BPS
  rw [if_neg (by omega), Nat.mul_div_cancel _ (by decide)]

/-- A single contributing row gets a quarter of its depth (rounded down), capped, which is never
    more than the multi-row budget. Hypothesis: `depth × 10_000` fits in `u128`. -/
theorem depthBudget_single (d : Nat) (h : d * 10000 ≤ U128_MAX) :
    depthBudget d (depthMultipleBps 1) = .ok (min (d / 4) DEPTH_BUDGET_CAP) ∧
      min (d / 4) DEPTH_BUDGET_CAP ≤ min d DEPTH_BUDGET_CAP := by
  unfold depthBudget depthMultipleBps SINGLE_ROW_MULTIPLE_BPS
  simp only [beq_self_eq_true, ite_true]
  rw [if_neg (by omega)]
  constructor
  · congr 2; omega
  · omega

/-! ## Floor cap (discovery.rs:146-162) -/

/-- Closed form of `floor_cap`: `InvalidInput` when the floor, the deviation or the safety factor
    is zero, `Overflow` when `floor × 10_000` exceeds `u128`, else
    `⌊floor × 10_000 / (deviation × safety)⌋`; the two `checked_div` errors of the Rust can never
    occur. Holds for every input. -/
theorem floorCap_eq (f dev sf : Nat) :
    floorCap f dev sf =
      if f = 0 ∨ dev = 0 ∨ sf = 0 then .error .invalidInput
      else if f * 10000 > U128_MAX then .error .overflow
      else .ok (f * 10000 / (dev * sf)) := by
  unfold floorCap
  by_cases hz : f = 0 ∨ dev = 0 ∨ sf = 0
  · have h1 : (f == 0 || dev == 0 || sf == 0) = true := by simp; omega
    simp only [h1, hz, ite_true]
  · have h1 : (f == 0 || dev == 0 || sf == 0) = false := by simp; omega
    have h2 : (dev == 0) = false := by simp; omega
    have h3 : (sf == 0) = false := by simp; omega
    have h0 : (f == 0) = false := by simp; omega
    simp only [h0, h2, h3, hz, Bool.or_false, Bool.false_eq_true, ite_false]
    by_cases ho : f * 10000 > U128_MAX
    · simp only [ho, ite_true]
    · simp only [ho, ite_false, Nat.div_div_eq_div_mul]

/-- With a positive floor, deviation and safety factor, and `floor × 10_000` within `u128`, the cap
    is `⌊floor × 10_000 / (deviation × safety)⌋`.
    Hypotheses: the conditions under which the Rust returns `Ok` (`floorCap_errors`). -/
theorem floorCap_ok (f dev sf : Nat) (hf : 0 < f) (hd : 0 < dev) (hs : 0 < sf)
    (h : f * 10000 ≤ U128_MAX) : floorCap f dev sf = .ok (f * 10000 / (dev * sf)) := by
  have hz : ¬ (f = 0 ∨ dev = 0 ∨ sf = 0) := by omega
  have ho : ¬ f * 10000 > U128_MAX := by omega
  rw [floorCap_eq]; simp only [hz, ho, ite_false]

/-- `floor_cap` returns `InvalidInput` exactly when the floor, the deviation or the safety factor
    is zero, and `Overflow` exactly when they are positive and `floor × 10_000` exceeds `u128`. -/
theorem floorCap_errors (f dev sf : Nat) :
    (floorCap f dev sf = .error .invalidInput ↔ f = 0 ∨ dev = 0 ∨ sf = 0) ∧
      (floorCap f dev sf = .error .overflow ↔
        0 < f ∧ 0 < dev ∧ 0 < sf ∧ U128_MAX < f * 10000) := by
  rw [floorCap_eq]
  by_cases hz : f = 0 ∨ dev = 0 ∨ sf = 0
  · simp only [hz, ite_true, true_iff, Except.error.injEq, reduceCtorEq, false_iff, true_and]
    omega
  · by_cases ho : f * 10000 > U128_MAX
    · simp only [hz, ho, ite_true, ite_false, Except.error.injEq, reduceCtorEq, false_iff,
        true_iff, and_true]
      simp only [true_and]; omega
    · simp only [hz, ho, ite_false, reduceCtorEq, false_iff, false_or, true_and, and_false,
        not_false_eq_true]

/-- A wider oracle deviation or a larger safety factor never raises the cap, and a larger floor
    never lowers it. Hypotheses: both calls succeed (positive parameters, no overflow). -/
theorem floorCap_mono (f₁ f₂ d₁ d₂ s₁ s₂ : Nat) (hf : f₁ ≤ f₂) (hd : d₂ ≤ d₁) (hs : s₂ ≤ s₁)
    (hf₁ : 0 < f₁) (hd₂ : 0 < d₂) (hs₂ : 0 < s₂) (ho : f₂ * 10000 ≤ U128_MAX) :
    ∃ c₁ c₂, floorCap f₁ d₁ s₁ = .ok c₁ ∧ floorCap f₂ d₂ s₂ = .ok c₂ ∧ c₁ ≤ c₂ := by
  have hd₁ : 0 < d₁ := Nat.lt_of_lt_of_le hd₂ hd
  have hs₁ : 0 < s₁ := Nat.lt_of_lt_of_le hs₂ hs
  have hf₂ : 0 < f₂ := Nat.lt_of_lt_of_le hf₁ hf
  have hm10 : f₁ * 10000 ≤ f₂ * 10000 := Nat.mul_le_mul_right _ hf
  have ho₁ : f₁ * 10000 ≤ U128_MAX := Nat.le_trans hm10 ho
  refine ⟨_, _, floorCap_ok f₁ d₁ s₁ hf₁ hd₁ hs₁ ho₁, floorCap_ok f₂ d₂ s₂ hf₂ hd₂ hs₂ ho, ?_⟩
  have hm : d₂ * s₂ ≤ d₁ * s₁ := Nat.mul_le_mul hd hs
  exact Nat.le_trans (Nat.div_le_div_left hm (Nat.mul_pos hd₂ hs₂)) (Nat.div_le_div_right hm10)

/-! ## Live notional (discovery.rs:164-205) -/

/-- Closed form of `closeout_notional_cap` over its Rust types (`u16` share, `u64` basis): the cap
    is `⌊basis × share / 10_000⌋`, `InvalidConfig` when that is zero, `Overflow` when it exceeds
    `u64` (possible only for a share above 100 %); the `u128` multiplication check is dead. -/
theorem closeoutNotionalCap_eq (oi lb : Nat) (ho : oi ≤ Margin.U16_MAX) (hl : lb ≤ U64_MAX) :
    closeoutNotionalCap oi lb =
      if lb * oi / 10000 = 0 then .error .invalidConfig
      else if lb * oi / 10000 > U64_MAX then .error .overflow
      else .ok (lb * oi / 10000) := by
  have hp : lb * oi ≤ U64_MAX * Margin.U16_MAX := Nat.mul_le_mul hl ho
  unfold closeoutNotionalCap
  rw [if_neg (by simp only [U64_MAX, Margin.U16_MAX, U128_MAX] at *; omega)]
  by_cases h0 : lb * oi / 10000 = 0
  · simp [h0]
  · simp only [h0, ite_false, beq_iff_eq]

/-- Closed form of `validate_live_notional` over its Rust types: the closeout errors first, then
    `BoundsExceeded` unless `0 < cap` and `post ≤ cap`, where `cap` is the least of `2^44`, the
    policy, the vault share `⌊equity × κ / 10_000⌋` and the closeout cap. -/
theorem validateLiveNotional_eq (oi fe k pol post : Nat) (ho : oi ≤ Margin.U16_MAX)
    (hf : fe ≤ U64_MAX) (hk : k ≤ Margin.U16_MAX) :
    validateLiveNotional oi fe k pol post =
      if fe * oi / 10000 = 0 then .error .invalidConfig
      else if fe * oi / 10000 > U64_MAX then .error .overflow
      else if min (min MAX_POSITION_NOTIONAL pol) (min (fe * k / 10000) (fe * oi / 10000)) = 0 ∨
          post > min (min MAX_POSITION_NOTIONAL pol) (min (fe * k / 10000) (fe * oi / 10000))
        then .error .boundsExceeded
      else .ok () := by
  have hp : fe * k ≤ U64_MAX * Margin.U16_MAX := Nat.mul_le_mul hf hk
  unfold validateLiveNotional
  rw [if_neg (by simp only [U64_MAX, Margin.U16_MAX, U128_MAX] at *; omega),
    closeoutNotionalCap_eq oi fe ho hf]
  by_cases h0 : fe * oi / 10000 = 0
  · simp [h0]
  · by_cases h1 : fe * oi / 10000 > U64_MAX
    · simp [h0, h1]
    · simp only [h0, h1, ite_false]
      by_cases h2 : min (min MAX_POSITION_NOTIONAL pol) (min (fe * k / 10000) (fe * oi / 10000)) = 0 ∨
          post > min (min MAX_POSITION_NOTIONAL pol) (min (fe * k / 10000) (fe * oi / 10000))
      · rw [if_pos h2, if_pos (by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h2)]
      · rw [if_neg h2, if_neg (by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact h2)]

/-- `validate_live_notional` accepts exactly the post-trade notionals under every cap: the hard cap
    `2^44`, the policy, the vault share (`notional × 10_000 ≤ equity × κ`) and the closeout share
    (`notional × 10_000 ≤ equity × share`), provided the closeout cap is valid and the least cap is
    positive. Hypotheses: the Rust parameter types. -/
theorem validateLiveNotional_ok_iff (oi fe k pol post : Nat) (ho : oi ≤ Margin.U16_MAX)
    (hf : fe ≤ U64_MAX) (hk : k ≤ Margin.U16_MAX) :
    validateLiveNotional oi fe k pol post = .ok () ↔
      0 < fe * oi / 10000 ∧ fe * oi / 10000 ≤ U64_MAX ∧
        0 < min (min MAX_POSITION_NOTIONAL pol) (min (fe * k / 10000) (fe * oi / 10000)) ∧
        post ≤ MAX_POSITION_NOTIONAL ∧ post ≤ pol ∧ post * 10000 ≤ fe * k ∧
        post * 10000 ≤ fe * oi := by
  rw [validateLiveNotional_eq oi fe k pol post ho hf hk]
  have e1 : post * 10000 ≤ fe * k ↔ post ≤ fe * k / 10000 :=
    (Nat.le_div_iff_mul_le (by decide)).symm
  have e2 : post * 10000 ≤ fe * oi ↔ post ≤ fe * oi / 10000 :=
    (Nat.le_div_iff_mul_le (by decide)).symm
  rw [e1, e2]
  by_cases h0 : fe * oi / 10000 = 0
  · simp only [h0, ite_true, reduceCtorEq, false_iff]; omega
  · by_cases h1 : fe * oi / 10000 > U64_MAX
    · simp only [h0, h1, ite_true, ite_false, reduceCtorEq, false_iff]; omega
    · simp only [h0, h1, ite_false]
      by_cases h2 : min (min MAX_POSITION_NOTIONAL pol) (min (fe * k / 10000) (fe * oi / 10000)) = 0 ∨
          post > min (min MAX_POSITION_NOTIONAL pol) (min (fe * k / 10000) (fe * oi / 10000))
      · rw [if_pos h2]; simp only [reduceCtorEq, false_iff]; omega
      · rw [if_neg h2]; simp only [true_iff]; omega

end ColadaEngine
