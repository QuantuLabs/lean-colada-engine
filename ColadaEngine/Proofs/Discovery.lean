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

/-! ## `sampled_floor_usdc` (discovery.rs:47-89) -/

open Discovery (LIMB U128_MOD)

/-- `x >> 64` is the floor division by one limb. -/
theorem Discovery.shr64 (x : Nat) : x >>> 64 = x / LIMB := Nat.shiftRight_eq_div_pow x 64

/-- `(r << 64) | w` in `u128`, with `w` a limb: the low 64 bits of `r` above `w`. -/
theorem Discovery.joinLimb (r w : Nat) (hw : w < LIMB) :
    ((r <<< 64) % U128_MOD) ||| w = (r % LIMB) * LIMB + w := by
  unfold U128_MOD LIMB at *
  rw [Nat.shiftLeft_eq]
  have : r * 2^64 % 2^128 = (r % 2^64) * 2^64 := by
    rw [show (2:Nat)^128 = 2^64 * 2^64 by rfl]
    exact Nat.mul_mod_mul_right (2^64) r (2^64)
  rw [this, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hw]

/-- Lines 69-74 multiply the five limbs by `10^6` exactly: the limbs and the final carry hold
    `10^6 ×` the input, every limb below `2^64`. Holds for every input. -/
theorem Discovery.scaleE6_spec (w0 w1 w2 w3 w4 x0 x1 x2 x3 x4 c : Nat)
    (h : Discovery.scaleE6 (w0, w1, w2, w3, w4) = ((x0, x1, x2, x3, x4), c)) :
    x0 < LIMB ∧ x1 < LIMB ∧ x2 < LIMB ∧ x3 < LIMB ∧ x4 < LIMB ∧
      x0 + x1 * LIMB + x2 * LIMB ^ 2 + x3 * LIMB ^ 3 + x4 * LIMB ^ 4 + c * LIMB ^ 5 =
        1000000 * (w0 + w1 * LIMB + w2 * LIMB ^ 2 + w3 * LIMB ^ 3 + w4 * LIMB ^ 4) := by
  simp only [Discovery.scaleE6, Discovery.shr64, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := h
  simp only [LIMB, Nat.reducePow] at *
  omega

/-- Lines 56-68 compute the exact 256-bit product of the two `u128` inputs in four limbs, the
    fifth limb zero, every intermediate `u128` sum below `2^128` (no wrap).
    Hypotheses: both inputs are `u128` (their Rust types). -/
theorem Discovery.mulWide_spec (F L w0 w1 w2 w3 w4 : Nat) (hF : F < 2 ^ 128) (hL : L < 2 ^ 128)
    (h : Discovery.mulWide F L = (w0, w1, w2, w3, w4)) :
    w0 < LIMB ∧ w1 < LIMB ∧ w2 < LIMB ∧ w3 < LIMB ∧ w4 = 0 ∧
      w0 + w1 * LIMB + w2 * LIMB ^ 2 + w3 * LIMB ^ 3 = F * L := by
  simp only [Discovery.mulWide, Discovery.shr64, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  have eF : F = F % LIMB + F / LIMB % LIMB * LIMB := by
    simp only [LIMB, Nat.reducePow] at *; omega
  have eL : L = L % LIMB + L / LIMB % LIMB * LIMB := by
    simp only [LIMB, Nat.reducePow] at *; omega
  have ha0 : F % LIMB < LIMB := Nat.mod_lt _ (by decide)
  have ha1 : F / LIMB % LIMB < LIMB := Nat.mod_lt _ (by decide)
  have hb0 : L % LIMB < LIMB := Nat.mod_lt _ (by decide)
  have hb1 : L / LIMB % LIMB < LIMB := Nat.mod_lt _ (by decide)
  generalize F % LIMB = a0 at *
  generalize F / LIMB % LIMB = a1 at *
  generalize L % LIMB = b0 at *
  generalize L / LIMB % LIMB = b1 at *
  rw [eF, eL]
  have ring : (a0 + a1 * LIMB) * (b0 + b1 * LIMB) =
      a0 * b0 + (a0 * b1 + a1 * b0) * LIMB + a1 * b1 * LIMB ^ 2 := by grind
  rw [ring]
  have q00 : a0 * b0 ≤ (LIMB - 1) * (LIMB - 1) := Nat.mul_le_mul (by omega) (by omega)
  have q01 : a0 * b1 ≤ (LIMB - 1) * (LIMB - 1) := Nat.mul_le_mul (by omega) (by omega)
  have q10 : a1 * b0 ≤ (LIMB - 1) * (LIMB - 1) := Nat.mul_le_mul (by omega) (by omega)
  have q11 : a1 * b1 ≤ (LIMB - 1) * (LIMB - 1) := Nat.mul_le_mul (by omega) (by omega)
  generalize a0 * b0 = p00 at *
  generalize a0 * b1 = p01 at *
  generalize a1 * b0 = p10 at *
  generalize a1 * b1 = p11 at *
  simp only [Nat.add_zero] at *
  have hB : 0 < LIMB := by decide
  have hBB : (LIMB - 1) * (LIMB - 1) + 2 * (LIMB - 1) < LIMB * LIMB := by decide
  have d0 := Nat.div_add_mod p00 LIMB
  have r0 := Nat.mod_lt p00 hB
  have hc0 : p00 / LIMB < LIMB := (Nat.div_lt_iff_lt_mul hB).2 (by omega)
  generalize p00 / LIMB = c0 at *
  generalize p00 % LIMB = l0 at *
  have d1 := Nat.div_add_mod (p01 + c0) LIMB
  have r1 := Nat.mod_lt (p01 + c0) hB
  have hc1 : (p01 + c0) / LIMB < LIMB := (Nat.div_lt_iff_lt_mul hB).2 (by omega)
  generalize (p01 + c0) / LIMB = c1 at *
  generalize (p01 + c0) % LIMB = l1 at *
  rw [Nat.mod_eq_of_lt hc1] at *
  have d2 := Nat.div_add_mod (p10 + l1) LIMB
  have r2 := Nat.mod_lt (p10 + l1) hB
  have hc2 : (p10 + l1) / LIMB < LIMB := (Nat.div_lt_iff_lt_mul hB).2 (by omega)
  generalize (p10 + l1) / LIMB = c2 at *
  generalize (p10 + l1) % LIMB = m1 at *
  have d4 := Nat.div_add_mod (p11 + c1 + c2) LIMB
  have r4 := Nat.mod_lt (p11 + c1 + c2) hB
  have hc3 : (p11 + c1 + c2) / LIMB < LIMB := (Nat.div_lt_iff_lt_mul hB).2 (by omega)
  generalize (p11 + c1 + c2) / LIMB = c3 at *
  generalize (p11 + c1 + c2) % LIMB = m2 at *
  rw [Nat.mod_eq_of_lt hc3]
  refine ⟨r0, r2, r4, hc3, trivial, ?_⟩
  simp only [LIMB, Nat.reducePow] at *
  omega

/-- One step of the long division of `divLimbs` (discovery.rs:81-83). -/
def Discovery.divStep (rem w divisor : Nat) : Nat × Nat :=
  let v := ((rem <<< 64) % U128_MOD) ||| w
  ((v / divisor) % LIMB, v % divisor)

/-- `divLimbs` is five `divStep`s from the top limb down (definitional). -/
theorem Discovery.divLimbs_eq_steps (w0 w1 w2 w3 w4 D : Nat) :
    Discovery.divLimbs (w0, w1, w2, w3, w4) D =
      let s4 := Discovery.divStep 0 w4 D
      let s3 := Discovery.divStep s4.2 w3 D
      let s2 := Discovery.divStep s3.2 w2 D
      let s1 := Discovery.divStep s2.2 w1 D
      let s0 := Discovery.divStep s1.2 w0 D
      (s0.1, s1.1, s2.1, s3.1, s4.1) := rfl

/-- One division step: the `u128` value `rem · 2^64 + w` divided by the divisor, the quotient
    fitting one limb. Hypotheses: the remainder is below the divisor (it is a previous `% divisor`
    or 0) and the divisor fits a limb (`10^18 < 2^64`). -/
theorem Discovery.divStep_eq (r w D : Nat) (hr : r < D) (hD : D ≤ LIMB) (hw : w < LIMB) :
    Discovery.divStep r w D = ((r * LIMB + w) / D, (r * LIMB + w) % D) := by
  unfold Discovery.divStep
  simp only [Discovery.joinLimb r w hw, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hr hD)]
  have h1 : (r + 1) * LIMB ≤ D * LIMB := Nat.mul_le_mul_right _ hr
  have h2 : (r * LIMB + w) / D < LIMB :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.add_mul, Nat.one_mul] at h1; rw [Nat.mul_comm LIMB D]; omega)
  rw [Nat.mod_eq_of_lt h2]

/-- Schoolbook long division: dividing `N · 2^64 + w` uses only `N`'s quotient and remainder. -/
theorem Discovery.divChain (N w D : Nat) (hD : 0 < D) :
    (N * LIMB + w) / D = N / D * LIMB + (N % D * LIMB + w) / D ∧
      (N * LIMB + w) % D = (N % D * LIMB + w) % D := by
  have e := Nat.div_add_mod N D
  generalize N / D = q at *
  generalize N % D = r at *
  subst e
  have : (D * q + r) * LIMB + w = (r * LIMB + w) + D * (q * LIMB) := by grind
  rw [this, Nat.add_mul_div_left _ _ hD, Nat.add_mul_mod_self_left]
  exact ⟨Nat.add_comm _ _, rfl⟩

/-- Lines 79-84 compute the exact quotient of the five-limb number by the divisor.
    Hypotheses: limbs below `2^64` (they come out of `scaleE6`), `0 < divisor ≤ 2^64`
    (`divisor = 10^decimals` with `decimals ≤ 18`, checked at line 53). -/
theorem Discovery.divLimbs_spec (w0 w1 w2 w3 w4 D q0 q1 q2 q3 q4 : Nat) (hw0 : w0 < LIMB)
    (hw1 : w1 < LIMB) (hw2 : w2 < LIMB) (hw3 : w3 < LIMB) (hw4 : w4 < LIMB) (hD : 0 < D)
    (hDL : D ≤ LIMB) (h : Discovery.divLimbs (w0, w1, w2, w3, w4) D = (q0, q1, q2, q3, q4)) :
    q0 + q1 * LIMB + q2 * LIMB ^ 2 + q3 * LIMB ^ 3 + q4 * LIMB ^ 4 =
      (w0 + w1 * LIMB + w2 * LIMB ^ 2 + w3 * LIMB ^ 3 + w4 * LIMB ^ 4) / D := by
  rw [Discovery.divLimbs_eq_steps] at h
  simp only at h
  rw [Discovery.divStep_eq 0 w4 D hD hDL hw4] at h
  simp only [Nat.zero_mul, Nat.zero_add] at h
  rw [Discovery.divStep_eq _ w3 D (Nat.mod_lt _ hD) hDL hw3] at h
  rw [Discovery.divStep_eq _ w2 D (Nat.mod_lt _ hD) hDL hw2] at h
  rw [Discovery.divStep_eq _ w1 D (Nat.mod_lt _ hD) hDL hw1] at h
  rw [Discovery.divStep_eq _ w0 D (Nat.mod_lt _ hD) hDL hw0] at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  have c3 := Discovery.divChain w4 w3 D hD
  have c2 := Discovery.divChain (w4 * LIMB + w3) w2 D hD
  rw [c3.2] at c2
  have c1 := Discovery.divChain ((w4 * LIMB + w3) * LIMB + w2) w1 D hD
  rw [c2.2] at c1
  have c0 := Discovery.divChain (((w4 * LIMB + w3) * LIMB + w2) * LIMB + w1) w0 D hD
  rw [c1.2] at c0
  have hsum : w0 + w1 * LIMB + w2 * LIMB ^ 2 + w3 * LIMB ^ 3 + w4 * LIMB ^ 4 =
      (((w4 * LIMB + w3) * LIMB + w2) * LIMB + w1) * LIMB + w0 := by grind
  rw [hsum, c0.1, c1.1, c2.1, c3.1]
  simp only [LIMB, Nat.reducePow]
  omega

/-- Every limb `divLimbs` returns is below `2^64`. -/
theorem Discovery.divLimbs_lt (w : Discovery.Limbs5) (D q0 q1 q2 q3 q4 : Nat)
    (h : Discovery.divLimbs w D = (q0, q1, q2, q3, q4)) :
    q0 < LIMB ∧ q1 < LIMB ∧ q2 < LIMB ∧ q3 < LIMB ∧ q4 < LIMB := by
  obtain ⟨w0, w1, w2, w3, w4⟩ := w
  simp only [Discovery.divLimbs, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  have hB : 0 < LIMB := by decide
  exact ⟨Nat.mod_lt _ hB, Nat.mod_lt _ hB, Nat.mod_lt _ hB, Nat.mod_lt _ hB, Nat.mod_lt _ hB⟩

/-- `sampled_floor_usdc` is exactly `⌊floor · lower · 10^6 / (10^decimals · 2^64)⌋` for every
    `u128` floor and price and every `u8` decimal count, `InvalidInput` exactly when the decimals
    exceed 18, the price is zero, or the result does not fit in `u128`. So its two internal
    overflow refusals (lines 75 and 85) never reject a result that fits, and the 256-bit
    multiply-then-divide never loses or invents an atom: the depth floor is converted to quote
    units rounding down. This settles at full width what Kani only checked for a `u16` floor at a
    single price and nine decimals. Hypotheses: `floor` and `lower_x64` are `u128` (their Rust
    types). -/
theorem sampledFloorUsdc_eq (F L d : Nat) (hF : F ≤ U128_MAX) (hL : L ≤ U128_MAX) :
    sampledFloorUsdc F L d =
      if d > 18 ∨ L = 0 then .error .invalidInput
      else if F * L * 1000000 / (10 ^ d * 2 ^ 64) ≤ U128_MAX then
        .ok (F * L * 1000000 / (10 ^ d * 2 ^ 64))
      else .error .invalidInput := by
  unfold sampledFloorUsdc
  by_cases hbad : d > 18 ∨ L = 0
  · have hb : (decide (d > 18) || L == 0) = true := by simp; omega
    simp only [hb, hbad, ite_true, Discovery.bad]
  have hb : (decide (d > 18) || L == 0) = false := by simp; omega
  simp only [hb, hbad, Bool.false_eq_true, ite_false]
  have hB : 0 < LIMB := by decide
  generalize hm : Discovery.mulWide F L = m
  obtain ⟨w0, w1, w2, w3, w4⟩ := m
  obtain ⟨hw0, hw1, hw2, hw3, rfl, hwe⟩ := Discovery.mulWide_spec F L w0 w1 w2 w3 w4
    (by unfold U128_MAX at hF; omega) (by unfold U128_MAX at hL; omega) hm
  generalize hs : Discovery.scaleE6 (w0, w1, w2, w3, 0) = sres
  obtain ⟨⟨x0, x1, x2, x3, x4⟩, c⟩ := sres
  obtain ⟨hx0, hx1, hx2, hx3, hx4, hxe⟩ := Discovery.scaleE6_spec w0 w1 w2 w3 0 x0 x1 x2 x3 x4 c hs
  simp only
  have hP : x0 + x1 * LIMB + x2 * LIMB ^ 2 + x3 * LIMB ^ 3 + x4 * LIMB ^ 4 + c * LIMB ^ 5 =
      F * L * 1000000 := by
    rw [hxe, ← hwe]; simp only [LIMB, Nat.reducePow]; omega
  have hD0 : 0 < 10 ^ d := Nat.pow_pos (by decide)
  have hD18 : 10 ^ d ≤ 10 ^ 18 := Nat.pow_le_pow_right (by decide) (by omega)
  have hDL : 10 ^ d ≤ LIMB := Nat.le_trans hD18 (by decide)
  have hDB : 0 < 10 ^ d * 2 ^ 64 := Nat.mul_pos hD0 (by decide)
  by_cases hc : c ≠ 0 ∨ x4 ≠ 0
  · have hcb : (c != 0 || x4 != 0) = true := by simp; omega
    simp only [hcb, ite_true, Discovery.bad]
    have hP4 : LIMB ^ 4 ≤ F * L * 1000000 := by
      rw [← hP]; simp only [LIMB, Nat.reducePow] at *; omega
    have hlow : LIMB ^ 4 / (10 ^ 18 * 2 ^ 64) ≤ F * L * 1000000 / (10 ^ d * 2 ^ 64) :=
      Nat.le_trans (Nat.div_le_div_left (Nat.mul_le_mul_right _ hD18) hDB)
        (Nat.div_le_div_right hP4)
    have hbig : U128_MAX < LIMB ^ 4 / (10 ^ 18 * 2 ^ 64) := by
      simp only [U128_MAX, LIMB, Nat.reducePow, Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub]; decide
    rw [if_neg (by omega)]
  have hcb : (c != 0 || x4 != 0) = false := by simp; omega
  simp only [hcb, Bool.false_eq_true, ite_false]
  have hc0 : c = 0 := by omega
  have hx40 : x4 = 0 := by omega
  subst hc0 hx40
  generalize hq : Discovery.divLimbs (x0, x1, x2, x3, 0) (10 ^ d) = qres
  obtain ⟨q0, q1, q2, q3, q4⟩ := qres
  have hqe := Discovery.divLimbs_spec x0 x1 x2 x3 0 (10 ^ d) q0 q1 q2 q3 q4 hx0 hx1 hx2 hx3 hB hD0
    hDL hq
  obtain ⟨hq0, hq1, hq2, hq3, hq4⟩ := Discovery.divLimbs_lt _ _ q0 q1 q2 q3 q4 hq
  have hx : x0 + x1 * LIMB + x2 * LIMB ^ 2 + x3 * LIMB ^ 3 + 0 * LIMB ^ 4 = F * L * 1000000 := by
    omega
  have hPD : F * L * 1000000 / 10 ^ d = q0 + q1 * LIMB + q2 * LIMB ^ 2 + q3 * LIMB ^ 3 +
      q4 * LIMB ^ 4 := by
    rewrite [hqe, hx]; exact rfl
  have hsplit : F * L * 1000000 / (10 ^ d * 2 ^ 64) = F * L * 1000000 / 10 ^ d / LIMB := by
    unfold LIMB; exact (Nat.div_div_eq_div_mul _ _ _).symm
  rewrite [hsplit, hPD]
  by_cases hq34 : q3 ≠ 0 ∨ q4 ≠ 0
  · have hqb : (q3 != 0 || q4 != 0) = true := by simp; omega
    have hlarge : ¬ (q0 + q1 * LIMB + q2 * LIMB ^ 2 + q3 * LIMB ^ 3 + q4 * LIMB ^ 4) / LIMB ≤
        U128_MAX := by
      simp only [LIMB, Nat.reducePow, U128_MAX] at *
      omega
    simp only [hqb, hlarge, ite_true, ite_false, Discovery.bad]
  · have hqb : (q3 != 0 || q4 != 0) = false := by simp; omega
    have hq30 : q3 = 0 := by omega
    have hq40 : q4 = 0 := by omega
    subst hq30 hq40
    have hv : (q0 + q1 * LIMB + q2 * LIMB ^ 2 + 0 * LIMB ^ 3 + 0 * LIMB ^ 4) / LIMB =
        q2 * LIMB + q1 := by
      simp only [LIMB, Nat.reducePow] at *; omega
    have hfit : q2 * LIMB + q1 ≤ U128_MAX := by
      simp only [LIMB, U128_MAX, Nat.reducePow] at *; omega
    have hjoin : (q1 ||| ((q2 <<< 64) % U128_MOD)) = q2 * LIMB + q1 := by
      rewrite [Nat.or_comm, Discovery.joinLimb q2 q1 hq1, Nat.mod_eq_of_lt hq2]; exact rfl
    simp only [hqb, Bool.false_eq_true, ite_false, hv, hfit, ite_true, hjoin]

/-- `X < (⌊X / D⌋ + 1) · D`. -/
theorem Discovery.lt_div_succ_mul (X D : Nat) (hD : 0 < D) : X < (X / D + 1) * D := by
  have e1 := Nat.div_add_mod X D
  have e2 := Nat.mod_lt X hD
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (X / D) D]
  omega

/-- Rounding: the converted floor never exceeds the exact value and misses it by less than one
    quote unit. Hypotheses: as `sampledFloorUsdc_eq`. -/
theorem sampledFloorUsdc_rounds_down (F L d r : Nat) (hF : F ≤ U128_MAX) (hL : L ≤ U128_MAX)
    (h : sampledFloorUsdc F L d = .ok r) :
    r * (10 ^ d * 2 ^ 64) ≤ F * L * 1000000 ∧ F * L * 1000000 < (r + 1) * (10 ^ d * 2 ^ 64) := by
  rw [sampledFloorUsdc_eq F L d hF hL] at h
  have hDB : 0 < 10 ^ d * 2 ^ 64 := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
  split at h
  · cases h
  · split at h
    · cases h
      exact ⟨Nat.div_mul_le_self _ _, Discovery.lt_div_succ_mul _ _ hDB⟩
    · cases h

/-- A smaller floor or a lower price never converts to a larger depth, and never fails where the
    larger one succeeds. Hypotheses: the larger inputs are `u128`; the smaller price is non-zero
    (a zero price is refused). -/
theorem sampledFloorUsdc_mono (F₁ F₂ L₁ L₂ d r₂ : Nat) (hF : F₁ ≤ F₂) (hL : L₁ ≤ L₂)
    (hF₂ : F₂ ≤ U128_MAX) (hL₂ : L₂ ≤ U128_MAX) (hL₁ : 0 < L₁)
    (h₂ : sampledFloorUsdc F₂ L₂ d = .ok r₂) :
    ∃ r₁, sampledFloorUsdc F₁ L₁ d = .ok r₁ ∧ r₁ ≤ r₂ := by
  rw [sampledFloorUsdc_eq F₂ L₂ d hF₂ hL₂] at h₂
  rw [sampledFloorUsdc_eq F₁ L₁ d (Nat.le_trans hF hF₂) (Nat.le_trans hL hL₂)]
  have hm : F₁ * L₁ * 1000000 / (10 ^ d * 2 ^ 64) ≤ F₂ * L₂ * 1000000 / (10 ^ d * 2 ^ 64) :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul hF hL))
  split at h₂
  · cases h₂
  · rename_i hb
    split at h₂
    · cases h₂
      rename_i hfit
      have n1 : ¬ (d > 18 ∨ L₁ = 0) := by omega
      have n2 : F₁ * L₁ * 1000000 / (10 ^ d * 2 ^ 64) ≤ U128_MAX := Nat.le_trans hm hfit
      simp only [n1, n2, ite_true, ite_false]
      exact ⟨_, rfl, hm⟩
    · cases h₂

/-- `kani_discovery.rs::sampled_floor_conversion_rounds_down` for every `u128` floor (Kani: `u16`):
    at the Q64 price 100 and nine quote decimals the conversion is exactly `⌊floor / 10⌋`. -/
theorem sampledFloorUsdc_price100_d9 (F : Nat) (hF : F ≤ U128_MAX) :
    sampledFloorUsdc F (100 * 2 ^ 64) 9 = .ok (F / 10) := by
  rw [sampledFloorUsdc_eq F _ 9 hF (by decide)]
  have e : F * (100 * 2 ^ 64) * 1000000 / (10 ^ 9 * 2 ^ 64) = F / 10 := by
    rewrite [show F * (100 * 2 ^ 64) * 1000000 = (F * 100000000) * 2 ^ 64 by grind]
    rewrite [Nat.mul_div_mul_right _ _ (Nat.pow_pos (by decide))]
    omega
  have n1 : ¬ (9 > 18 ∨ 100 * 2 ^ 64 = 0) := by decide
  have n2 : F / 10 ≤ U128_MAX := Nat.le_trans (Nat.div_le_self _ _) hF
  rewrite [e]
  simp only [n1, n2, ite_true, ite_false]

/-- `kani_discovery.rs::robust_cap_tightens_with_deviation_and_safety` and
    `zero_floor_or_zero_cap_parameters_rejected` for every positive floor with `floor × 10_000`
    within `u128` (Kani: `u16` floors): the caps at deviation 50/100 bps and safety 2/4 are 100,
    50 and 50 times the floor, and 10 000 times the floor at deviation 1 and safety 1. -/
theorem floorCap_kani_families (f : Nat) (hf : 0 < f) (h : f * 10000 ≤ U128_MAX) :
    floorCap f 50 2 = .ok (f * 100) ∧ floorCap f 100 2 = .ok (f * 50) ∧
      floorCap f 50 4 = .ok (f * 50) ∧ floorCap f 1 1 = .ok (f * 10000) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [floorCap_ok f _ _ hf (by decide) (by decide) h]; congr 1; omega)

end ColadaEngine
