/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.RouteRestM

/-!
# Hand specification of the caps of `oracle::caps`

Hand specification of the caps, the byte readers and the leg supports of `oracle::caps`
(programs/engine/src/oracle/caps.rs, program candidate edba36ea, engine tree d8a4d29f), as a Lean
`module`. Integers, options and lists only, nothing extracted. A refusal of these functions is
always `InvalidAccountData`: the specifications answer `none` for it.

A hand-written model: `Interface.OracleCaps` states the equality of the extracted functions with it.
-/

@[expose] public section
namespace Spec.OracleCaps
open RealSpec.RouteRestM

/-- `u128::MAX`. -/
def u128Max : Nat := 2 ^ 128 - 1

/-- `live_cap_mode` (caps.rs:30): the mode is `POINT_CAP_PARAMS[2]` (3) or `DUAL_CAP_MODE` (5). -/
def liveCapMode (mode : Nat) : Bool := decide (mode = 3) || decide (mode = 5)

/-- `live_point_market_cap` (caps.rs:35): the depth times `POINT_CAP_PARAMS[3]` (10), saturating at
    `u128::MAX`. -/
def livePointMarketCap (d : Nat) : Nat := satMul d 10

/-- `secure_caps` (caps.rs:44): the position cap `25 × floor` and the shared FeedOI cap
    `35 × floor`, each saturating at `u128::MAX`. -/
def secureCaps (f : Nat) : Nat × Nat := (satMul f 25, satMul f 35)

/-- `point_caps` (caps.rs:49): the secure caps with the secure lift, the sampled caps without. -/
def pointCaps (f : Nat) (lift : Bool) : Nat × Nat := if lift then secureCaps f else sampledCaps f

/-- `span` (caps.rs:80): the two clocks, each narrowed to `u32`; `none` (`InvalidAccountData`) when
    one of them is negative or above `u32::MAX`. -/
def span (start stop : Int) : Option (Nat × Nat) :=
  if 0 ≤ start ∧ start ≤ 2 ^ 32 - 1 ∧ 0 ≤ stop ∧ stop ≤ 2 ^ 32 - 1 then
    some (start.toNat, stop.toNat)
  else none

/-- A leg support: `none` (unsupported), or the interval `(start, end)` of its two clocks. -/
abbrev Support := Option (Nat × Nat)

/-- `POINT` (caps.rs:78): `Some((u32::MAX, u32::MAX))`, the tag of a current-point leg. -/
def point : Support := some (2 ^ 32 - 1, 2 ^ 32 - 1)

/-- `meet` (caps.rs:84): two intervals meet in `(max of the starts, min of the ends)`; `None`
    leaves the other support as it is. -/
def meet : Support → Support → Support
  | some (s0, e0), some (s1, e1) => some (max s0 s1, min e0 e1)
  | a, none => a
  | none, b => b

/-- The legs whose support is not `POINT` (the closure `real` of `overlap`, caps.rs:90). -/
def real (legs : List (Support × Bool)) : List (Support × Bool) :=
  legs.filter (fun l => decide (l.1 ≠ point))

/-- A sampled leg set: more than one real leg or a `POINT` leg, and a sampled real leg. -/
def sampledSet (legs : List (Support × Bool)) : Bool :=
  decide (1 < (real legs).length ∨ (real legs).length < legs.length) && (real legs).any (·.2)

/-- The `meet` of the real supports from `None` (the fold of `overlap`). -/
def common (legs : List (Support × Bool)) : Support :=
  (real legs).foldl (fun acc l => meet acc l.1) none

/-- A common support that is missing, inverted (`end < start`) or shorter than 120 s. -/
def short : Support → Bool
  | none => true
  | some (s, e) => decide (e < s ∨ e - s < 120)

/-- `overlap` (caps.rs:89): the common support of the priced legs `(support, sampled)`.
    With legs and none of them real, `POINT`. A real leg without support gives `none`
    (`InvalidAccountData`) on a sampled leg set and `None` otherwise. Else the common support;
    `none` when the leg set is sampled and the common support is `short`. -/
def overlap (legs : List (Support × Bool)) : Option Support :=
  if real legs = [] ∧ legs ≠ [] then some point
  else if (real legs).any (fun l => l.1.isNone) then (if sampledSet legs then none else some none)
  else if sampledSet legs && short (common legs) then none else some (common legs)

/-- `sampled_floor_usdc` (caps.rs:55): `⌊F · L · 10^6 / (10^d · 2^64)⌋` for a floor `F`, a lower
    price `L` in Q64 and `d` quote decimals; `none` (`InvalidAccountData`) when `d > 18`, `L = 0`,
    `F · L · 10^6 ≥ 2^256`, or `⌊F · L · 10^6 / 10^d⌋ ≥ 2^192`. -/
def sampledFloorUsdc (floor lower d : Nat) : Option Nat :=
  if 18 < d ∨ lower = 0 then none
  else if 2 ^ 256 ≤ floor * lower * 1000000 then none
  else if 2 ^ 192 ≤ floor * lower * 1000000 / 10 ^ d then none
  else some (floor * lower * 1000000 / 10 ^ d / 2 ^ 64)

/-! ## Properties -/

theorem satMul_le (x y : Nat) : satMul x y ≤ x * y := Nat.min_le_left _ _

theorem satMul_le_max (x y : Nat) : satMul x y ≤ u128Max := Nat.min_le_right _ _

theorem satMul_exact {x y : Nat} (h : x * y ≤ u128Max) : satMul x y = x * y := Nat.min_eq_left h

theorem satMul_mono {x x' : Nat} (y : Nat) (h : x ≤ x') : satMul x y ≤ satMul x' y := by
  unfold satMul
  have := Nat.mul_le_mul_right y h
  omega

theorem satMul_mono_right (x : Nat) {y y' : Nat} (h : y ≤ y') : satMul x y ≤ satMul x y' := by
  unfold satMul
  have := Nat.mul_le_mul_left x h
  omega

/-- The live caps hold exactly for the point mode 3 and the dual mode 5. -/
theorem liveCapMode_iff (mode : Nat) : liveCapMode mode = true ↔ mode = 3 ∨ mode = 5 := by
  simp [liveCapMode]

/-- The market cap of a live point is `10 × depth`, saturating: at most `10 × depth`, at most
    `u128::MAX`, and exactly `10 × depth` when that fits. -/
theorem livePointMarketCap_le (d : Nat) : livePointMarketCap d ≤ 10 * d := by
  unfold livePointMarketCap; have := satMul_le d 10; omega

theorem livePointMarketCap_exact {d : Nat} (h : d * 10 ≤ u128Max) :
    livePointMarketCap d = 10 * d := by
  unfold livePointMarketCap; rw [satMul_exact h]; omega

/-- The position cap of a live point never exceeds its market cap. -/
theorem livePointCap_le_market (d : Nat) : livePointCap d ≤ livePointMarketCap d := by
  unfold livePointCap livePointMarketCap; exact satMul_mono_right d (by decide)

/-- Secure caps: the position cap never exceeds the shared cap (`secureCaps_exact` gives both as
    `25 ×` and `35 ×` the floor when `35 ×` the floor fits `u128`). -/
theorem secureCaps_le (f : Nat) : (secureCaps f).1 ≤ (secureCaps f).2 := by
  unfold secureCaps; exact satMul_mono_right f (by decide)

/-- When `35 ×` the floor fits `u128`, the secure caps are `25 ×` and `35 ×` the floor. -/
theorem secureCaps_exact {f : Nat} (h : f * 35 ≤ u128Max) : secureCaps f = (25 * f, 35 * f) := by
  unfold secureCaps
  have h25 : f * 25 ≤ u128Max := Nat.le_trans (Nat.mul_le_mul_left f (by decide)) h
  rw [satMul_exact h25, satMul_exact h]
  simp only [Prod.mk.injEq]; omega

/-- Point caps with the secure lift are the secure caps (`pointCaps_sampled` without it;
    `pointCaps_le` orders the two caps in both cases). -/
theorem pointCaps_lift (f : Nat) : pointCaps f true = secureCaps f := rfl

/-- Point caps without the secure lift are the sampled caps. -/
theorem pointCaps_sampled (f : Nat) : pointCaps f false = sampledCaps f := rfl

/-- Point caps, with or without the lift: the position cap never exceeds the shared cap. -/
theorem pointCaps_le (f : Nat) (lift : Bool) : (pointCaps f lift).1 ≤ (pointCaps f lift).2 := by
  cases lift
  · exact sampledCaps_le f
  · exact secureCaps_le f

/-- Without the lift, the position cap is at most a tenth and the shared cap at most a quarter
    of the floor. -/
theorem pointCaps_sampled_le (f : Nat) :
    (pointCaps f false).1 ≤ f / 10 ∧ (pointCaps f false).2 ≤ f / 4 :=
  ⟨sampledCaps_fst_le f, sampledCaps_snd_le f⟩

/-- When `span` answers, both clocks fit `u32` and it answers them. The converse is `span_none`
    (no answer exactly when a clock does not fit); `span_eq_some_iff` states both directions. -/
theorem span_some {start stop : Int} {s e : Nat} (h : span start stop = some (s, e)) :
    0 ≤ start ∧ start ≤ 2 ^ 32 - 1 ∧ 0 ≤ stop ∧ stop ≤ 2 ^ 32 - 1 ∧
      (s : Int) = start ∧ (e : Int) = stop := by
  unfold span at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h1 h2
    refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ?_, ?_⟩ <;> omega
  · cases h

/-- `span` gives no answer exactly when a clock is negative or above `u32::MAX`. -/
theorem span_none {start stop : Int} :
    span start stop = none ↔ ¬ (0 ≤ start ∧ start ≤ 2 ^ 32 - 1 ∧ 0 ≤ stop ∧ stop ≤ 2 ^ 32 - 1) := by
  unfold span
  split <;> simp_all

/-- `span` answers `(s, e)` exactly when both clocks fit `u32` and `s` and `e` are their values. -/
theorem span_eq_some_iff {start stop : Int} {s e : Nat} :
    span start stop = some (s, e) ↔
      0 ≤ start ∧ start ≤ 2 ^ 32 - 1 ∧ 0 ≤ stop ∧ stop ≤ 2 ^ 32 - 1 ∧
        (s : Int) = start ∧ (e : Int) = stop := by
  refine ⟨span_some, fun ⟨h1, h2, h3, h4, h5, h6⟩ => ?_⟩
  unfold span
  rw [ite_eq_left ⟨h1, h2, h3, h4⟩, Option.some.injEq, Prod.mk.injEq]
  exact ⟨by omega, by omega⟩

/-- `meet` of two intervals is their intersection, written `(max start, min end)`. -/
theorem meet_some (s0 e0 s1 e1 : Nat) :
    meet (some (s0, e0)) (some (s1, e1)) = some (max s0 s1, min e0 e1) := rfl

theorem meet_none_left (b : Support) : meet none b = b := by
  cases b with
  | none => rfl
  | some p => obtain ⟨s, e⟩ := p; rfl

theorem meet_none_right (a : Support) : meet a none = a := by
  cases a with
  | none => rfl
  | some p => obtain ⟨s, e⟩ := p; rfl

theorem meet_comm (a b : Support) : meet a b = meet b a := by
  cases a with
  | none => rw [meet_none_left, meet_none_right]
  | some p =>
    cases b with
    | none => rw [meet_none_left, meet_none_right]
    | some q =>
      obtain ⟨s0, e0⟩ := p; obtain ⟨s1, e1⟩ := q
      simp only [meet, Option.some.injEq, Prod.mk.injEq]
      exact ⟨Nat.max_comm _ _, Nat.min_comm _ _⟩

/-- A fold of `meet` over supported intervals keeps a start at least each start met and an end
    at most each end met. -/
theorem foldl_meet_bounds (l : List (Support × Bool)) (acc : Support) (s e : Nat)
    (h : l.foldl (fun acc l => meet acc l.1) acc = some (s, e)) :
    (∀ s0 e0, acc = some (s0, e0) → s0 ≤ s ∧ e ≤ e0) ∧
      ∀ x ∈ l, ∀ s1 e1, x.1 = some (s1, e1) → s1 ≤ s ∧ e ≤ e1 := by
  induction l generalizing acc with
  | nil =>
    simp only [List.foldl_nil] at h
    subst h
    refine ⟨fun s0 e0 h0 => ?_, fun x hx => by cases hx⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h0
    omega
  | cons y ys ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨hacc, hys⟩ := ih (meet acc y.1) h
    refine ⟨fun s0 e0 h0 => ?_, fun x hx s1 e1 hx1 => ?_⟩
    · subst h0
      cases hy : y.1 with
      | none => rw [hy, meet_none_right] at hacc; exact hacc s0 e0 rfl
      | some q =>
        obtain ⟨s1, e1⟩ := q
        rw [hy, meet_some] at hacc
        have := hacc _ _ rfl
        omega
    · rcases List.mem_cons.mp hx with rfl | hx'
      · cases hacc0 : acc with
        | none =>
          rw [hx1, hacc0, meet_none_left] at hacc; exact hacc s1 e1 rfl
        | some q =>
          obtain ⟨s0, e0⟩ := q
          rw [hx1, hacc0, meet_some] at hacc
          have := hacc _ _ rfl
          omega
      · exact hys x hx' s1 e1 hx1

/-- A leg set with legs, all of them `POINT`, gives `POINT`. -/
theorem overlap_all_point {legs : List (Support × Bool)} (hne : legs ≠ [])
    (h : real legs = []) : overlap legs = some point := by
  unfold overlap; rw [if_pos ⟨h, hne⟩]

/-- Refused exactly in two cases, both on a sampled leg set: a real leg without support, or a
    common support that is missing, inverted or shorter than 120 s. -/
theorem overlap_none_iff {legs : List (Support × Bool)} (h1 : ¬ (real legs = [] ∧ legs ≠ [])) :
    overlap legs = none ↔
      sampledSet legs = true ∧
      ((real legs).any (fun l => l.1.isNone) = true ∨ short (common legs) = true) := by
  unfold overlap
  rw [if_neg h1]
  cases (real legs).any (fun l => l.1.isNone) <;> cases sampledSet legs <;>
    cases short (common legs) <;> simp

/-- On every leg list, refused exactly when the leg set is sampled and a real leg has no support
    or the common support is missing, inverted or shorter than 120 s: a sampled leg set has a real
    leg, so the all-`POINT` case is never refused. -/
theorem overlap_none_iff_any (legs : List (Support × Bool)) :
    overlap legs = none ↔
      sampledSet legs = true ∧
      ((real legs).any (fun l => l.1.isNone) = true ∨ short (common legs) = true) := by
  by_cases h1 : real legs = [] ∧ legs ≠ []
  · rw [overlap_all_point h1.2 h1.1]
    simp [sampledSet, h1.1]
  · exact overlap_none_iff h1

/-- Without a sampled leg set, `overlap` never refuses: it answers `None` when a real leg has no
    support, else the common support. -/
theorem overlap_unsampled {legs : List (Support × Bool)} (hs : sampledSet legs = false)
    (h1 : ¬ (real legs = [] ∧ legs ≠ [])) :
    overlap legs = some (if (real legs).any (fun l => l.1.isNone) then none else common legs) := by
  unfold overlap
  rw [if_neg h1, hs]
  cases (real legs).any (fun l => l.1.isNone) <;> simp

/-- An accepted sampled leg set has a common support of at least 120 s (`start ≤ end`) that lies
    inside every real leg's interval. -/
theorem overlap_sampled_common {legs : List (Support × Bool)} {c : Support}
    (h : overlap legs = some c) (hr : real legs ≠ []) (hs : sampledSet legs = true) :
    ∃ s e, c = some (s, e) ∧ s ≤ e ∧ 120 ≤ e - s ∧
      ∀ x ∈ real legs, ∃ s1 e1, x.1 = some (s1, e1) ∧ s1 ≤ s ∧ e ≤ e1 := by
  unfold overlap at h
  rw [if_neg (fun h' => hr h'.1), hs] at h
  cases hn : (real legs).any (fun l => l.1.isNone)
  · rw [hn] at h
    cases hc : common legs with
    | none => rw [hc] at h; simp [short] at h
    | some p =>
      obtain ⟨s, e⟩ := p
      rw [hc] at h
      cases hsh : short (some (s, e))
      · rw [hsh] at h
        simp only [Bool.false_eq_true, ite_false, Bool.true_and, Option.some.injEq] at h
        subst h
        simp only [short, decide_eq_false_iff_not, not_or, Nat.not_lt] at hsh
        refine ⟨s, e, rfl, hsh.1, hsh.2, fun x hx => ?_⟩
        have hxn := List.any_eq_false.mp hn x hx
        cases hx1 : x.1 with
        | none => simp [hx1] at hxn
        | some q =>
          obtain ⟨s1, e1⟩ := q
          obtain ⟨-, hall⟩ := foldl_meet_bounds (real legs) none s e hc
          exact ⟨s1, e1, rfl, hall x hx s1 e1 hx1⟩
      · rw [hsh] at h; simp at h
  · rw [hn] at h; simp at h

/-- `sampled_floor_usdc` answers exactly when `d ≤ 18`, `L ≠ 0`, `F · L · 10^6 < 2^256` and
    `⌊F · L · 10^6 / 10^d⌋ < 2^192`, and then answers `⌊F · L · 10^6 / (10^d · 2^64)⌋`. -/
theorem sampledFloorUsdc_some {floor lower d v : Nat}
    (h : sampledFloorUsdc floor lower d = some v) :
    d ≤ 18 ∧ lower ≠ 0 ∧ floor * lower * 1000000 < 2 ^ 256 ∧
      floor * lower * 1000000 / 10 ^ d < 2 ^ 192 ∧
      v = floor * lower * 1000000 / (10 ^ d * 2 ^ 64) := by
  unfold sampledFloorUsdc at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i h3
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨by omega, by omega, by omega, by omega, ?_⟩
        rw [Nat.div_div_eq_div_mul]

theorem sampledFloorUsdc_none_iff (floor lower d : Nat) :
    sampledFloorUsdc floor lower d = none ↔
      18 < d ∨ lower = 0 ∨ 2 ^ 256 ≤ floor * lower * 1000000 ∨
        2 ^ 192 ≤ floor * lower * 1000000 / 10 ^ d := by
  unfold sampledFloorUsdc
  split
  · rename_i h; simp only [true_iff]; omega
  · rename_i h1
    split
    · simp_all
    · rename_i h2
      split
      · simp_all
      · simp_all

/-- The converted floor is at most `F · L · 10^6 / (10^d · 2^64)`, and for six quote decimals it is
    `⌊F · L / 2^64⌋`: the floor itself at the unit price `L = 2^64`. -/
theorem sampledFloorUsdc_six {floor lower v : Nat} (h : sampledFloorUsdc floor lower 6 = some v) :
    v = floor * lower / 2 ^ 64 := by
  obtain ⟨-, -, -, -, hv⟩ := sampledFloorUsdc_some h
  rw [hv, show (10 : Nat) ^ 6 = 1000000 by decide, Nat.mul_comm (floor * lower) 1000000,
    Nat.mul_div_mul_left _ _ (by decide : 0 < 1000000)]

theorem sampledFloorUsdc_unit {floor v : Nat} (h : sampledFloorUsdc floor (2 ^ 64) 6 = some v) :
    v = floor := by
  rw [sampledFloorUsdc_six h, Nat.mul_div_cancel _ (Nat.two_pow_pos 64)]

end Spec.OracleCaps
