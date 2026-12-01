/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of two exit-path functions of `accounting/close.rs`

Hand specification of two exit-path functions of `accounting/close.rs` (programs/engine at the
program candidate d8a4d29f), on integers below 2^64: `decrease_remaining_allocated_atoms`
(close.rs:455), the allocation a partial close keeps, and `degraded_close_price` (close.rs:806),
the execution price of a close at the carried band. The secure fill
(`secure::checked_secure_fill`, secure.rs:98) is an argument: what it returns is not specified
here. Nothing here is extracted.

A hand-written model: `Interface.BucketApply` and `Interface.CloseExit` state the equality of the
extracted functions with it.
-/

@[expose] public section

namespace RealSpec.CloseExit

/-- `decrease_remaining_allocated_atoms` for an allocation `allocated`, a position of size `size`
    (the absolute value of its signed size) and a reduction `reduce`: `none` (`InvalidArgument`)
    for a zero reduction or one at least the size; otherwise the allocation less its slice
    `⌊allocated · reduce / size⌋`. -/
def remaining (allocated size reduce : Nat) : Option Nat :=
  if reduce = 0 ∨ size ≤ reduce then none else some (allocated - allocated * reduce / size)

set_option linter.deprecated false in
/-- The allocation a partial close keeps is the remaining proportion
    `allocated · (size − reduce) / size` rounded up, and at most the allocation: the released slice
    is the reduced proportion rounded down. -/
theorem remaining_ceil {allocated size reduce v : Nat}
    (h : remaining allocated size reduce = some v) :
    allocated * (size - reduce) ≤ v * size ∧ v * size < allocated * (size - reduce) + size ∧
      v ≤ allocated := by
  unfold remaining at h
  by_cases h0 : reduce = 0 ∨ size ≤ reduce
  · rw [if_pos h0] at h; cases h
  · rw [if_neg h0] at h
    have hv : allocated - allocated * reduce / size = v := Option.some.inj h
    subst hv
    have hs : 0 < size := by omega
    have hrs : reduce ≤ size := by omega
    have h1 : allocated * reduce / size * size ≤ allocated * reduce := Nat.div_mul_le_self _ _
    have h2 : allocated * reduce < allocated * reduce / size * size + size := Nat.lt_div_mul_add hs
    have h3 : allocated * reduce ≤ allocated * size := Nat.mul_le_mul_left _ hrs
    have hq : allocated * reduce / size ≤ allocated :=
      Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h3) hs
    have h4 : allocated * reduce / size * size ≤ allocated * size := Nat.mul_le_mul_right _ hq
    rw [Nat.sub_mul, Nat.mul_sub]
    refine ⟨?_, ?_, Nat.sub_le _ _⟩ <;> omega

set_option linter.deprecated false in
/-- The refusal of `decrease_remaining_allocated_atoms`: exactly a zero reduction or one at least
    the position's size. -/
theorem remaining_none_iff (allocated size reduce : Nat) :
    remaining allocated size reduce = none ↔ reduce = 0 ∨ size ≤ reduce := by
  unfold remaining
  by_cases h0 : reduce = 0 ∨ size ≤ reduce
  · rw [if_pos h0]; exact ⟨fun _ => h0, fun _ => rfl⟩
  · rw [if_neg h0]; exact ⟨(fun h => nomatch h), fun h => absurd h h0⟩

/-- The errors of `degraded_close_price`: `Overflow` (12), when the secure fill fails, and
    `ExecutionBoundsExceeded` (36). -/
inductive DegErr
  | overflow
  | boundsExceeded
  deriving DecidableEq, Repr

/-- The largest `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- The lower band multiplier of `degraded_close_price` in bps: 9,850 (1.5 % below), 10,000 in
    recovery. -/
def floorBps (recovery : Bool) : Nat := if recovery then 10000 else 9850
/-- The upper band multiplier of `degraded_close_price` in bps: 10,150 (1.5 % above), 10,000 in
    recovery. -/
def ceilBps (recovery : Bool) : Nat := if recovery then 10000 else 10150

/-- The execution of `degraded_close_price` for the fill `f`: a buy at the larger of the fill and
    the carried upper bound times the ceiling multiplier, rounded up (at most `2^64 − 1`); a sell
    at the smaller of the fill and the carried lower bound times the floor multiplier, rounded
    down (at least 1). -/
def execution (lower upper f : Nat) (buy recovery : Bool) : Nat :=
  if buy then max (min ((upper * ceilBps recovery + 9999) / 10000) U64_MAX) f
  else min f (max (lower * floorBps recovery / 10000) 1)

/-- `degraded_close_price` for a bound `bound`, the carried lower and upper bounds, the fill
    (`none` when the secure fill fails; without a reference the fill is the quote), the side, the
    limit and the recovery flag: `Overflow` for a failed fill; `ExecutionBoundsExceeded` for an
    execution of 0, a buy above the limit or a sell below it; otherwise the execution and the
    larger of the bound and the execution. -/
def price (bound lower upper : Nat) (fill : Option Nat) (buy : Bool) (limit : Nat)
    (recovery : Bool) : Except DegErr (Nat × Nat) :=
  match fill with
  | none => .error .overflow
  | some f =>
    if execution lower upper f buy recovery = 0 ∨
        (buy = true ∧ limit < execution lower upper f buy recovery) ∨
        (buy = false ∧ execution lower upper f buy recovery < limit) then .error .boundsExceeded
    else .ok (execution lower upper f buy recovery,
        max bound (execution lower upper f buy recovery))

set_option linter.deprecated false in
/-- A successful degraded close answers its execution and a bound at least the execution and at
    least the bound passed in; the execution is not 0. -/
theorem price_ok {bound lower upper limit : Nat} {fill : Option Nat} {buy recovery : Bool}
    {e b : Nat} (h : price bound lower upper fill buy limit recovery = .ok (e, b)) :
    ∃ f, fill = some f ∧ e = execution lower upper f buy recovery ∧ 0 < e ∧ e ≤ b ∧ bound ≤ b ∧
      (buy = true → e ≤ limit) ∧ (buy = false → limit ≤ e) := by
  cases fill with
  | none => simp [price] at h
  | some f =>
    simp only [price] at h
    by_cases hc : execution lower upper f buy recovery = 0 ∨
        (buy = true ∧ limit < execution lower upper f buy recovery) ∨
        (buy = false ∧ execution lower upper f buy recovery < limit)
    · rw [if_pos hc] at h; cases h
    · rw [if_neg hc] at h
      have h0 : execution lower upper f buy recovery ≠ 0 := fun h' => hc (Or.inl h')
      have h1 : buy = true → execution lower upper f buy recovery ≤ limit := fun hb' =>
        Nat.not_lt.mp (fun h' => hc (Or.inr (Or.inl ⟨hb', h'⟩)))
      have h2 : buy = false → limit ≤ execution lower upper f buy recovery := fun hb' =>
        Nat.not_lt.mp (fun h' => hc (Or.inr (Or.inr ⟨hb', h'⟩)))
      obtain ⟨he, hb⟩ := Prod.mk.inj (Except.ok.inj h)
      subst he hb
      exact ⟨f, rfl, rfl, Nat.pos_of_ne_zero h0, Nat.le_max_right _ _, Nat.le_max_left _ _, h1, h2⟩

/-- A buy executes at no less than the fill and no less than the carried upper bound times the
    ceiling multiplier, rounded up, unless that passes `2^64 − 1`. -/
theorem execution_buy (lower upper f : Nat) (recovery : Bool) :
    f ≤ execution lower upper f true recovery ∧
      (upper * ceilBps recovery ≤ U64_MAX * 10000 →
        upper * ceilBps recovery ≤ execution lower upper f true recovery * 10000) := by
  show f ≤ max (min ((upper * ceilBps recovery + 9999) / 10000) U64_MAX) f ∧
      (upper * ceilBps recovery ≤ U64_MAX * 10000 →
        upper * ceilBps recovery ≤ max (min ((upper * ceilBps recovery + 9999) / 10000) U64_MAX)
            f * 10000)
  refine ⟨Nat.le_max_right _ _, fun hu => ?_⟩
  generalize upper * ceilBps recovery = X at hu ⊢
  generalize U64_MAX = M at hu ⊢
  have h1 : X ≤ (X + 9999) / 10000 * 10000 := by clear hu; omega
  have h3 : X ≤ min ((X + 9999) / 10000) M * 10000 := by
    rcases Nat.le_total ((X + 9999) / 10000) M with h | h
    · rw [Nat.min_eq_left h]; exact h1
    · rw [Nat.min_eq_right h]; exact hu
  exact Nat.le_trans h3 (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))

/-- A sell executes at no more than the fill and no more than the carried lower bound times the
    floor multiplier, rounded down, unless that is below 1. -/
theorem execution_sell (lower upper f : Nat) (recovery : Bool) :
    execution lower upper f false recovery ≤ f ∧
      (10000 ≤ lower * floorBps recovery →
        execution lower upper f false recovery * 10000 ≤ lower * floorBps recovery) := by
  show min f (max (lower * floorBps recovery / 10000) 1) ≤ f ∧
      (10000 ≤ lower * floorBps recovery →
        min f (max (lower * floorBps recovery / 10000) 1) * 10000 ≤ lower * floorBps recovery)
  refine ⟨Nat.min_le_left _ _, fun hl => ?_⟩
  generalize lower * floorBps recovery = X at hl ⊢
  have h1 : max (X / 10000) 1 = X / 10000 := Nat.max_eq_left (by omega)
  calc min f (max (X / 10000) 1) * 10000 ≤ max (X / 10000) 1 * 10000 :=
        Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
    _ = X / 10000 * 10000 := by rw [h1]
    _ ≤ X := Nat.div_mul_le_self _ _

/-- What a successful degraded close says for the fill `f`: the execution is not 0; the bound
    answered is at least the execution and the bound passed in; a buy executes at no less than the
    fill, no less than the upper bound times the ceiling multiplier (unless that passes
    `2^64 − 1`), and at most the limit; a sell at no more than the fill, no more than the lower
    bound times the floor multiplier (when that is at least 1), and at least the limit. -/
theorem price_facts {bound lower upper limit f e b : Nat} {buy rec : Bool}
    (hp : price bound lower upper (some f) buy limit rec = .ok (e, b)) :
    0 < e ∧ e ≤ b ∧ bound ≤ b ∧
    (buy = true → f ≤ e ∧
      (upper * ceilBps rec ≤ U64_MAX * 10000 → upper * ceilBps rec ≤ e * 10000) ∧ e ≤ limit) ∧
    (buy = false → e ≤ f ∧
      (10000 ≤ lower * floorBps rec → e * 10000 ≤ lower * floorBps rec) ∧ limit ≤ e) := by
  obtain ⟨f', hf, he, h0, heb, hb, hbuy, hsell⟩ := price_ok hp
  cases hf
  refine ⟨h0, heb, hb, fun hB => ?_, fun hS => ?_⟩
  · subst hB
    obtain ⟨h1, h2⟩ := execution_buy lower upper f rec
    rw [← he] at h1 h2
    exact ⟨h1, h2, hbuy rfl⟩
  · subst hS
    obtain ⟨h1, h2⟩ := execution_sell lower upper f rec
    rw [← he] at h1 h2
    exact ⟨h1, h2, hsell rfl⟩

end RealSpec.CloseExit
