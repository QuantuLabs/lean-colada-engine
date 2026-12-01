/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.IncreaseM
public import Props.Decrease

/-!
# Properties of `RealSpec.IncreaseM.increase`

Properties of `RealSpec.IncreaseM.increase` (`candidate_increase_position`, program candidate
d8a4d29f), on the specification, without extracted code: an answer moves the size by `delta`
away from 0 on its side, sets the entry notional to the sum of the two absolute sizes, moves the
funding basis by `delta · index`, allocates exactly the added atoms, adds 1 to the revision, and
sets an entry price between the old entry price and the execution price, rounded up for a long
and down for a short; the refusals.

Rust source: `accounting/position.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.IncreaseM` gives it.

Proven on the specification only; `Headline.Increase` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.IncreaseM
open RealSpec.PositionShape
open RealSpec.DecreaseM (INVALID_ARGUMENT I128_MAX inI128 ite_err_ok emod_lt_natAbs)

/-- What an answer of the increase is made of: the position passed the shape check, `delta` and
    the price are not 0 and `delta` is on the side of the size, and the written fields are those
    of `increase`, with an entry price from 1 to `u64::MAX`. -/
theorem increase_ok {p : Pos} {delta : Int} {price : Nat} {index : Int} {added : Nat} {n : Next}
    (h : increase p delta price index added = .ok n) :
    shape p.toPos = .ok () ∧ delta ≠ 0 ∧ price ≠ 0 ∧ side p.size = side delta ∧
    n.size = p.size + delta ∧ n.size ≠ 0 ∧ n.notional = n.size.natAbs ∧
    n.fundingCheckpoint =
      Int.ediv (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) n.size ∧
    n.fundingRemainder =
      Int.emod (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) n.size ∧
    n.entryPrice = entryAfter (side delta) (n.notional * p.entryPrice * price)
      (p.size.natAbs * price + delta.natAbs * p.entryPrice) ∧
    p.size.natAbs * price + delta.natAbs * p.entryPrice ≠ 0 ∧
    n.entryPrice ≠ 0 ∧ n.entryPrice < 2 ^ 64 ∧
    n.allocated = p.allocated + added ∧ n.allocated < 2 ^ 64 ∧
    n.revision = p.revision + 1 ∧ n.revision < 2 ^ 64 := by
  unfold increase at h
  cases hs : shape p.toPos with
  | error c => rw [hs] at h; cases h
  | ok u =>
    cases u
    rw [hs] at h
    dsimp only at h
    obtain ⟨c1, h⟩ := ite_err_ok h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨c7, h⟩ := ite_err_ok h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨-, h⟩ := ite_err_ok h
    obtain ⟨c14, h⟩ := ite_err_ok h
    obtain ⟨c15, h⟩ := ite_err_ok h
    obtain ⟨c16, h⟩ := ite_err_ok h
    obtain ⟨c17, h⟩ := ite_err_ok h
    obtain ⟨c18, h⟩ := ite_err_ok h
    cases h
    refine ⟨rfl, fun e => c1 (Or.inl e), fun e => c1 (Or.inr (Or.inr (Or.inl e))),
      Decidable.byContradiction fun e => c1 (Or.inr (Or.inr (Or.inr e))), rfl,
      fun e => c7 (Or.inl e), rfl, rfl, rfl, rfl, c14, c16, Nat.lt_of_not_le c15, rfl,
      Nat.lt_of_not_le c17, rfl, Nat.lt_of_not_le c18⟩

/-- An increase moves the size by `delta` away from 0 on its side: the new size has the sign of
    the old one, and the entry notional is the sum of the absolute values of the size and of
    `delta`. -/
theorem increase_size {p : Pos} {delta : Int} {price : Nat} {index : Int} {added : Nat} {n : Next}
    (h : increase p delta price index added = .ok n) :
    n.size = p.size + delta ∧ n.size.sign = p.size.sign ∧
      n.notional = p.size.natAbs + delta.natAbs := by
  obtain ⟨hs, h1, -, h3, h4, -, h6, -⟩ := increase_ok h
  obtain ⟨-, s2, -⟩ := shape_ok hs
  have hd := decide_eq_decide.mp h3
  refine ⟨h4, ?_, ?_⟩
  · rw [h4]
    rcases Int.lt_or_gt_of_ne s2 with hn | hn
    · have hd' : delta < 0 := by
        have : ¬ 0 < delta := fun e => absurd (hd.mpr e) (by omega)
        omega
      rw [Int.sign_eq_neg_one_of_neg hn, Int.sign_eq_neg_one_of_neg (by omega)]
    · have hd' : 0 < delta := hd.mp hn
      rw [Int.sign_eq_one_of_pos hn, Int.sign_eq_one_of_pos (by omega)]
  · rw [h6, h4]
    rcases Int.lt_or_gt_of_ne s2 with hn | hn
    · have hd' : delta < 0 := by
        have : ¬ 0 < delta := fun e => absurd (hd.mpr e) (by omega)
        omega
      omega
    · have hd' : 0 < delta := hd.mp hn
      omega

/-- An increase moves the funding basis by `delta · index`: at the new size, size times checkpoint
    plus remainder is the old basis plus `delta · index`, and the new remainder is at least 0 and
    below the new absolute size. -/
theorem increase_funding {p : Pos} {delta : Int} {price : Nat} {index : Int} {added : Nat}
    {n : Next} (h : increase p delta price index added = .ok n) :
    n.size * n.fundingCheckpoint + n.fundingRemainder =
      p.size * p.fundingCheckpoint + p.fundingRemainder + delta * index ∧
    0 ≤ n.fundingRemainder ∧ n.fundingRemainder < n.size.natAbs := by
  obtain ⟨-, -, -, -, -, h0, -, hc, hr, -⟩ := increase_ok h
  rw [hc, hr]
  have hd := Int.mul_ediv_add_emod (p.size * p.fundingCheckpoint + delta * index +
    p.fundingRemainder) n.size
  refine ⟨?_, Int.emod_nonneg _ h0, emod_lt_natAbs _ _ h0⟩
  have e1 : Int.ediv (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) n.size =
    (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) / n.size := rfl
  have e2 : Int.emod (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) n.size =
    (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) % n.size := rfl
  rw [e1, e2, hd]
  omega

/-- What an increase allocates: the allocated atoms of the answer are those of the position plus
    the added atoms, below `2^64`. -/
theorem increase_allocates {p : Pos} {delta : Int} {price : Nat} {index : Int} {added : Nat}
    {n : Next} (h : increase p delta price index added = .ok n) :
    n.allocated = p.allocated + added ∧ n.allocated < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, -⟩ := increase_ok h
  exact ⟨h1, h2⟩

/-- An increase adds 1 to the revision. -/
theorem increase_revision {p : Pos} {delta : Int} {price : Nat} {index : Int} {added : Nat}
    {n : Next} (h : increase p delta price index added = .ok n) :
    n.revision = p.revision + 1 :=
  (increase_ok h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem hi_bound (old dn e pr M : Nat) (he : e ≤ M) (hp : pr ≤ M) :
    (old + dn) * e * pr ≤ M * (old * pr + dn * e) := by
  have h1 : old * pr * e ≤ old * pr * M := Nat.mul_le_mul_left _ he
  have h2 : dn * e * pr ≤ dn * e * M := Nat.mul_le_mul_left _ hp
  have e1 : (old + dn) * e * pr = old * pr * e + dn * e * pr := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm old e pr]
  have e2 : M * (old * pr + dn * e) = old * pr * M + dn * e * M := by
    rw [Nat.mul_comm, Nat.add_mul]
  rw [e1, e2]; exact Nat.add_le_add h1 h2

theorem lo_bound (old dn e pr m : Nat) (he : m ≤ e) (hp : m ≤ pr) :
    m * (old * pr + dn * e) ≤ (old + dn) * e * pr := by
  have h1 : old * pr * m ≤ old * pr * e := Nat.mul_le_mul_left _ he
  have h2 : dn * e * m ≤ dn * e * pr := Nat.mul_le_mul_left _ hp
  have e1 : (old + dn) * e * pr = old * pr * e + dn * e * pr := by
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm old e pr]
  have e2 : m * (old * pr + dn * e) = old * pr * m + dn * e * m := by
    rw [Nat.mul_comm, Nat.add_mul]
  rw [e1, e2]; exact Nat.add_le_add h1 h2

/-- The weighted quotient lies between the two prices: for a nonzero denominator,
    `(old + dn) · e · pr` over `old · pr + dn · e`, rounded either way, is at least the smaller of
    `e` and `pr` and at most the larger. -/
theorem entry_between (up : Bool) (old dn e pr : Nat) (hD : old * pr + dn * e ≠ 0) :
    min e pr ≤ entryAfter up ((old + dn) * e * pr) (old * pr + dn * e) ∧
    entryAfter up ((old + dn) * e * pr) (old * pr + dn * e) ≤ max e pr := by
  have hD0 : 0 < old * pr + dn * e := Nat.pos_of_ne_zero hD
  have hi := hi_bound old dn e pr (max e pr) (Nat.le_max_left e pr) (Nat.le_max_right e pr)
  have lo := lo_bound old dn e pr (min e pr) (Nat.min_le_left e pr) (Nat.min_le_right e pr)
  generalize (old + dn) * e * pr = N at hi lo ⊢
  generalize old * pr + dn * e = D at hi lo hD0 ⊢
  generalize max e pr = M at hi ⊢
  generalize min e pr = m at lo ⊢
  unfold entryAfter
  cases up with
  | true =>
    simp only [↓reduceIte]
    refine ⟨(Nat.le_div_iff_mul_le hD0).2 ?_, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hD0).2 ?_)⟩
    · omega
    · rw [Nat.succ_mul]; omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨(Nat.le_div_iff_mul_le hD0).2 lo, Nat.div_le_of_le_mul ?_⟩
    rw [Nat.mul_comm]; exact hi

/-- The rounding: rounded up, the quotient times the denominator is at least the numerator;
    rounded down, at most. -/
theorem entry_rounding (num den : Nat) (hD : den ≠ 0) :
    num ≤ entryAfter true num den * den ∧ entryAfter false num den * den ≤ num := by
  have hD0 : 0 < den := Nat.pos_of_ne_zero hD
  unfold entryAfter
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, Nat.div_mul_le_self num den⟩
  have h1 := Nat.div_add_mod (num + den - 1) den
  have h2 := Nat.mod_lt (num + den - 1) hD0
  rw [Nat.mul_comm]
  omega

/-- The entry price after an increase: the entry price of the answer is the sum of the absolute
    values of the size and of `delta`, times the old entry price, times the execution price, over
    the absolute size times the execution price plus the absolute value of `delta` times the old
    entry price; it lies between the old entry price and the execution price, and it is rounded
    up for a long (`delta > 0`) and down for a short. -/
theorem increase_entry {p : Pos} {delta : Int} {price : Nat} {index : Int} {added : Nat}
    {n : Next} (h : increase p delta price index added = .ok n) :
    n.entryPrice = entryAfter (side delta)
      ((p.size.natAbs + delta.natAbs) * p.entryPrice * price)
      (p.size.natAbs * price + delta.natAbs * p.entryPrice) ∧
    min p.entryPrice price ≤ n.entryPrice ∧ n.entryPrice ≤ max p.entryPrice price ∧
    (0 < delta → (p.size.natAbs + delta.natAbs) * p.entryPrice * price ≤
      n.entryPrice * (p.size.natAbs * price + delta.natAbs * p.entryPrice)) ∧
    (delta < 0 → n.entryPrice * (p.size.natAbs * price + delta.natAbs * p.entryPrice) ≤
      (p.size.natAbs + delta.natAbs) * p.entryPrice * price) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, he, hD, -⟩ := increase_ok h
  obtain ⟨-, -, hn⟩ := increase_size h
  rw [hn] at he
  have hb := entry_between (side delta) p.size.natAbs delta.natAbs p.entryPrice price hD
  have hr := entry_rounding ((p.size.natAbs + delta.natAbs) * p.entryPrice * price)
    (p.size.natAbs * price + delta.natAbs * p.entryPrice) hD
  rw [← he] at hb
  refine ⟨he, hb.1, hb.2, fun hp => ?_, fun hm => ?_⟩
  · rw [he, show side delta = true from decide_eq_true hp]; exact hr.1
  · rw [he, show side delta = false from decide_eq_false (by omega)]; exact hr.2

/-- A position the shape check accepts, with a `delta` of 0 or `i64::MIN`, a price of 0 or a
    `delta` on the other side of the size, is refused with `InvalidArgument`. -/
theorem increase_refuses_argument {p : Pos} {delta : Int} {price : Nat} {index : Int}
    {added : Nat} (hs : shape p.toPos = .ok ())
    (hr : delta = 0 ∨ delta = I64_MIN ∨ price = 0 ∨ side p.size ≠ side delta) :
    increase p delta price index added = .error INVALID_ARGUMENT := by
  unfold increase; rw [hs]; dsimp only; exact ite_eq_left hr

/-- A position the shape check refuses is refused with `InvalidAccountData`. -/
theorem increase_refuses_shape {p : Pos} {delta : Int} {price : Nat} {index : Int} {added : Nat}
    {c : Nat} (hs : shape p.toPos = .error c) :
    increase p delta price index added = .error INVALID_DATA := by
  unfold increase; rw [hs]; dsimp only; rw [shape_error hs]

end RealSpec.IncreaseM
