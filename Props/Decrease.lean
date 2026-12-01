/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.DecreaseM

/-!
# Properties of `RealSpec.DecreaseM.decrease`

Properties of `RealSpec.DecreaseM.decrease` (`candidate_decrease_position`, program candidate
d8a4d29f), on the specification, without extracted code: an answer moves the size by the reduction toward 0 without
reaching it, keeps the funding basis, sets the entry notional to the new absolute size, adds 1 to
the revision, and leaves a position that the shape check accepts; the refusals.

Rust source: `accounting/position.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.DecreaseM` gives it.

Proven on the specification only; `Headline.Decrease` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.DecreaseM
open RealSpec.PositionShape

theorem ite_err_ok {α : Type} {q : Prop} [Decidable q] {x : Nat} {b : Except Nat α} {v : α}
    (h : (if q then .error x else b) = .ok v) : ¬ q ∧ b = .ok v := by
  by_cases hq : q
  · rw [ite_eq_left hq] at h; cases h
  · rw [ite_eq_right hq] at h; exact ⟨hq, h⟩

theorem emod_lt_natAbs (a b : Int) (h : b ≠ 0) : a % b < (b.natAbs : Int) := by
  rcases Int.lt_or_gt_of_ne h with hb | hb
  · have := Int.emod_lt_of_pos a (show 0 < -b by omega)
    rw [Int.emod_neg] at this; omega
  · have := Int.emod_lt_of_pos a hb; omega

/-- What an answer of the decrease is made of: the position passed the shape check, the reduction
    is above 0 and below the absolute size, and the written fields are those of `decrease`. -/
theorem decrease_ok {p : Pos} {reduce : Nat} {n : Next} (h : decrease p reduce = .ok n) :
    shape p.toPos = .ok () ∧ reduce ≠ 0 ∧ reduce < p.size.natAbs ∧
      n.size = nextSize p.size reduce ∧ n.notional = n.size.natAbs ∧
      n.fundingCheckpoint = Int.ediv (basis n.size p.fundingCheckpoint p.fundingRemainder) n.size ∧
      n.fundingRemainder = Int.emod (basis n.size p.fundingCheckpoint p.fundingRemainder) n.size ∧
      n.revision = p.revision + 1 ∧
      inI128 (basis n.size p.fundingCheckpoint p.fundingRemainder) = true := by
  unfold decrease at h
  cases hs : shape p.toPos with
  | error c => rw [hs] at h; cases h
  | ok u =>
    cases u
    rw [hs] at h
    dsimp only at h
    obtain ⟨c1, h⟩ := ite_err_ok h
    obtain ⟨c2, h⟩ := ite_err_ok h
    obtain ⟨c3, h⟩ := ite_err_ok h
    obtain ⟨c4, h⟩ := ite_err_ok h
    obtain ⟨c5, h⟩ := ite_err_ok h
    cases h
    refine ⟨rfl, by omega, by omega, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simpa using c3

/-- A decrease moves the size by `reduce` toward 0 and never reaches 0: the new size is on the
    side of the old one, and its absolute value is the old one less `reduce`. -/
theorem decrease_size {p : Pos} {reduce : Nat} {n : Next} (h : decrease p reduce = .ok n) :
    n.size.natAbs + reduce = p.size.natAbs ∧ n.size.sign = p.size.sign ∧ 0 < reduce := by
  obtain ⟨-, h1, h2, h3, -⟩ := decrease_ok h
  rw [h3]; unfold nextSize
  rcases Int.lt_trichotomy p.size 0 with hs | hs | hs
  · rw [Int.sign_eq_neg_one_of_neg hs]
    have hn : p.size - -1 * (reduce : Int) < 0 := by omega
    rw [Int.sign_eq_neg_one_of_neg hn]; omega
  · rw [hs] at h2; simp at h2
  · rw [Int.sign_eq_one_of_pos hs]
    have hn : 0 < p.size - 1 * (reduce : Int) := by omega
    rw [Int.sign_eq_one_of_pos hn]; omega

/-- A decrease keeps the funding basis: at the new size, size times checkpoint plus remainder is
    the same with the new checkpoint and remainder as with the old ones, and the new remainder is
    at least 0 and below the new absolute size. -/
theorem decrease_funding {p : Pos} {reduce : Nat} {n : Next} (h : decrease p reduce = .ok n) :
    n.size * n.fundingCheckpoint + n.fundingRemainder =
      n.size * p.fundingCheckpoint + p.fundingRemainder ∧
    0 ≤ n.fundingRemainder ∧ n.fundingRemainder < n.size.natAbs := by
  obtain ⟨-, -, h2, -, -, hc, hr, -, -⟩ := decrease_ok h
  obtain ⟨hs, -, -⟩ := decrease_size h
  have h0 : n.size ≠ 0 := by omega
  rw [hc, hr]
  exact ⟨Int.mul_ediv_add_emod _ _, Int.emod_nonneg _ h0, emod_lt_natAbs _ _ h0⟩

/-- After a decrease the entry notional is the new absolute size: the old one less `reduce`. -/
theorem decrease_notional {p : Pos} {reduce : Nat} {n : Next} (h : decrease p reduce = .ok n) :
    n.notional = n.size.natAbs ∧ n.notional + reduce = p.size.natAbs := by
  obtain ⟨-, -, -, -, hn, -⟩ := decrease_ok h
  obtain ⟨hs, -, -⟩ := decrease_size h
  exact ⟨hn, by rw [hn]; exact hs⟩

/-- A decrease adds 1 to the revision. -/
theorem decrease_revision {p : Pos} {reduce : Nat} {n : Next} (h : decrease p reduce = .ok n) :
    n.revision = p.revision + 1 :=
  (decrease_ok h).2.2.2.2.2.2.2.1

/-- A position the shape check accepts, with a reduction of 0 or of at least its absolute size,
    is refused with `InvalidArgument`. -/
theorem decrease_refuses_reduction {p : Pos} {reduce : Nat} (hs : shape p.toPos = .ok ())
    (hr : reduce = 0 ∨ p.size.natAbs ≤ reduce) : decrease p reduce = .error INVALID_ARGUMENT := by
  unfold decrease; rw [hs]; dsimp only; exact ite_eq_left hr

/-- A position the shape check refuses is refused with `InvalidAccountData`. -/
theorem decrease_refuses_shape {p : Pos} {reduce : Nat} {c : Nat} (hs : shape p.toPos = .error c) :
    decrease p reduce = .error INVALID_DATA := by
  unfold decrease; rw [hs]; dsimp only; rw [shape_error hs]

/-- The checkpoint a decrease writes is never `i128::MIN`, for a checkpoint of an `i128` other
    than `i128::MIN` and a remainder at least 0. -/
theorem checkpoint_ne {ns ck rm : Int} (h0 : ns ≠ 0) (hnb : ns.natAbs < 2 ^ 63)
    (hck : ck.natAbs ≤ 2 ^ 127) (hck' : ck ≠ I128_MIN) (hrm : 0 ≤ rm)
    (hin : inI128 (basis ns ck rm) = true) : Int.ediv (basis ns ck rm) ns ≠ I128_MIN := by
  intro hq
  have hd := Int.mul_ediv_add_emod (basis ns ck rm) ns
  have hr0 := Int.emod_nonneg (basis ns ck rm) h0
  have hr1 := emod_lt_natAbs (basis ns ck rm) ns h0
  have hB := of_decide_eq_true hin
  have e : Int.ediv (basis ns ck rm) ns = basis ns ck rm / ns := rfl
  rw [e] at hq
  rw [hq] at hd
  have hbd : basis ns ck rm = ns * ck + rm := rfl
  generalize basis ns ck rm % ns = r at hd hr0 hr1
  generalize basis ns ck rm = B at hd hB hbd
  unfold I128_MIN at hd hB hck'
  unfold I128_MAX at hB
  rcases (show ns = 1 ∨ ns = -1 ∨ 2 ≤ ns ∨ ns ≤ -2 by omega) with h1 | h1 | h1 | h1
  · subst h1; omega
  · subst h1; omega
  · omega
  · omega

/-- A decrease leaves a position that the shape check accepts: any position `q` whose written
    fields are those of the answer and whose other fields are those of `p` passes the check, when
    the size of `p` is that of an `i64` and its checkpoint that of an `i128`. -/
theorem decrease_shape {p : Pos} {reduce : Nat} {n : Next} (hb : p.size.natAbs ≤ 2 ^ 63)
    (hc : p.fundingCheckpoint.natAbs ≤ 2 ^ 127) (h : decrease p reduce = .ok n)
    {q : RealSpec.PositionShape.Pos} (q1 : q.size = n.size) (q2 : q.notional = n.notional)
    (q3 : q.fundingCheckpoint = n.fundingCheckpoint)
    (q4 : q.fundingRemainder = n.fundingRemainder) (q5 : q.isOpen = p.isOpen)
    (q6 : q.entryPrice = p.entryPrice) (q7 : q.pnlRemainder = p.pnlRemainder)
    (q8 : q.grossCredit = p.grossCredit) (q9 : q.feeBps = p.feeBps) : shape q = .ok () := by
  obtain ⟨hs, -, h2, -, hn, hck, -, -, hin⟩ := decrease_ok h
  obtain ⟨s1, -, -, s4, -, s6, s7, s8, -, s10, s11, s12⟩ := shape_ok hs
  obtain ⟨z1, -, z3⟩ := decrease_size h
  obtain ⟨-, f2, f3⟩ := decrease_funding h
  have hn0 : n.size ≠ 0 := by omega
  have hnb : n.size.natAbs < 2 ^ 63 := by omega
  refine shape_of (by rw [q1]; omega) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [q5]; exact s1
  · rw [q1]; exact hn0
  · rw [q1]; unfold I64_MIN; omega
  · rw [q6]; exact s4
  · rw [q2, q1]; exact hn
  · rw [q7]; exact s6
  · rw [q3, hck]; exact checkpoint_ne hn0 hnb hc s7 s8 hin
  · rw [q4]; exact f2
  · rw [q4, q1]; exact f3
  · rw [q8]; exact s10
  · rw [q9]; exact s11
  · rw [q9]; exact s12

end RealSpec.DecreaseM
