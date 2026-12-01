/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.SessionOrder

/-!
# Properties of the session byte orders of `Spec/SessionOrder.lean`

Properties of the session byte orders of `Spec/SessionOrder.lean`: on lists of the same length,
`lexLt tie` is the strict order `lexLt false` with `tie` deciding equal lists, so the
(market, incarnation) order of `market_tuple_lt` is a strict order.

Rust source: `session.rs` under `programs/engine/src` at commit 8f7606dd, as `Spec.SessionOrder`
gives it.

Proven on the specification only; `Headline.Session` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.SessionOrder

/-- On lists of the same length, `lexLt tie` is `lexLt false`, or `tie` on equal lists. -/
theorem lexLt_tie (t : Bool) (l r : List Nat) (h : l.length = r.length) :
    lexLt t l r = (lexLt false l r || (decide (l = r) && t)) := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => simp [lexLt]
    | cons b r => simp at h
  | cons a l ih =>
    cases r with
    | nil => simp at h
    | cons b r =>
      simp only [lexLt]
      by_cases hab : a < b
      · simp [hab]
      · by_cases hba : b < a
        · have hne : a ≠ b := by omega
          simp [hab, hba, hne]
        · have hab' : a = b := by omega
          subst hab'
          simp only [hab, ↓reduceIte]
          rw [ih r (by simpa using h)]
          simp

/-- No (bytes, incarnation) pair is below itself. -/
theorem tuple_irrefl (l : List Nat) (x : Nat) : lexLt (decide (x < x)) l l = false := by
  rw [show decide (x < x) = false by simp]
  exact lexLt_self l

/-- The (bytes, incarnation) order is transitive on lists of the same length. -/
theorem tuple_trans {a b c : List Nat} {x y z : Nat} (hab : a.length = b.length)
    (hbc : b.length = c.length) (h1 : lexLt (decide (x < y)) a b = true)
    (h2 : lexLt (decide (y < z)) b c = true) : lexLt (decide (x < z)) a c = true := by
  rw [lexLt_tie _ _ _ hab] at h1
  rw [lexLt_tie _ _ _ hbc] at h2
  rw [lexLt_tie _ _ _ (hab.trans hbc)]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
  · exact .inl (lexLt_trans _ _ _ h1 h2)
  · exact .inl h1
  · exact .inl h2
  · exact .inr ⟨rfl, by omega⟩

end RealSpec.SessionOrder
