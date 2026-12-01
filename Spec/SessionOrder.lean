/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the `session` byte orders

Hand specification of the `session` byte orders (programs/engine/src/session.rs, commit
8f7606dd), as a Lean `module`. `lexLt tie l r` compares two byte lists position by position,
first position first: the first position where they differ decides (the smaller byte is less);
when one list runs out first or they agree everywhere, the answer is `tie`. `pubkey_bytes_lt`
(session.rs:197) is `lexLt false`; `market_tuple_lt` (session.rs:145) is `lexLt` with the
incarnation comparison as the tie. Integers only, nothing extracted.

A hand-written model: `Interface.Session` states the equality of the extracted functions with it.
-/

@[expose] public section
namespace RealSpec.SessionOrder

/-- The byte order of `pubkey_bytes_lt` (session.rs:197) and `market_tuple_lt` (session.rs:145):
    the first position where the lists differ decides; `tie` when one runs out first. -/
def lexLt (tie : Bool) : List Nat → List Nat → Bool
  | a :: l, b :: r => if a < b then true else if b < a then false else lexLt tie l r
  | _, _ => tie

/-- No byte list is below itself. -/
theorem lexLt_self (l : List Nat) : lexLt false l l = false := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [lexLt, Nat.lt_irrefl, if_false, ih]

/-- Of two byte lists, at most one is below the other. -/
theorem lexLt_asymm (l r : List Nat) (h : lexLt false l r = true) : lexLt false r l = false := by
  induction l generalizing r with
  | nil => cases r <;> simp_all [lexLt]
  | cons a l ih =>
    cases r with
    | nil => simp [lexLt] at h
    | cons b r =>
      simp only [lexLt] at h ⊢
      by_cases h1 : a < b
      · rw [if_neg (show ¬ b < a by omega), if_pos h1]
      · by_cases h2 : b < a
        · rw [if_neg h1, if_pos h2] at h; exact absurd h (by decide)
        · rw [if_neg h1, if_neg h2] at h
          rw [if_neg h2, if_neg h1]
          exact ih r h

/-- The order is transitive. -/
theorem lexLt_trans (l r s : List Nat) (h1 : lexLt false l r = true) (h2 : lexLt false r s = true) :
    lexLt false l s = true := by
  induction l generalizing r s with
  | nil => cases r <;> simp_all [lexLt]
  | cons a l ih =>
    cases r with
    | nil => simp [lexLt] at h1
    | cons b r =>
      cases s with
      | nil => simp [lexLt] at h2
      | cons c s =>
        simp only [lexLt] at h1 h2 ⊢
        by_cases hab : a < b
        · by_cases hbc : b < c
          · rw [if_pos (by omega)]
          · by_cases hcb : c < b
            · rw [if_neg hbc, if_pos hcb] at h2; exact absurd h2 (by decide)
            · rw [if_pos (by omega)]
        · by_cases hba : b < a
          · rw [if_neg hab, if_pos hba] at h1; exact absurd h1 (by decide)
          · have hab' : a = b := by omega
            subst hab'
            rw [if_neg hab, if_neg hba] at h1
            by_cases hbc : a < c
            · rw [if_pos hbc]
            · by_cases hcb : c < a
              · rw [if_neg hbc, if_pos hcb] at h2; exact absurd h2 (by decide)
              · rw [if_neg hbc, if_neg hcb] at h2
                rw [if_neg hbc, if_neg hcb]
                exact ih r s h1 h2

end RealSpec.SessionOrder
