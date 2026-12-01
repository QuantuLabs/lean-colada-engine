/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `FeedOiAccount::reserved_tail_is_zero`

Hand specification of `FeedOiAccount::reserved_tail_is_zero` (state/feed_oi.rs:43), programs/engine
at the program candidate d8a4d29f. The 40 reserved bytes of a feed account hold the funded filled
notional (bytes 0..16, read by `funded_filled_quote_e6`) and the funded open count (bytes 16..24,
read by `funded_open_count`); `reserved_tail_is_zero` answers whether the other 16 bytes, 24..40,
are all zero. Plain Lean; nothing here is extracted.

A hand-written model: `Interface.FeedOiTail` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace Spec.FeedOiTail

/-- The 16 bytes 24..40 of the reserved bytes (fewer when the list is shorter). -/
def tail (reserved : List Nat) : List Nat := (reserved.drop 24).take 16

/-- `reserved_tail_is_zero`: every byte of the tail is zero. -/
def tailIsZero (reserved : List Nat) : Bool := (tail reserved).all (· == 0)

/-- The answer is `true` exactly when every byte at an index from 24 to 39 is zero. -/
theorem tailIsZero_iff (reserved : List Nat) (h : reserved.length = 40) :
    tailIsZero reserved = true ↔ ∀ i, 24 ≤ i → i < 40 → reserved.getD i 0 = 0 := by
  unfold tailIsZero tail
  rw [List.all_eq_true]
  constructor
  · intro hall i h1 h2
    have hi : i - 24 < ((reserved.drop 24).take 16).length := by simp [h]; omega
    have hm := hall _ (List.getElem_mem hi)
    simp only [beq_iff_eq] at hm
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simpa [List.getElem_take, List.getElem_drop, show 24 + (i - 24) = i by omega] using hm
  · intro hz x hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
    have hk' : k < 16 := by simp [h] at hk; omega
    have := hz (24 + k) (by omega) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    simpa [List.getElem_take, List.getElem_drop] using this

end Spec.FeedOiTail
