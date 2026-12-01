/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.OracleFeedDepth
/-!
# The rows of `feed_depth_usd` in `oracle/admission.rs` on every input

Hand-written specification of `feed_depth_rows` (`programs/engine/src/oracle/admission.rs:78`,
program commit 5b65de6c, engine tree 35112c97) on every input. Each row is `row` of
`Spec/OracleFeedDepth.lean`; the one case `row` leaves out is the panic of `feed_depth_row`
(admission.rs:95) when the end of a row's ring, `ringAt r + RING_LEN`, computed in `usize`, passes
the usize maximum `umax` (an integer overflow). The rows run in order from the depth `d` and the
count `k`; the first refusal stops the rows (the later rows are not read); `none` is that panic.
On rows whose rings all end below `umax`, the answer is `rows` (`rowsAt_eq_rows`). Plain Lean on
natural numbers; nothing here is extracted. This file does not establish what the caller
(`feed_depth_usd`) passes.
-/
@[expose] public section

namespace RealSpec.FeedDepthRows
open Spec.OracleFeedDepth

/-- `feed_depth_rows` (admission.rs:78) over the rows `r .. r + m` from the depth `d` and the
    count `k`, with a usize maximum `umax`: `none` (an integer overflow) when a row reached before
    any refusal has a ring end above `umax`; otherwise the first refusal of `row`, or the least
    completed depth and the count of the counted rows. -/
def rowsAt (umax : Nat) (x : List Nat) (mask minEnd : Nat) :
    Nat → Nat → Nat → Nat → Option (Except Nat (Nat × Nat))
  | _, 0, d, k => some (.ok (d, k))
  | r, m + 1, d, k =>
    if umax < ringAt r + RING_LEN then none
    else match row x mask minEnd r with
      | .error e => some (.error e)
      | .ok none => rowsAt umax x mask minEnd (r + 1) m d k
      | .ok (some c) => rowsAt umax x mask minEnd (r + 1) m (min d c) (k + 1)

/-- When the ring offset after the last row is at most `umax`, no row overflows and `rowsAt` is
    `rows` of `Spec/OracleFeedDepth.lean` over the same rows. -/
theorem rowsAt_eq_rows (umax : Nat) (x : List Nat) (mask minEnd : Nat) :
    ∀ (m r d k : Nat), ringAt (r + m) ≤ umax →
      rowsAt umax x mask minEnd r m d k = some (rows x mask minEnd (List.range' r m) d k)
  | 0, _, _, _, _ => rfl
  | m + 1, r, d, k, h => by
    have h1 : ¬ umax < ringAt r + RING_LEN := by
      simp only [ringAt, ROWS, ROW_LEN, RING_AT, RING_LEN] at h ⊢; omega
    have h2 : ringAt (r + 1 + m) ≤ umax := by
      simp only [ringAt, ROWS, ROW_LEN, RING_AT] at h ⊢; omega
    simp only [rowsAt, h1, ↓reduceIte, List.range'_succ, rows]
    cases row x mask minEnd r with
    | error e => rfl
    | ok o =>
      cases o with
      | none => exact rowsAt_eq_rows umax x mask minEnd m (r + 1) d k h2
      | some c => exact rowsAt_eq_rows umax x mask minEnd m (r + 1) (min d c) (k + 1) h2

/-- No row: the depth and the count as given. -/
theorem rowsAt_zero (umax : Nat) (x : List Nat) (mask minEnd r d k : Nat) :
    rowsAt umax x mask minEnd r 0 d k = some (.ok (d, k)) := rfl

/-- Evaluated instance: one row of an empty account, with room in `usize`, is refused with
    `InvalidAccountData`. -/
theorem rowsAt_witness : rowsAt 3000 [] 0 0 0 1 5 0 = some (.error INVALID_ACCOUNT_DATA) := rfl

/-- Evaluated instance: a ring end above the usize maximum panics. -/
theorem rowsAt_overflow : rowsAt 2501 [] 0 0 0 1 5 0 = none := rfl

/-- Negative control: that panic is not an answer. -/
theorem rowsAt_rejects : rowsAt 2501 [] 0 0 0 1 5 0 ≠ some (.ok (5, 0)) := by
  rw [rowsAt_overflow]; exact fun h => by cases h

end RealSpec.FeedDepthRows
