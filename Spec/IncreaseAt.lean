/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.IncreaseM
import Mathlib.Tactic.SplitIfs

/-!
# Hand specification of `increase_entry_price` and `candidate_increase_position_at`

`increase_entry_price` (accounting/position.rs:266) and `candidate_increase_position_at`
(accounting/position.rs:305) on the program's release tree 5b65de6c (engine tree 35112c97). They
replace `candidate_increase_position` of `Spec/IncreaseM.lean`: the increase now takes a merged
entry price, written as given when it is not 0, and computed by `increase_entry_price` when it is
0. Integers, no extracted code. `increaseAt_zero`: with a merged entry price of 0 the increase is
`RealSpec.IncreaseM.increase`. `increaseAt_given`: with a merged entry price that is not 0, an
increase that `increase` accepts is accepted with the same candidate at that entry price.

A hand-written model: `Interface.IncreaseAt` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.IncreaseAt
open RealSpec.PositionShape RealSpec.IncreaseM
open RealSpec.DecreaseM (INVALID_ARGUMENT I128_MAX inI128)

/-- `increase_entry_price` on the old absolute size `old`, the entry price `entry`, the absolute
    added size `dn`, the new absolute size `next`, the execution price `price` and the side `buy`:
    `next · entry · price` over `old · price + dn · entry`, rounded up for a buy and down otherwise.
    Refused with `Overflow` when `next · entry` leaves `u128`, `next · entry · price` leaves `U256`,
    `old · price`, `dn · entry` or their sum leaves `u128`, for a zero denominator and for a
    quotient from `2^64` on; with `InvalidOraclePrice` for a quotient of 0. -/
def entryPrice (old entry dn next price : Nat) (buy : Bool) : Except Nat Nat :=
  if 2 ^ 128 ≤ next * entry then .error OVERFLOW
  else if 2 ^ 256 ≤ next * entry * price then .error OVERFLOW
  else if 2 ^ 128 ≤ old * price then .error OVERFLOW
  else if 2 ^ 128 ≤ dn * entry then .error OVERFLOW
  else if 2 ^ 128 ≤ old * price + dn * entry then .error OVERFLOW
  else if old * price + dn * entry = 0 then .error OVERFLOW
  else if 2 ^ 64 ≤ entryAfter buy (next * entry * price) (old * price + dn * entry) then
    .error OVERFLOW
  else if entryAfter buy (next * entry * price) (old * price + dn * entry) = 0 then
    .error INVALID_PRICE
  else .ok (entryAfter buy (next * entry * price) (old * price + dn * entry))

/-- The entry price of the increase at the merged entry price `merged`: `merged` when it is not 0,
    otherwise `entryPrice` of the absolute size, the entry price, the absolute `delta`, the new
    absolute size and the side of `delta`. -/
def entryAt (p : RealSpec.IncreaseM.Pos) (delta : Int) (price merged : Nat) : Except Nat Nat :=
  if merged = 0 then
    entryPrice p.size.natAbs p.entryPrice delta.natAbs (p.size + delta).natAbs price (side delta)
  else .ok merged

/-- The end of the increase at the entry price `e`: the allocated atoms grow by `added` and the
    revision by 1, refused with `Overflow` from `2^64` on; the candidate's written fields. -/
def finish (p : RealSpec.IncreaseM.Pos) (delta index : Int) (added e : Nat) : Except Nat Next :=
  if 2 ^ 64 ≤ p.allocated + added then .error OVERFLOW
  else if 2 ^ 64 ≤ p.revision + 1 then .error OVERFLOW
  else .ok ⟨p.size + delta, e, (p.size + delta).natAbs,
    Int.ediv (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) (p.size + delta),
    Int.emod (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) (p.size + delta),
    p.allocated + added, p.revision + 1⟩

/-- `candidate_increase_position_at` on a position `p`, a signed size `delta` (quote e6) at the
    execution price `price`, the cumulative funding index `index`, the added atoms `added` and the
    merged entry price `merged`: the checks, the new size and the funding basis of
    `RealSpec.IncreaseM.increase`, in its order; then the entry price `entryAt` (with the refusals
    of `entryPrice` when `merged` is 0); then `finish`. The position is then encoded, and an error
    of the encoder is returned as it is (stated in `Interface/IncreaseAt.lean`). -/
def increaseAt (p : RealSpec.IncreaseM.Pos) (delta : Int) (price : Nat) (index : Int)
    (added merged : Nat) : Except Nat Next :=
  match shape p.toPos with
  | .error c => .error c
  | .ok () =>
    if delta = 0 ∨ delta = I64_MIN ∨ price = 0 ∨ side p.size ≠ side delta then
      .error INVALID_ARGUMENT
    else if !inI64 (p.size + delta) then .error OVERFLOW
    else if !inI128 (p.size * p.fundingCheckpoint) then .error OVERFLOW
    else if !inI128 (delta * index) then .error OVERFLOW
    else if !inI128 (p.size * p.fundingCheckpoint + delta * index) then .error OVERFLOW
    else if !inI128 (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) then
      .error OVERFLOW
    else if p.size + delta = 0 ∨
        (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder = I128_MIN ∧
          p.size + delta = -1) then .error OVERFLOW
    else if !inU64 (Int.emod (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder)
        (p.size + delta)) then .error OVERFLOW
    else (entryAt p delta price merged).bind (finish p delta index added)

/-- The entry price followed by `k`: the refusals of `entryPrice` in its order, then `k` on the
    rounded quotient. -/
theorem entryPrice_bind {β : Type} (old entry dn next price : Nat) (buy : Bool)
    (k : Nat → Except Nat β) :
    (entryPrice old entry dn next price buy).bind k =
      if 2 ^ 128 ≤ next * entry then .error OVERFLOW
      else if 2 ^ 256 ≤ next * entry * price then .error OVERFLOW
      else if 2 ^ 128 ≤ old * price then .error OVERFLOW
      else if 2 ^ 128 ≤ dn * entry then .error OVERFLOW
      else if 2 ^ 128 ≤ old * price + dn * entry then .error OVERFLOW
      else if old * price + dn * entry = 0 then .error OVERFLOW
      else if 2 ^ 64 ≤ entryAfter buy (next * entry * price) (old * price + dn * entry) then
        .error OVERFLOW
      else if entryAfter buy (next * entry * price) (old * price + dn * entry) = 0 then
        .error INVALID_PRICE
      else k (entryAfter buy (next * entry * price) (old * price + dn * entry)) := by
  unfold entryPrice
  split_ifs <;> rfl

/-- `bind` after an accepted value. -/
theorem except_ok_bind {α β : Type} (a : α) (f : α → Except Nat β) :
    (Except.ok a : Except Nat α).bind f = f a := rfl

/-- With a merged entry price of 0, the increase is `RealSpec.IncreaseM.increase`, on every
    input: the specification of the former `candidate_increase_position`. -/
theorem increaseAt_zero (p : RealSpec.IncreaseM.Pos) (delta : Int) (price : Nat) (index : Int)
    (added : Nat) :
    increaseAt p delta price index added 0 = increase p delta price index added := by
  unfold increaseAt increase entryAt
  rw [if_pos rfl]
  cases shape p.toPos with
  | error c => rfl
  | ok u =>
    cases u
    dsimp only
    rw [entryPrice_bind]
    rfl

/-- An accepted entry price is the rounded quotient, from 1 to `2^64 - 1`. -/
theorem entryPrice_ok {old entry dn next price : Nat} {buy : Bool} {e : Nat}
    (h : entryPrice old entry dn next price buy = .ok e) :
    e = entryAfter buy (next * entry * price) (old * price + dn * entry) ∧ 0 < e ∧ e < 2 ^ 64 := by
  unfold entryPrice at h
  split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8
  cases h
  exact ⟨rfl, Nat.pos_of_ne_zero h8, Nat.lt_of_not_le h7⟩

/-- With a merged entry price that is not 0, an accepted increase writes that entry price, and the
    size, notional, funding checkpoint and remainder, allocated atoms and revision of
    `RealSpec.IncreaseM.increase`. -/
theorem increaseAt_given_fields {p : RealSpec.IncreaseM.Pos} {delta : Int} {price : Nat}
    {index : Int} {added merged : Nat} {n : Next} (hm : merged ≠ 0)
    (h : increaseAt p delta price index added merged = .ok n) :
    n = ⟨p.size + delta, merged, (p.size + delta).natAbs,
      Int.ediv (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) (p.size + delta),
      Int.emod (p.size * p.fundingCheckpoint + delta * index + p.fundingRemainder) (p.size + delta),
      p.allocated + added, p.revision + 1⟩ := by
  unfold increaseAt entryAt at h
  rw [if_neg hm] at h
  cases hs : shape p.toPos with
  | error c => rw [hs] at h; cases h
  | ok u =>
    cases u
    rw [hs] at h
    dsimp only at h
    rw [except_ok_bind] at h
    unfold finish at h
    split_ifs at h
    cases h
    rfl

/-- `finish` writes the entry price it is given and nothing else depends on it. -/
theorem finish_entry {p : RealSpec.IncreaseM.Pos} {delta index : Int} {added e e' : Nat} {n : Next}
    (h : finish p delta index added e = .ok n) :
    finish p delta index added e' = .ok { n with entryPrice := e' } := by
  unfold finish at h ⊢
  split_ifs at h ⊢
  cases h
  rfl

/-- An accepted `bind` comes from an accepted value. -/
theorem except_bind_eq_ok {α β : Type} {x : Except Nat α} {f : α → Except Nat β} {b : β}
    (h : x.bind f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error c => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- With a merged entry price that is not 0, an increase that `RealSpec.IncreaseM.increase`
    accepts with the candidate `n` is accepted with the same candidate at that entry price. -/
theorem increaseAt_given {p : RealSpec.IncreaseM.Pos} {delta : Int} {price : Nat} {index : Int}
    {added merged : Nat} {n : Next} (hm : merged ≠ 0)
    (h : increase p delta price index added = .ok n) :
    increaseAt p delta price index added merged = .ok { n with entryPrice := merged } := by
  rw [← increaseAt_zero] at h
  unfold increaseAt at h ⊢
  cases hs : shape p.toPos with
  | error c => rw [hs] at h; cases h
  | ok u =>
    cases u
    rw [hs] at h
    dsimp only at h ⊢
    generalize hk1 : (entryAt p delta price 0).bind (finish p delta index added) = k1 at h
    generalize hk2 : (entryAt p delta price merged).bind (finish p delta index added) = k2
    split_ifs at h ⊢
    subst h
    subst hk2
    obtain ⟨e, -, he⟩ := except_bind_eq_ok hk1
    unfold entryAt
    rw [if_neg hm, except_ok_bind]
    exact finish_entry he

end RealSpec.IncreaseAt
