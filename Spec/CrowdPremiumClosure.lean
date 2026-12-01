/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.CrowdPremium
public import Spec.IncreaseAt
@[expose] public section

/-!
# The closure that the program passes to `crowd_premium_quote_e6`

A hand-written model of the program's closure `own_after`, the last argument that the wrapper's
`open_crowd_premium` (`programs/colada-wrapper/src/instructions/collateral_vnext.rs:3385-3430`,
program commit 5b65de6c) passes to the engine's `crowd_premium_quote_e6`
(`programs/engine/src/accounting/solvency.rs:953`). The wrapper is not translated: this model is
read from its source text. The closure maps the base of the trade's own side before the trade to
the base the trade books:

* a fresh Open adds `floor(notional × 2^64 / point)`;
* an Increase removes the source position's `floor(size × 2^64 / entry)` and adds
  `floor(next × 2^64 / merged)`, where `next = size + notional` and `merged` is the answer of
  `increase_entry_price` (`programs/engine/src/accounting/position.rs:266`).

The two engine functions the closure calls are read through their specifications, imported and
not restated: `q64_ratio_floor` as `Spec.CrowdPremium.q64RatioFloor` and `increase_entry_price` as
`RealSpec.IncreaseAt.entryPrice`. For an Increase the closure reads two fields of the position
account, `read_i64` at byte 160 (the signed size) and `read_u64` at byte 168 (the entry price);
they are given here as `read`, `none` when the account cannot be borrowed or holds fewer than 176
bytes. The wrapper's `map.position.unwrap()` is taken to succeed. Errors are codes: a
`ColadaError` by its number, `EngineError::InvalidAccountData` as `2^32 + 2`.

The closure also assigns the merged entry price to the wrapper's variable `merged_entry`, which
starts at 0; `mergedAfter` is the value it assigns. This file does not establish that the wrapper
passes this closure: that is read from the wrapper's source.
-/

namespace Spec.CrowdPremiumClosure
open Spec.CrowdPremium
open RealSpec.IncreaseAt (entryPrice)
open RealSpec.IncreaseM (entryAfter INVALID_PRICE)
open RealSpec.PositionShape (OVERFLOW UNDERFLOW INVALID_DATA)

/-- What the closure captures besides the base it is called on: whether the trade is an
    Increase, its side (`buy`), its notional and the Mimir point; for an Increase, the signed
    size and the entry price read from the position account (`none`: the account cannot be
    borrowed or read). -/
structure In where
  /-- The trade is an Increase of an open position (else a fresh Open). -/
  increase : Bool
  /-- The trade buys. -/
  buy : Bool
  /-- `signed_delta_quote_e6.unsigned_abs()`. -/
  notional : Nat
  /-- The Mimir point the trade executes at. -/
  point : Nat
  /-- The position account's signed size (byte 160) and entry price (byte 168). -/
  read : Option (Int × Nat)

/-- The closure on the own side's base `own`, in the order of the wrapper's code.
    Fresh Open: `InvalidOraclePrice` (29) for a point of 0 (`q64_ratio_floor` answers none), else
    `own + floor(notional × 2^64 / point)`, `Overflow` (12) from `2^128` on.
    Increase: `InvalidAccountData` when the account cannot be read; `size` the absolute value of
    the signed size read; `Overflow` when `size + notional` leaves `u64`; the refusal of
    `increase_entry_price(size, entry, notional, next, point, buy)` with its code; then
    `InvalidAccountData` for an entry of 0 (`q64_ratio_floor` answers none); `Underflow` (13) when
    the source position's base `floor(size × 2^64 / entry)` exceeds `own`; `InvalidOraclePrice`
    for a merged entry of 0; else `own − floor(size × 2^64 / entry) + floor(next × 2^64 /
    merged)`, `Overflow` from `2^128` on. -/
def ownAfter (c : In) (own : Nat) : Except Nat Nat :=
  if c.increase then
    match c.read with
    | none => .error INVALID_DATA
    | some (sz, entry) =>
      if 2 ^ 64 ≤ sz.natAbs + c.notional then .error OVERFLOW
      else
        match entryPrice sz.natAbs entry c.notional (sz.natAbs + c.notional) c.point c.buy with
        | .error e => .error e
        | .ok merged =>
          match q64RatioFloor sz.natAbs entry with
          | none => .error INVALID_DATA
          | some sb =>
            if own < sb then .error UNDERFLOW
            else
              match q64RatioFloor (sz.natAbs + c.notional) merged with
              | none => .error INVALID_PRICE
              | some nb =>
                if 2 ^ 128 ≤ own - sb + nb then .error OVERFLOW else .ok (own - sb + nb)
  else
    match q64RatioFloor c.notional c.point with
    | none => .error INVALID_PRICE
    | some nb => if 2 ^ 128 ≤ own + nb then .error OVERFLOW else .ok (own + nb)

/-- The value the closure assigns to the wrapper's `merged_entry` (which starts at 0): for an
    Increase whose account reads, whose `size + notional` fits `u64` and whose entry price
    `increase_entry_price` accepts, that entry price; 0 otherwise. -/
def mergedAfter (c : In) : Nat :=
  if c.increase then
    match c.read with
    | none => 0
    | some (sz, entry) =>
      if 2 ^ 64 ≤ sz.natAbs + c.notional then 0
      else
        match entryPrice sz.natAbs entry c.notional (sz.natAbs + c.notional) c.point c.buy with
        | .error _ => 0
        | .ok merged => merged
  else 0

/-- SPEC-FINAL §1.1 `own1` of a fresh Open: the own side's base plus `floor(n × 2^64 / p)`, the
    base of a position of notional `n` booked at the point `p`. -/
def own1Open (own n p : Nat) : Nat := own + n * 2 ^ 64 / p

/-- SPEC-FINAL §1.1 `own1` of an Increase of a position of absolute size `e` entered at `entry`
    by `n`, merged at `merged`: the own side's base minus `floor(e × 2^64 / entry)` plus
    `floor((e + n) × 2^64 / merged)`. -/
def own1Increase (own e entry n merged : Nat) : Nat :=
  own - e * 2 ^ 64 / entry + (e + n) * 2 ^ 64 / merged

/-! ## The closure's answers -/

/-- A fresh Open: refused with 29 at a point of 0, with 12 from `2^128` on, else `own1Open`. -/
theorem ownAfter_open (c : In) (hc : c.increase = false) (own : Nat) :
    ownAfter c own =
      if c.point = 0 then .error INVALID_PRICE
      else if 2 ^ 128 ≤ own1Open own c.notional c.point then .error OVERFLOW
      else .ok (own1Open own c.notional c.point) := by
  unfold ownAfter own1Open q64RatioFloor
  by_cases hp : c.point = 0
  · simp only [hc, hp, Bool.false_eq_true, ↓reduceIte]
  · simp only [hc, hp, Bool.false_eq_true, ↓reduceIte]

/-- `floor` or `ceil` of `0 / den` is 0. -/
theorem entryAfter_zero (up : Bool) (den : Nat) : entryAfter up 0 den = 0 := by
  unfold entryAfter
  cases up
  · simp
  · simp only [Nat.zero_add, ↓reduceIte]
    rcases Nat.eq_zero_or_pos den with h | h
    · subst h; rfl
    · exact Nat.div_eq_of_lt (by omega)

/-- An entry price `entryPrice` accepts is at least 1, and so is the entry it is computed from. -/
theorem entryPrice_ok_pos {old entry dn next price merged : Nat} {buy : Bool}
    (h : entryPrice old entry dn next price buy = .ok merged) : 0 < merged ∧ entry ≠ 0 := by
  obtain ⟨he, hpos, -⟩ := RealSpec.IncreaseAt.entryPrice_ok h
  refine ⟨hpos, fun h0 => ?_⟩
  subst h0
  rw [he, Nat.mul_zero, Nat.zero_mul, entryAfter_zero] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- An Increase, with every refusal in the code's order; the two `none` answers of
    `q64_ratio_floor` cannot occur after `increase_entry_price` accepts (it refuses an entry of 0
    and never answers 0). -/
theorem ownAfter_increase (c : In) (hc : c.increase = true) (own : Nat) :
    ownAfter c own =
      match c.read with
      | none => .error INVALID_DATA
      | some (sz, entry) =>
        if 2 ^ 64 ≤ sz.natAbs + c.notional then .error OVERFLOW
        else
          match entryPrice sz.natAbs entry c.notional (sz.natAbs + c.notional) c.point c.buy with
          | .error e => .error e
          | .ok merged =>
            if own < sz.natAbs * 2 ^ 64 / entry then .error UNDERFLOW
            else if 2 ^ 128 ≤ own1Increase own sz.natAbs entry c.notional merged then
              .error OVERFLOW
            else .ok (own1Increase own sz.natAbs entry c.notional merged) := by
  unfold ownAfter
  rw [ite_eq_left hc]
  cases hr : c.read with
  | none => rfl
  | some r =>
    obtain ⟨sz, entry⟩ := r
    dsimp only
    by_cases h1 : 2 ^ 64 ≤ sz.natAbs + c.notional
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      cases he : entryPrice sz.natAbs entry c.notional (sz.natAbs + c.notional) c.point c.buy with
      | error e => rfl
      | ok merged =>
        obtain ⟨hm, hent⟩ := entryPrice_ok_pos he
        have hm' : merged ≠ 0 := Nat.pos_iff_ne_zero.mp hm
        simp only [q64RatioFloor, hent, hm', own1Increase, ↓reduceIte]
        rfl

/-- What a fresh Open's closure answers is `own1Open`, at a point that is not 0. -/
theorem ownAfter_open_ok {c : In} (hc : c.increase = false) {own oa : Nat}
    (h : ownAfter c own = .ok oa) : oa = own1Open own c.notional c.point ∧ c.point ≠ 0 ∧
      oa < 2 ^ 128 := by
  rw [ownAfter_open c hc] at h
  by_cases hp : c.point = 0
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h
    by_cases ho : 2 ^ 128 ≤ own1Open own c.notional c.point
    · rw [ite_eq_left ho] at h; cases h
    · rw [ite_eq_right ho] at h
      cases h
      exact ⟨rfl, hp, by omega⟩

/-- What an Increase's closure answers is `own1Increase` at the entry price `merged` that
    `increase_entry_price` returns on the source position's absolute size and entry price, the
    notional, `size + notional`, the point and the side; that entry price is the value the
    closure assigns to `merged_entry`, and the source position's base is at most the own side's
    base. -/
theorem ownAfter_increase_ok {c : In} (hc : c.increase = true) {own oa : Nat}
    (h : ownAfter c own = .ok oa) :
    ∃ sz entry merged, c.read = some (sz, entry) ∧
      entryPrice sz.natAbs entry c.notional (sz.natAbs + c.notional) c.point c.buy = .ok merged ∧
      mergedAfter c = merged ∧ sz.natAbs + c.notional < 2 ^ 64 ∧ entry ≠ 0 ∧ 0 < merged ∧
      sz.natAbs * 2 ^ 64 / entry ≤ own ∧
      oa = own1Increase own sz.natAbs entry c.notional merged ∧ oa < 2 ^ 128 := by
  rw [ownAfter_increase c hc] at h
  cases hr : c.read with
  | none => rw [hr] at h; cases h
  | some r =>
    obtain ⟨sz, entry⟩ := r
    rw [hr] at h
    dsimp only at h
    by_cases h1 : 2 ^ 64 ≤ sz.natAbs + c.notional
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h
      cases he : entryPrice sz.natAbs entry c.notional (sz.natAbs + c.notional) c.point c.buy with
      | error e => rw [he] at h; cases h
      | ok merged =>
        rw [he] at h
        dsimp only at h
        obtain ⟨hm, hent⟩ := entryPrice_ok_pos he
        have hma : mergedAfter c = merged := by
          unfold mergedAfter
          rw [ite_eq_left hc, hr]
          dsimp only
          rw [ite_eq_right h1, he]
        by_cases h2 : own < sz.natAbs * 2 ^ 64 / entry
        · rw [ite_eq_left h2] at h; cases h
        · rw [ite_eq_right h2] at h
          by_cases h3 : 2 ^ 128 ≤ own1Increase own sz.natAbs entry c.notional merged
          · rw [ite_eq_left h3] at h; cases h
          · rw [ite_eq_right h3] at h
            cases h
            exact ⟨sz, entry, merged, rfl, he, hma, by omega, hent, hm, by omega, rfl, by omega⟩

/-- The closure's refusals, exactly: a fresh Open with 29 or 12; an Increase with `2^32 + 2`,
    12, a refusal of `increase_entry_price` (12 or 29), 13 or 12. -/
theorem ownAfter_error {c : In} {own e : Nat} (h : ownAfter c own = .error e) :
    (c.increase = false ∧ ((c.point = 0 ∧ e = INVALID_PRICE) ∨
      (c.point ≠ 0 ∧ 2 ^ 128 ≤ own1Open own c.notional c.point ∧ e = OVERFLOW))) ∨
    (c.increase = true ∧ ((c.read = none ∧ e = INVALID_DATA) ∨
      ∃ sz entry, c.read = some (sz, entry) ∧
        ((2 ^ 64 ≤ sz.natAbs + c.notional ∧ e = OVERFLOW) ∨
         (sz.natAbs + c.notional < 2 ^ 64 ∧
          (entryPrice sz.natAbs entry c.notional (sz.natAbs + c.notional) c.point c.buy =
              .error e ∨
           ∃ merged, entryPrice sz.natAbs entry c.notional (sz.natAbs + c.notional) c.point
              c.buy = .ok merged ∧
             ((own < sz.natAbs * 2 ^ 64 / entry ∧ e = UNDERFLOW) ∨
              (sz.natAbs * 2 ^ 64 / entry ≤ own ∧
                2 ^ 128 ≤ own1Increase own sz.natAbs entry c.notional merged ∧
                e = OVERFLOW))))))) := by
  cases hc : c.increase with
  | false =>
    left
    refine ⟨rfl, ?_⟩
    rw [ownAfter_open c hc] at h
    by_cases hp : c.point = 0
    · rw [ite_eq_left hp] at h; cases h; exact Or.inl ⟨hp, rfl⟩
    · rw [ite_eq_right hp] at h
      by_cases ho : 2 ^ 128 ≤ own1Open own c.notional c.point
      · rw [ite_eq_left ho] at h; cases h; exact Or.inr ⟨hp, ho, rfl⟩
      · rw [ite_eq_right ho] at h; cases h
  | true =>
    right
    refine ⟨rfl, ?_⟩
    rw [ownAfter_increase c hc] at h
    cases hr : c.read with
    | none => rw [hr] at h; cases h; exact Or.inl ⟨rfl, rfl⟩
    | some r =>
      obtain ⟨sz, entry⟩ := r
      rw [hr] at h
      dsimp only at h
      refine Or.inr ⟨sz, entry, rfl, ?_⟩
      by_cases h1 : 2 ^ 64 ≤ sz.natAbs + c.notional
      · rw [ite_eq_left h1] at h; cases h; exact Or.inl ⟨h1, rfl⟩
      · rw [ite_eq_right h1] at h
        refine Or.inr ⟨by omega, ?_⟩
        cases he : entryPrice sz.natAbs entry c.notional (sz.natAbs + c.notional) c.point
            c.buy with
        | error e' => rw [he] at h; cases h; exact Or.inl rfl
        | ok merged =>
          rw [he] at h
          dsimp only at h
          refine Or.inr ⟨merged, rfl, ?_⟩
          by_cases h2 : own < sz.natAbs * 2 ^ 64 / entry
          · rw [ite_eq_left h2] at h; cases h; exact Or.inl ⟨h2, rfl⟩
          · rw [ite_eq_right h2] at h
            by_cases h3 : 2 ^ 128 ≤ own1Increase own sz.natAbs entry c.notional merged
            · rw [ite_eq_left h3] at h; cases h; exact Or.inr ⟨by omega, h3, rfl⟩
            · rw [ite_eq_right h3] at h; cases h

/-! ## Concrete inputs -/

/-- A fresh Open of notional 100 at the point `2^32`. -/
def openExample : In := ⟨false, true, 100, 2 ^ 32, none⟩

/-- An Increase by 100 of a long position of size 100 entered at `2^32`, at the point `2^32`. -/
def increaseExample : In := ⟨true, true, 100, 2 ^ 32, some (100, 2 ^ 32)⟩

/-- An answer whose `toOption` is `some v` is `.ok v`. -/
theorem eq_ok_of_toOption {x : Except Nat Nat} {v : Nat} (h : x.toOption = some v) :
    x = .ok v := by
  cases x with
  | error e => cases h
  | ok w => cases h; rfl

/-- On `openExample`, from a base of 0, the closure answers `floor(100 × 2^64 / 2^32)`. -/
theorem ownAfter_openExample : ownAfter openExample 0 = .ok (100 * 2 ^ 32) :=
  eq_ok_of_toOption (by decide +kernel)

/-- On `openExample` the closure does not answer the base unchanged. -/
theorem ownAfter_openExample_ne : ownAfter openExample 0 ≠ .ok 0 := by
  rw [ownAfter_openExample]
  intro h
  exact absurd (Except.ok.inj h) (by decide)

/-- On `increaseExample`, from the source position's own base `100 × 2^32`, the closure answers
    the base of a position of size 200 at the merged entry price `2^32`, and assigns that entry
    price to `merged_entry`. -/
theorem ownAfter_increaseExample :
    ownAfter increaseExample (100 * 2 ^ 32) = .ok (200 * 2 ^ 32) ∧
      mergedAfter increaseExample = 2 ^ 32 :=
  ⟨eq_ok_of_toOption (by decide +kernel), by decide +kernel⟩

/-- On `increaseExample` the closure does not answer the base with the source position's base
    still counted. -/
theorem ownAfter_increaseExample_ne :
    ownAfter increaseExample (100 * 2 ^ 32) ≠ .ok (300 * 2 ^ 32) := by
  rw [ownAfter_increaseExample.1]
  intro h
  exact absurd (Except.ok.inj h) (by decide)

/-- The hypotheses of `ownAfter_open_ok` hold on `openExample`: a fresh Open whose closure
    answers. -/
theorem ownAfter_open_ok_witness :
    openExample.increase = false ∧ ∃ oa, ownAfter openExample 0 = .ok oa :=
  ⟨rfl, _, ownAfter_openExample⟩

/-- The hypotheses of `ownAfter_increase_ok` hold on `increaseExample`: an Increase whose
    closure answers. -/
theorem ownAfter_increase_ok_witness :
    increaseExample.increase = true ∧ ∃ oa, ownAfter increaseExample (100 * 2 ^ 32) = .ok oa :=
  ⟨rfl, _, ownAfter_increaseExample.1⟩

end Spec.CrowdPremiumClosure
