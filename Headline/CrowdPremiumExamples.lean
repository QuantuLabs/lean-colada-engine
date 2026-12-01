/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Headline.CrowdPremiumChain

/-!
# Concrete inputs of the crowd premium with the program's closure

Two markets and two trades, evaluated: the hypotheses of `premium_open_booked`,
`premium_increase_booked`, `ownAfter_certified_bound`, `early_sound_certified`,
`premium_open_chain` and `premium_increase_chain` hold on them, the premium with the closure of
`Spec.CrowdPremiumClosure` is computed, a wrong value is refused, and the live liability candidate
after the trade carries the booked base. Evaluation of
the specifications only (`decide +kernel`); this file does not establish anything about the
extraction.
-/

@[expose] public section

namespace Headline.CrowdPremiumExamples
open Spec.CrowdPremium Spec.CrowdPremiumClosure Headline.CrowdPremium Headline.CrowdPremiumBooked
open Headline.CrowdPremiumChain
open RealSpec.LiveLiability (openLive resize)
open RealSpec.IncreaseAt (entryPrice)
open RealSpec.IncreaseM (entryAfter INVALID_PRICE)
open RealSpec.PositionShape (OVERFLOW UNDERFLOW INVALID_DATA)

/-! ## Concrete inputs -/

/-- An answer whose `toOption` is `some v` is `.ok v`. -/
theorem eq_ok_of_toOption' {α : Type} {x : Except Nat α} {v : α} (h : x.toOption = some v) :
    x = .ok v := by
  cases x with
  | error e => cases h
  | ok w => cases h; rfl

/-- A market with a side block, no secure reference, no backing and no position. -/
def emptyMarket : Solv := ⟨false, some ⟨0, 0⟩, false, 0, 0⟩

/-- A market whose longs hold the base `100 × 2^32` of the position of `increaseExample`. -/
def longMarket : Solv := ⟨false, some ⟨100 * 2 ^ 32, 0⟩, false, 100 * 2 ^ 32, 0⟩

/-- The hypotheses of `premium_open_booked` hold for `openExample` on `emptyMarket` (field 500,
    the wrapper's flag). -/
theorem premium_open_booked_witness :
    ¬ Exempt emptyMarket 500 ∧ (topAt emptyMarket true 100 (2 ^ 32) 0 500 true).early = none := by
  refine ⟨fun h => ?_, by decide +kernel⟩
  rcases h with h | h | ⟨h, -⟩
  · exact absurd h (by decide)
  · cases h
  · cases h

/-- On `emptyMarket`, the Open of `openExample` books the base `100 × 2^32`, its excess grows from
    0 to 100 at the width 2, and it pays `floor(100² / 2) = 5,000`. -/
theorem premium_openExample :
    premium emptyMarket true 100 (2 ^ 32) 0 500 true (ownAfter openExample) =
      .ok (5000, 100 * 2 ^ 32) :=
  eq_ok_of_toOption' (by decide +kernel)

/-- On `emptyMarket`, the Open of `openExample` does not pay 0. -/
theorem premium_openExample_ne :
    premium emptyMarket true 100 (2 ^ 32) 0 500 true (ownAfter openExample) ≠
      .ok (0, 100 * 2 ^ 32) := by
  rw [premium_openExample]
  intro h
  exact absurd (congrArg Prod.fst (Except.ok.inj h)) (by decide)

/-- The hypotheses of `premium_increase_booked` hold for `increaseExample` on `longMarket`. -/
theorem premium_increase_booked_witness :
    ¬ Exempt longMarket 500 ∧
      (topAt longMarket true 100 (2 ^ 32) 0 500 true).early = none := by
  refine ⟨fun h => ?_, by decide +kernel⟩
  rcases h with h | h | ⟨h, -⟩
  · exact absurd h (by decide)
  · cases h
  · cases h

/-- On `longMarket`, the Increase of `increaseExample` books the base `200 × 2^32` (the source
    position's base removed, the merged position's added); the excess grows from 100 to 200 and
    the premium is `floor(200² / 2) − floor(100² / 2) = 15,000`. -/
theorem premium_increaseExample :
    premium longMarket true 100 (2 ^ 32) 0 500 true (ownAfter increaseExample) =
      .ok (15000, 200 * 2 ^ 32) :=
  eq_ok_of_toOption' (by decide +kernel)

/-- On `longMarket`, the Increase of `increaseExample` is not priced with the source position's
    base still counted (`300 × 2^32`, a premium of 40,000). -/
theorem premium_increaseExample_ne :
    premium longMarket true 100 (2 ^ 32) 0 500 true (ownAfter increaseExample) ≠
      .ok (40000, 300 * 2 ^ 32) := by
  rw [premium_increaseExample]
  intro h
  exact absurd (congrArg Prod.fst (Except.ok.inj h)) (by decide)

/-- The hypotheses of `ownAfter_certified_bound` hold for `increaseExample`: an Increase of a
    buy at a point below `2^64` whose closure answers. -/
theorem ownAfter_certified_bound_witness :
    (!increaseExample.increase || increaseExample.buy) = true ∧ increaseExample.point < 2 ^ 64 ∧
      ∃ oa, ownAfter increaseExample (100 * 2 ^ 32) = .ok oa :=
  ⟨rfl, by decide, _, ownAfter_increaseExample.1⟩

/-- An early return on an empty market: a backing of 1,000,000, a field of 500 bps, the shipped
    constants, the fresh Open of `openExample` with the flag the wrapper passes for it. -/
def earlyAt : AtIn := topAt emptyMarket true 100 (2 ^ 32) 1000000 500 true

/-- The hypotheses of `early_certified` and `early_sound_certified` hold together on `earlyAt`
    and `openExample`: the flag is the wrapper's, the call returns early, and the closure
    answers. -/
theorem early_sound_certified_witness :
    earlyAt.certified = (!openExample.increase || openExample.buy) ∧
      earlyAt.notional = openExample.notional ∧ earlyAt.point = openExample.point ∧
      openExample.point < 2 ^ 64 ∧ earlyAt.fieldBps < 10000 ∧ earlyAt.early = some (0, 0) ∧
      ownAfter openExample earlyAt.own = .ok (100 * 2 ^ 32) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, eq_ok_of_toOption' (by decide +kernel)⟩

/-! ## The side block after the trade -/

/-- An empty live book as the premium reads it: no secure reference, no side block, empty and
    live, no base. -/
def emptyBook : Solv := ⟨false, none, true, 0, 0⟩

/-- The same book as the live liability candidates read it: no aggregates, no side aggregates, no
    funded loss allowance, a live status. -/
def emptyAccount : RealSpec.LiveLiability.Solv := ⟨⟨0, 0, 0, 0⟩, none, none, true⟩

/-- The long position of 100 at `2^32` the Open of `openExample` writes (a fee rate of 100
    bps). -/
def longPosition : RealSpec.PositionShape.Pos := ⟨true, 100, 2 ^ 32, 100, 0, 0, 0, 0, 100⟩

/-- `longMarket` as the candidates read it: the long's base and entry notional, one obligation,
    the long's side aggregates, a live status. -/
def longAccount : RealSpec.LiveLiability.Solv :=
  ⟨⟨100 * 2 ^ 32, 100, 0, 1⟩, some ⟨100 * 2 ^ 32, 0, 2 ^ 32⟩, none, true⟩

/-- The long position after the Increase of `increaseExample`: 200 at the merged `2^32`. -/
def longPositionAfter : RealSpec.PositionShape.Pos := ⟨true, 200, 2 ^ 32, 200, 0, 0, 0, 0, 100⟩

/-- The hypotheses of `premium_open_chain` hold together on the empty live book, the Open of
    `openExample` and the position it writes; the candidate's own side's base is the booked
    `100 × 2^32`. -/
theorem premium_open_chain_witness :
    Agrees emptyBook emptyAccount ∧ ¬ Exempt emptyBook 500 ∧
      (topAt emptyBook true 100 (2 ^ 32) 0 500 true).early = none ∧
      premium emptyBook true 100 (2 ^ 32) 0 500 true
        (ownAfter ⟨false, true, 100, 2 ^ 32, none⟩) = .ok (5000, 100 * 2 ^ 32) ∧
      longPosition.size = (if true then ((100 : Nat) : Int) else -((100 : Nat) : Int)) ∧
      0 < 100 ∧ longPosition.entryPrice = 2 ^ 32 ∧
      (∀ t, emptyAccount.side = some t → t.longBase ≤ emptyAccount.agg.base) ∧
      (openLive emptyAccount true longPosition (2 ^ 32) 0 (2 ^ 64 - 1)).toOption.isSome = true ∧
      (openLive emptyAccount true longPosition (2 ^ 32) 0 (2 ^ 64 - 1)).toOption.bind
        (ownOf true) = some (100 * 2 ^ 32) := by
  refine ⟨⟨rfl, rfl, by decide⟩, fun h => ?_, by decide +kernel,
    eq_ok_of_toOption' (by decide +kernel), by decide +kernel, by decide, by decide +kernel,
    (fun t ht => by cases ht), by decide +kernel, by decide +kernel⟩
  rcases h with h | h | ⟨-, h⟩
  · exact absurd h (by decide)
  · cases h
  · cases h

/-- The hypotheses of `premium_increase_chain` hold together on `longMarket`, the Increase of
    `increaseExample`, its source position and the resized one; the candidate's own side's base
    is the booked `200 × 2^32`. -/
theorem premium_increase_chain_witness :
    Agrees longMarket longAccount ∧ ¬ Exempt longMarket 500 ∧
      (topAt longMarket true 100 (2 ^ 32) 0 500 true).early = none ∧
      premium longMarket true 100 (2 ^ 32) 0 500 true
        (ownAfter ⟨true, true, 100, 2 ^ 32, some (100, 2 ^ 32)⟩) = .ok (15000, 200 * 2 ^ 32) ∧
      entryPrice (100 : Int).natAbs (2 ^ 32) 100 ((100 : Int).natAbs + 100) (2 ^ 32) true =
        .ok (2 ^ 32) ∧
      longPosition.size = 100 ∧ longPosition.entryPrice = 2 ^ 32 ∧
      longPositionAfter.size =
        (if true then 100 + ((100 : Nat) : Int) else 100 - ((100 : Nat) : Int)) ∧
      longPositionAfter.entryPrice = 2 ^ 32 ∧ (0 < (100 : Int) ↔ true = true) ∧
      (100 : Int) ≠ 0 ∧
      (∀ t, longAccount.side = some t → t.longBase ≤ longAccount.agg.base) ∧
      (resize longAccount true longPosition longPositionAfter (2 ^ 32) 0 none).toOption.isSome =
        true ∧
      (resize longAccount true longPosition longPositionAfter (2 ^ 32) 0 none).toOption.bind
        (ownOf true) = some (200 * 2 ^ 32) := by
  refine ⟨⟨rfl, rfl, by decide⟩, fun h => ?_, by decide +kernel,
    eq_ok_of_toOption' (by decide +kernel), eq_ok_of_toOption' (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide,
    by decide, (fun t ht => by cases ht; decide), by decide +kernel, by decide +kernel⟩
  rcases h with h | h | ⟨h, -⟩
  · exact absurd h (by decide)
  · cases h
  · cases h

end Headline.CrowdPremiumExamples
