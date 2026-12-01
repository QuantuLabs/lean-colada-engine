/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.CrowdPremiumClosure
public import Headline.CrowdPremium
@[expose] public section

/-!
# The crowd premium at the base the program's closure books

Properties of `Spec.CrowdPremium.premium` (`crowd_premium_quote_e6`,
`programs/engine/src/accounting/solvency.rs:953`, program commit 5b65de6c) with the closure that
the wrapper's `open_crowd_premium` passes to it
(`programs/colada-wrapper/src/instructions/collateral_vnext.rs:3385-3430`), modelled by hand in
`Spec.CrowdPremiumClosure.ownAfter`:

* `premium_open_booked`, `premium_increase_booked`: off the exempt paths and the early returns,
  the premium is SPEC-FINAL §1's at the booked base, `own + floor(notional × 2^64 / point)` for
  a fresh Open and `own − floor(size × 2^64 / entry) + floor(next × 2^64 / merged)` for an
  Increase, `merged` the answer of `increase_entry_price`.

Statements on the specifications only; `Headline.CrowdPremiumClosure` carries them to a model.
This file does not establish that the wrapper passes this closure.
-/

namespace Headline.CrowdPremiumBooked
open Spec.CrowdPremium Spec.CrowdPremiumClosure Headline.CrowdPremium
open RealSpec.IncreaseAt (entryPrice)
open RealSpec.IncreaseM (entryAfter INVALID_PRICE)
open RealSpec.PositionShape (OVERFLOW UNDERFLOW INVALID_DATA)

/-! ## The entry point with any closure -/

/-- The exempt paths of `crowd_premium_quote_e6`: a field of 10,000 or more, a secure
    reference, or no side block outside an empty Live book. -/
def Exempt (s : Solv) (f : Nat) : Prop :=
  10000 ≤ f ∨ s.secure = true ∨ (s.side = none ∧ s.emptyLive = false)

/-- `premiumAt` reads its closure only at the own side's base. -/
theorem premiumAt_congr (i : AtIn) {g g' : Nat → Except Nat Nat} (h : g i.own = g' i.own) :
    premiumAt i g = premiumAt i g' := by
  unfold premiumAt
  rw [h]

/-- Off the exempt paths, the hypotheses of `premium_eq` hold. -/
theorem not_exempt {s : Solv} {f : Nat} (hx : ¬ Exempt s f) :
    ¬ 10000 ≤ f ∧ s.secure = false ∧ (s.side.isSome || s.emptyLive) = true := by
  refine ⟨fun h => hx (Or.inl h), ?_, ?_⟩
  · cases h : s.secure
    · rfl
    · exact absurd (Or.inr (Or.inl h)) hx
  · cases h1 : s.side with
    | some x => rfl
    | none =>
      cases h2 : s.emptyLive
      · exact absurd (Or.inr (Or.inr ⟨h1, h2⟩)) hx
      · rfl

/-- `premium` reads its closure only at the own side's base of `topAt`. -/
theorem premium_congr (s : Solv) (buy : Bool) (n p b f : Nat) (cert : Bool)
    {g g' : Nat → Except Nat Nat}
    (h : g (topAt s buy n p b f cert).own = g' (topAt s buy n p b f cert).own) :
    premium s buy n p b f cert g = premium s buy n p b f cert g' := by
  by_cases hx : Exempt s f
  · rw [premium_exempt s buy n p b f cert g hx, premium_exempt s buy n p b f cert g' hx]
  · obtain ⟨hf, hs, hside⟩ := not_exempt hx
    rw [premium_eq s buy n p b f cert g hf hs hside, premium_eq s buy n p b f cert g' hf hs hside]
    exact premiumAt_congr _ h

/-- Off the exempt paths and the early returns, `premium` is the closure's error, or `after` of
    its answer at the own side's base. -/
theorem premium_late (s : Solv) (buy : Bool) (n p b f : Nat) (cert : Bool)
    (g : Nat → Except Nat Nat) (hx : ¬ Exempt s f)
    (he : (topAt s buy n p b f cert).early = none) :
    premium s buy n p b f cert g =
      match g (topAt s buy n p b f cert).own with
      | .error e => .error e
      | .ok oa => (topAt s buy n p b f cert).after oa := by
  obtain ⟨hf, hs, hside⟩ := not_exempt hx
  rw [premium_eq s buy n p b f cert g hf hs hside, premiumAt_late _ _ he]
  rfl

/-! ## The premium at the booked base -/

/-- SPEC-FINAL §1 at the base a fresh Open books: off the exempt paths and the early returns,
    the premium with the program's closure is refused with 29 at a point of 0 and with 12 when
    the booked base reaches `2^128`; otherwise it is `after` at the booked base
    `own + floor(notional × 2^64 / point)`. -/
theorem premium_open_booked (s : Solv) (buy : Bool) (n p b f : Nat) (cert : Bool)
    (read : Option (Int × Nat)) (hx : ¬ Exempt s f)
    (he : (topAt s buy n p b f cert).early = none) :
    premium s buy n p b f cert (ownAfter ⟨false, buy, n, p, read⟩) =
      if p = 0 then .error INVALID_PRICE
      else if 2 ^ 128 ≤ own1Open (topAt s buy n p b f cert).own n p then .error OVERFLOW
      else (topAt s buy n p b f cert).after (own1Open (topAt s buy n p b f cert).own n p) := by
  rw [premium_late s buy n p b f cert _ hx he, ownAfter_open ⟨false, buy, n, p, read⟩ rfl]
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte]
  · by_cases ho : 2 ^ 128 ≤ own1Open (topAt s buy n p b f cert).own n p
    · simp only [hp, ho, ↓reduceIte]
    · simp only [hp, ho, ↓reduceIte]

/-- SPEC-FINAL §1 at the base an Increase books: off the exempt paths and the early returns,
    the premium with the program's closure, for a position of signed size `sz` entered at
    `entry`, is `after` of the closure's answer: refused with 12 when `|sz| + notional` leaves
    `u64`, with the refusal of `increase_entry_price` (12 or 29), with 13 when the source
    position's base exceeds the own side's base and with 12 when the booked base reaches
    `2^128`; otherwise `after` at the booked base
    `own − floor(|sz| × 2^64 / entry) + floor((|sz| + notional) × 2^64 / merged)`, `merged` the
    entry price `increase_entry_price` returns. -/
theorem premium_increase_booked (s : Solv) (buy : Bool) (n p b f : Nat) (cert : Bool)
    (sz : Int) (entry : Nat) (hx : ¬ Exempt s f)
    (he : (topAt s buy n p b f cert).early = none) :
    premium s buy n p b f cert (ownAfter ⟨true, buy, n, p, some (sz, entry)⟩) =
      match
        (if 2 ^ 64 ≤ sz.natAbs + n then .error OVERFLOW
        else
          match entryPrice sz.natAbs entry n (sz.natAbs + n) p buy with
          | .error e => .error e
          | .ok merged =>
            if (topAt s buy n p b f cert).own < sz.natAbs * 2 ^ 64 / entry then .error UNDERFLOW
            else if 2 ^ 128 ≤
                own1Increase (topAt s buy n p b f cert).own sz.natAbs entry n merged then
              .error OVERFLOW
            else .ok (own1Increase (topAt s buy n p b f cert).own sz.natAbs entry n merged) :
          Except Nat Nat) with
      | .error e => .error e
      | .ok oa => (topAt s buy n p b f cert).after oa := by
  rw [premium_late s buy n p b f cert _ hx he,
    ownAfter_increase ⟨true, buy, n, p, some (sz, entry)⟩ rfl]
  rfl

end Headline.CrowdPremiumBooked
