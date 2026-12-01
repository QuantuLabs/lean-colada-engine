/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CrowdPremium

/-!
# The crowd premium on every credit shift and every width divisor

`Spec.CrowdPremium.premiumAt` states `crowd_premium_quote_e6_at` (`accounting/solvency.rs:1002`
under programs/engine/src, program commit 5b65de6c) for a credit shift below 128 and a nonzero
width divisor. `premiumAtTotal` gives its outcome on every shift and every divisor. From a shift of
128 on, the function stops with an overflow where it evaluates `other >> shift`: in the zero
certificate's test, reached when `certified` and the notional is below the floor `F`, and in the
other side's count of a side in profit (`shiftStops`). With a zero divisor, it stops with a
division by zero at `u64::MAX / divisor`, where the width of the premium is computed: after the
closure's answer, a lead and an excess that grow, and an excess below 2^55 (`afterTotal`).
Elsewhere the answer is `premiumAt`'s (`premiumAtTotal_of_lt`, `premiumAtTotal_shift`). No
extracted code.
-/

@[expose] public section

namespace Spec.CrowdPremiumTotal
open Spec.CrowdPremium

/-- How `crowd_premium_quote_e6_at` stops without returning: `integerOverflow` at a shift of 128 or
    more (the overflow check of `>>`), `divisionByZero` at `u64::MAX / divisor` for a zero
    divisor. -/
inductive Stop where
  | integerOverflow
  | divisionByZero
deriving DecidableEq

/-- The function evaluates `other >> shift` with a shift of 128 or more: in the zero certificate's
    test (`certified` and the notional below the floor `F`), or in the other side's count of a
    side in profit. -/
def shiftStops (i : AtIn) : Bool :=
  decide (128 ≤ i.shift) && (i.certified && decide (i.notional < i.floor) || i.hot)

/-- After `own_after` answered `oa`: `after`, except that a zero divisor stops where the width is
    computed (a lead and an excess that grow, an excess below 2^55). -/
def afterTotal (i : AtIn) (oa : Nat) : Except Stop (Except Nat (Nat × Nat)) :=
  if i.leadAfter oa ≤ i.leadBefore then .ok (.ok (0, oa))
  else if i.excessAfter oa ≤ i.excessBefore then .ok (.ok (0, oa))
  else if 2 ^ 55 ≤ i.excessAfter oa then .ok (.error executionBoundsExceeded)
  else if i.divisor = 0 then .error .divisionByZero
  else .ok (i.after oa)

/-- `crowd_premium_quote_e6_at` on every input, its closure `own_after` answering `ownAfter` on the
    own side's base: `(0, 0)` for a field of 10,000 or more; the overflow of `shiftStops`; the
    early answers of `premiumAt` and the closure's error; then `afterTotal`. -/
def premiumAtTotal (i : AtIn) (ownAfter : Nat → Except Nat Nat) :
    Except Stop (Except Nat (Nat × Nat)) :=
  if 10000 ≤ i.fieldBps then .ok (.ok (0, 0))
  else if shiftStops i then .error .integerOverflow
  else
    match i.early with
    | some r => .ok (.ok r)
    | none =>
      match ownAfter i.own with
      | .error e => .ok (.error e)
      | .ok oa => afterTotal i oa

/-- With a nonzero divisor, `afterTotal` is `after`. -/
theorem afterTotal_of_ne {i : AtIn} (hd : i.divisor ≠ 0) (oa : Nat) :
    afterTotal i oa = .ok (i.after oa) := by
  unfold afterTotal AtIn.after
  by_cases h1 : i.leadAfter oa ≤ i.leadBefore
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : i.excessAfter oa ≤ i.excessBefore
    · simp only [h1, h2, ↓reduceIte]
    · by_cases h3 : 2 ^ 55 ≤ i.excessAfter oa
      · simp only [h1, h2, h3, ↓reduceIte]
      · simp only [h1, h2, h3, hd, ↓reduceIte]

/-- Every early answer is `(0, 0)`. -/
theorem early_eq_some {i : AtIn} {r : Nat × Nat} (h : i.early = some r) : r = (0, 0) := by
  unfold AtIn.early at h
  split at h
  · exact (Option.some.inj h).symm
  · split at h
    · exact (Option.some.inj h).symm
    · split at h
      · exact (Option.some.inj h).symm
      · cases h

/-- Inside the domain (a shift below 128, a nonzero divisor), `premiumAtTotal` is `premiumAt`. -/
theorem premiumAtTotal_of_lt {i : AtIn} (hs : i.shift < 128) (hd : i.divisor ≠ 0)
    (ownAfter : Nat → Except Nat Nat) :
    premiumAtTotal i ownAfter = .ok (premiumAt i ownAfter) := by
  have hn : shiftStops i = false := by
    simp only [shiftStops, show ¬ 128 ≤ i.shift by omega, decide_false, Bool.false_and]
  unfold premiumAtTotal premiumAt
  by_cases hf : 10000 ≤ i.fieldBps
  · have he : i.early = some (0, 0) := by unfold AtIn.early; simp only [hf, ↓reduceIte]
    simp only [hf, ↓reduceIte, he]
  · simp only [hf, hn, Bool.false_eq_true, ↓reduceIte]
    cases i.early with
    | some r => rfl
    | none =>
      cases ownAfter i.own with
      | error e => rfl
      | ok oa => exact afterTotal_of_ne hd oa

/-- A field below 10,000 and the overflow of `shiftStops`: the overflow. -/
theorem premiumAtTotal_stop {i : AtIn} (hf : ¬ 10000 ≤ i.fieldBps) (hs : shiftStops i = true)
    (ownAfter : Nat → Except Nat Nat) :
    premiumAtTotal i ownAfter = .error .integerOverflow := by
  simp only [premiumAtTotal, hf, hs, ↓reduceIte]

/-- Without the zero certificate's test and with a side not in profit, the other side counts in
    full whatever the shift. -/
theorem credit_shift (i : AtIn) (s : Nat) (hh : i.hot = false) :
    ({ i with shift := s } : AtIn).credit = i.credit := by
  have h' : ({ i with shift := s } : AtIn).hot = false := hh
  simp only [AtIn.credit, h', hh, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Without the zero certificate's test and with a side not in profit, the early answers do not
    depend on the shift. -/
theorem early_shift (i : AtIn) (s : Nat)
    (hz : (i.certified && decide (i.notional < i.floor)) = false) (hh : i.hot = false) :
    ({ i with shift := s } : AtIn).early = i.early := by
  have hz' : (({ i with shift := s } : AtIn).certified &&
      decide (({ i with shift := s } : AtIn).notional < ({ i with shift := s } : AtIn).floor)) =
      false := hz
  have hv : ({ i with shift := s } : AtIn).valueBefore = i.valueBefore := by
    simp only [AtIn.valueBefore, AtIn.leadBefore, credit_shift i s hh]
    rfl
  have hfr : ({ i with shift := s } : AtIn).free = i.free := rfl
  unfold AtIn.early
  simp only [hz', hz, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hv, hfr]

/-- Without the zero certificate's test and with a side not in profit, `afterTotal` does not depend
    on the shift. -/
theorem afterTotal_shift (i : AtIn) (s : Nat) (hh : i.hot = false) (oa : Nat) :
    afterTotal { i with shift := s } oa = afterTotal i oa := by
  have hc := credit_shift i s hh
  simp only [afterTotal, AtIn.after, AtIn.cost, AtIn.excessAfter, AtIn.excessBefore,
    AtIn.leadAfter, AtIn.valueBefore, AtIn.leadBefore, hc]
  rfl

/-- Without the zero certificate's test and with a side not in profit, `premiumAtTotal` does not
    depend on the shift: from a shift of 128 on, it is its value at any shift below 128. -/
theorem premiumAtTotal_shift (i : AtIn) (s : Nat)
    (hz : (i.certified && decide (i.notional < i.floor)) = false) (hh : i.hot = false)
    (ownAfter : Nat → Except Nat Nat) :
    premiumAtTotal { i with shift := s } ownAfter = premiumAtTotal i ownAfter := by
  have hs1 : shiftStops { i with shift := s } = false := by
    have hz' : (({ i with shift := s } : AtIn).certified &&
        decide (({ i with shift := s } : AtIn).notional < ({ i with shift := s } : AtIn).floor)) =
        false := hz
    have hh' : ({ i with shift := s } : AtIn).hot = false := hh
    simp only [shiftStops, hz', hh', Bool.false_or, Bool.and_false]
  have hs2 : shiftStops i = false := by
    simp only [shiftStops, hz, hh, Bool.false_or, Bool.and_false]
  unfold premiumAtTotal
  rw [hs1, hs2, early_shift i s hz hh]
  simp only [afterTotal_shift i s hh]
  rfl

/-- The shipped shift and divisor are inside the domain of `premiumAtTotal_of_lt`. -/
theorem shipped_in_domain : shippedShift < 128 ∧ shippedDivisor ≠ 0 := by decide

/-- A shift of 128 with the zero certificate's test reached (`certified`, a notional of 0 below the
    floor 500): the overflow. -/
theorem premiumAtTotal_shift128 :
    premiumAtTotal ⟨⟨0, 0⟩, 0, 0, true, 0, 0, 10000, 0, true, 128, 2⟩ (fun _ => .ok 0) =
      .error .integerOverflow := rfl

/-- `premiumAt` at that input answers a value: `premiumAtTotal` refuses it. -/
theorem premiumAtTotal_shift128_ne :
    premiumAtTotal ⟨⟨0, 0⟩, 0, 0, true, 0, 0, 10000, 0, true, 128, 2⟩ (fun _ => .ok 0) ≠
      .ok (premiumAt ⟨⟨0, 0⟩, 0, 0, true, 0, 0, 10000, 0, true, 128, 2⟩
        (fun _ => .ok 0)) := by
  rw [premiumAtTotal_shift128]
  intro h
  cases h

/-- A zero divisor where the width is computed (the closure answers 2^64 on an empty book, the
    excess grows from 0 to 1): the division by zero. -/
theorem premiumAtTotal_divisor0 :
    premiumAtTotal ⟨⟨0, 0⟩, 0, 0, true, 0, 1, 0, 1, false, 0, 0⟩ (fun _ => .ok (2 ^ 64)) =
      .error .divisionByZero := rfl

/-- `premiumAt` at that input answers `(0, 2^64)`: `premiumAtTotal` refuses it. -/
theorem premiumAtTotal_divisor0_ne :
    premiumAtTotal ⟨⟨0, 0⟩, 0, 0, true, 0, 1, 0, 1, false, 0, 0⟩ (fun _ => .ok (2 ^ 64)) ≠
      .ok (.ok (0, 2 ^ 64)) := by
  rw [premiumAtTotal_divisor0]
  intro h
  cases h

/-- The hypotheses of `premiumAtTotal_shift` hold at a shift of 200 (not certified, no entries);
    there the answer is `(0, 2^64)`. -/
theorem premiumAtTotal_shift_witness :
    (((⟨⟨0, 0⟩, 0, 0, true, 0, 1, 0, 1, false, 200, 2⟩ : AtIn).certified &&
        decide ((⟨⟨0, 0⟩, 0, 0, true, 0, 1, 0, 1, false, 200, 2⟩ : AtIn).notional <
          (⟨⟨0, 0⟩, 0, 0, true, 0, 1, 0, 1, false, 200, 2⟩ : AtIn).floor)) = false ∧
      (⟨⟨0, 0⟩, 0, 0, true, 0, 1, 0, 1, false, 200, 2⟩ : AtIn).hot = false) ∧
    premiumAtTotal ⟨⟨0, 0⟩, 0, 0, true, 0, 1, 0, 1, false, 200, 2⟩ (fun _ => .ok (2 ^ 64)) =
      .ok (.ok (0, 2 ^ 64)) :=
  ⟨⟨rfl, rfl⟩, rfl⟩

end Spec.CrowdPremiumTotal
