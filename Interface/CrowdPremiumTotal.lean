/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CrowdPremium
public import Spec.CrowdPremiumTotal

/-!
# `crowd_premium_quote_e6_at` on every credit shift and every width divisor

`Interface.CrowdPremium.Refines` states `crowd_premium_quote_e6_at` (`accounting/solvency.rs:1002`
under programs/engine/src, program commit 5b65de6c) for a shift below 128 and a nonzero divisor.
`Stops` gives its outcome on the other inputs, as `Spec.CrowdPremiumTotal.premiumAtTotal` states
it: an overflow at `other >> shift` from a shift of 128 on where the shift is evaluated, a division
by zero at `u64::MAX / divisor` where the width is computed, `premiumAt`'s answer elsewhere.
`premium_at_total` joins the two into one statement for every input. As in `Refines`, `c` is the
closure's answer at the own side's base, required only when the call is reached.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CrowdPremiumTotal
open Spec.CrowdPremium Spec.CrowdPremiumTotal Interface.CrowdPremium

/-- The translation's failure for each way the premium stops. -/
def stopError : Spec.CrowdPremiumTotal.Stop → Error
  | .integerOverflow => .integerOverflow
  | .divisionByZero => .divisionByZero

/-- `x` has the outcome `s`: when `s` is a value `v`, `x` returns a value that `f` reads as `v`;
    when `s` is a stop `k`, `x` fails with the translation's failure for `k`. -/
def Outcome {α V : Type} (f : α → V) (x : Result α) :
    Except Spec.CrowdPremiumTotal.Stop V → Prop
  | .ok v => ∃ a, x = ok a ∧ f a = v
  | .error k => x = fail (stopError k)

/-- `crowd_premium_quote_e6_at` outside the domain of `Refines` (a shift of 128 or more, or a zero
    divisor): the outcome of `premiumAtTotal`, the closure answering `c` where it is called. -/
structure Stops (m : Model) : Prop where
  premium_at : ∀ {T0 : Type}
    (inst : core.ops.function.FnOnce T0 Std.U128 (core.result.Result Std.U128 m.E)) (side : m.S)
    (gross_base : Std.U128) (gross_entry : Std.U64) (buy : Bool) (notional point backing : Std.U64)
    (field_bps : Std.U16) (certified : Bool) (own_after : T0) (shift : Std.U32) (divisor : Std.U64)
    (c : core.result.Result Std.U128 m.E),
    (128 ≤ shift.val ∨ divisor.val = 0) →
    ((m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
        divisor).early = none →
      ∀ x : Std.U128, x.val = (m.atIn side gross_base gross_entry buy notional point backing
        field_bps certified shift divisor).own → inst.call_once own_after x = ok c) →
    Outcome (readR m.code rd)
      (m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
        field_bps certified own_after shift divisor)
      (premiumAtTotal (m.atIn side gross_base gross_entry buy notional point backing field_bps
        certified shift divisor) (fun _ => m.readC c))

/-- `crowd_premium_quote_e6_at` on every input: the outcome of `premiumAtTotal`. -/
theorem premium_at_total {m : Model} (h : Interface.CrowdPremium.Refines m) (t : Stops m)
    {T0 : Type}
    (inst : core.ops.function.FnOnce T0 Std.U128 (core.result.Result Std.U128 m.E)) (side : m.S)
    (gross_base : Std.U128) (gross_entry : Std.U64) (buy : Bool) (notional point backing : Std.U64)
    (field_bps : Std.U16) (certified : Bool) (own_after : T0) (shift : Std.U32) (divisor : Std.U64)
    (c : core.result.Result Std.U128 m.E)
    (hc : (m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
        divisor).early = none →
      ∀ x : Std.U128, x.val = (m.atIn side gross_base gross_entry buy notional point backing
        field_bps certified shift divisor).own → inst.call_once own_after x = ok c) :
    Outcome (readR m.code rd)
      (m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
        field_bps certified own_after shift divisor)
      (premiumAtTotal (m.atIn side gross_base gross_entry buy notional point backing field_bps
        certified shift divisor) (fun _ => m.readC c)) := by
  by_cases hdom : shift.val < 128 ∧ divisor.val ≠ 0
  · rw [premiumAtTotal_of_lt (i := m.atIn side gross_base gross_entry buy notional point backing
      field_bps certified shift divisor) hdom.1 hdom.2]
    exact h.premium_at inst side gross_base gross_entry buy notional point backing field_bps
      certified own_after shift divisor c hdom.1 hdom.2 hc
  · exact t.premium_at inst side gross_base gross_entry buy notional point backing field_bps
      certified own_after shift divisor c (by omega) hc

end Interface.CrowdPremiumTotal
