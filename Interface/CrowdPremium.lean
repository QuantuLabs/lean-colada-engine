/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Aeneas.Std.Core.Ops
public import Spec.CrowdPremium

/-!
# Interface of the extracted crowd premium

The functions of the crowd premium in `accounting/solvency.rs` at the program source 5b65de6c
(engine tree 35112c97): the limb arithmetic `wide_product` (:857), `div_wide_digit` (:869),
`div_wide` (:907), `q64_ratio_floor` (:917), `square_over` (:923), `point_value` (:930) and
`backing_share` (:939), and the premium `crowd_premium_quote_e6_at` (:1002) and
`crowd_premium_quote_e6` (:953). Their signatures as Aeneas gives them, and what each one returns,
stated against `Spec/CrowdPremium.lean`. A side block is read through its long base and its short
entry notional; a market solvency through its secure reference, its side block, whether it is an
empty Live book, its gross base and its gross entry notional. The closure `own_after` is any value
of any type with a `FnOnce` instance; `c` is its answer at the own side's base, any `Ok` value or
any error, required only when the call is reached. `premium_at_any` and `premium_any` state the
premium for every closure with no hypothesis on it: off the early and exempt answers, the call of
`own_after` at the own side's base followed by a continuation that returns on every answer of the
call.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CrowdPremium
open Spec.CrowdPremium

/-- The extracted functions, the error type `E` read through `code`, the side block `S` and the
    market solvency `M` read through their fields. -/
structure Model where
  E : Type
  code : E → Nat
  S : Type
  long : S → Std.U128
  shortEntry : S → Std.U64
  M : Type
  secure : M → Bool
  side : M → Option S
  emptyLive : M → Bool
  grossBase : M → Std.U128
  grossEntry : M → Std.U64
  wide_product : Std.U64 → Std.U64 → Result (Std.U64 × Std.U64)
  div_wide_digit : Std.U64 → Std.U64 → Std.U64 → Result Std.U64
  div_wide : Std.U64 → Std.U64 → Std.U64 → Result Std.U128
  q64_ratio_floor : Std.U64 → Std.U64 → Result (Option Std.U128)
  square_over : Std.U128 → Std.U64 → Result Std.U128
  point_value : Std.U128 → Std.U64 → Result Std.U128
  backing_share : Std.U64 → Std.U16 → Result Std.U64
  crowd_premium_quote_e6_at : {T0 : Type} →
    core.ops.function.FnOnce T0 Std.U128 (core.result.Result Std.U128 E) → S → Std.U128 →
    Std.U64 → Bool → Std.U64 → Std.U64 → Std.U64 → Std.U16 → Bool → T0 → Std.U32 → Std.U64 →
    Result (core.result.Result (Std.U64 × Std.U128) E)
  crowd_premium_quote_e6 : {T0 : Type} →
    core.ops.function.FnOnce T0 Std.U128 (core.result.Result Std.U128 E) → M → Bool → Std.U64 →
    Std.U64 → Std.U64 → Std.U16 → Bool → T0 → Result (core.result.Result (Std.U64 × Std.U128) E)

/-- The answer `(premium, base after)` as numbers. -/
def rd (p : Std.U64 × Std.U128) : Nat × Nat := (p.1.val, p.2.val)

/-- The closure's answer as a number: the base after, or its error's code. -/
def Model.readC (m : Model) : core.result.Result Std.U128 m.E → Except Nat Nat
  | .Ok v => .ok v.val
  | .Err e => .error (m.code e)

/-- The arguments of `crowd_premium_quote_e6_at` other than the closure, as numbers. -/
def Model.atIn (m : Model) (side : m.S) (gross_base : Std.U128) (gross_entry : Std.U64) (buy : Bool)
    (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool) (shift : Std.U32)
    (divisor : Std.U64) : AtIn :=
  ⟨⟨(m.long side).val, (m.shortEntry side).val⟩, gross_base.val, gross_entry.val, buy, notional.val,
    point.val, backing.val, field_bps.val, certified, shift.val, divisor.val⟩

/-- A market solvency as the premium reads it. -/
def Model.solv (m : Model) (s : m.M) : Solv :=
  ⟨m.secure s, (m.side s).map (fun x => ⟨(m.long x).val, (m.shortEntry x).val⟩), m.emptyLive s,
    (m.grossBase s).val, (m.grossEntry s).val⟩

/-- The arguments `crowd_premium_quote_e6` gives `crowd_premium_quote_e6_at`, as numbers: the
    market's side block (the empty block when it has none), shift 0, divisor 2. -/
def Model.topIn (m : Model) (s : m.M) (buy : Bool) (notional point backing : Std.U64)
    (field_bps : Std.U16) (certified : Bool) : AtIn :=
  ⟨((m.solv s).side).getD ⟨0, 0⟩, (m.grossBase s).val, (m.grossEntry s).val, buy, notional.val,
    point.val, backing.val, field_bps.val, certified, shippedShift, shippedDivisor⟩

/-- The statements. The limb arithmetic: each function returns its specification on every input
    of its domain, and `div_wide`, `square_over` panic with a division by zero on a zero divisor;
    `backing_share` also on every input, as `backingShareAny`, with an overflow panic where it is
    none.
    The premium: on every input of the domain `shift < 128`, `divisor ≠ 0` (the shipped 0 and 2
    are in it), `crowd_premium_quote_e6_at` returns and its answer reads as `premiumAt`, the
    closure answering `c`; `crowd_premium_quote_e6` returns `Ok (0, 0)` on its exempt cases
    whatever the closure, and otherwise reads as `premium`. For every closure, with no hypothesis
    on it, when no early or exempt answer applies: each is the call of `own_after` at a value `x`
    equal to the own side's base, bound to a continuation `K` that returns on every answer `c` of
    the call and reads as `premiumAt` with `c` (`premium_at_any`, `premium_any`). -/
structure Refines (m : Model) : Prop where
  wide_product : ∀ a b, ∃ hi lo, m.wide_product a b = ok (hi, lo) ∧
    (hi.val, lo.val) = wideProduct a.val b.val
  div_wide_digit : ∀ high low d, high.val < d.val → ∃ q, m.div_wide_digit high low d = ok q ∧
    q.val = divWide high.val low.val d.val
  div_wide : ∀ high low d, d.val ≠ 0 → ∃ q, m.div_wide high low d = ok q ∧
    q.val = divWide high.val low.val d.val
  div_wide_zero : ∀ high low d, d.val = 0 → m.div_wide high low d = fail .divisionByZero
  q64_ratio_floor : ∀ n d, ∃ r, m.q64_ratio_floor n d = ok r ∧
    r.map (·.val) = q64RatioFloor n.val d.val
  square_over : ∀ z w, w.val ≠ 0 → ∃ r, m.square_over z w = ok r ∧
    r.val = squareOver z.val w.val
  square_over_zero : ∀ z w, w.val = 0 → m.square_over z w = fail .divisionByZero
  point_value : ∀ x p, ∃ r, m.point_value x p = ok r ∧ r.val = pointValue x.val p.val
  backing_share : ∀ b bps, bps.val ≤ 10000 → ∃ r, m.backing_share b bps = ok r ∧
    r.val = backingShare b.val bps.val
  backing_share_any : ∀ b bps,
    (∀ s, backingShareAny b.val bps.val = some s → ∃ r, m.backing_share b bps = ok r ∧ r.val = s) ∧
    (backingShareAny b.val bps.val = none → m.backing_share b bps = fail .integerOverflow)
  premium_at : ∀ {T0 : Type}
    (inst : core.ops.function.FnOnce T0 Std.U128 (core.result.Result Std.U128 m.E)) (side : m.S)
    (gross_base : Std.U128) (gross_entry : Std.U64) (buy : Bool) (notional point backing : Std.U64)
    (field_bps : Std.U16) (certified : Bool) (own_after : T0) (shift : Std.U32) (divisor : Std.U64)
    (c : core.result.Result Std.U128 m.E),
    shift.val < 128 → divisor.val ≠ 0 →
    ((m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
        divisor).early = none →
      ∀ x : Std.U128, x.val = (m.atIn side gross_base gross_entry buy notional point backing
        field_bps certified shift divisor).own → inst.call_once own_after x = ok c) →
    Interface.Refines m.code
      (m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
        field_bps certified own_after shift divisor) rd
      (premiumAt (m.atIn side gross_base gross_entry buy notional point backing field_bps certified
        shift divisor) (fun _ => m.readC c))
  premium_exempt : ∀ {T0 : Type}
    (inst : core.ops.function.FnOnce T0 Std.U128 (core.result.Result Std.U128 m.E)) (s : m.M)
    (buy : Bool) (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool)
    (own_after : T0),
    (10000 ≤ field_bps.val ∨ m.secure s = true ∨ (m.side s = none ∧ m.emptyLive s = false)) →
    m.crowd_premium_quote_e6 inst s buy notional point backing field_bps certified own_after =
      ok (.Ok (0#u64, 0#u128))
  premium : ∀ {T0 : Type}
    (inst : core.ops.function.FnOnce T0 Std.U128 (core.result.Result Std.U128 m.E)) (s : m.M)
    (buy : Bool) (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool)
    (own_after : T0) (c : core.result.Result Std.U128 m.E),
    (¬ 10000 ≤ field_bps.val → m.secure s = false → ((m.side s).isSome || m.emptyLive s) = true →
      (m.topIn s buy notional point backing field_bps certified).early = none →
      ∀ x : Std.U128, x.val = (m.topIn s buy notional point backing field_bps certified).own →
        inst.call_once own_after x = ok c) →
    Interface.Refines m.code
      (m.crowd_premium_quote_e6 inst s buy notional point backing field_bps certified own_after) rd
      (premium (m.solv s) buy notional.val point.val backing.val field_bps.val certified
        (fun _ => m.readC c))

  premium_at_any : ∀ {T0 : Type}
    (inst : core.ops.function.FnOnce T0 Std.U128 (core.result.Result Std.U128 m.E)) (side : m.S)
    (gross_base : Std.U128) (gross_entry : Std.U64) (buy : Bool) (notional point backing : Std.U64)
    (field_bps : Std.U16) (certified : Bool) (own_after : T0) (shift : Std.U32) (divisor : Std.U64),
    shift.val < 128 → divisor.val ≠ 0 →
    (m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
      divisor).early = none →
    ∃ (x : Std.U128) (K : core.result.Result Std.U128 m.E →
        Result (core.result.Result (Std.U64 × Std.U128) m.E)),
      x.val = (m.atIn side gross_base gross_entry buy notional point backing field_bps certified
        shift divisor).own ∧
      (∀ c, Interface.Refines m.code (K c) rd
        (premiumAt (m.atIn side gross_base gross_entry buy notional point backing field_bps
          certified shift divisor) (fun _ => m.readC c))) ∧
      m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
        field_bps certified own_after shift divisor = Aeneas.Std.bind (inst.call_once own_after x) K
  premium_any : ∀ {T0 : Type}
    (inst : core.ops.function.FnOnce T0 Std.U128 (core.result.Result Std.U128 m.E)) (s : m.M)
    (buy : Bool) (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool)
    (own_after : T0),
    ¬ 10000 ≤ field_bps.val → m.secure s = false → ((m.side s).isSome || m.emptyLive s) = true →
    (m.topIn s buy notional point backing field_bps certified).early = none →
    ∃ (x : Std.U128) (K : core.result.Result Std.U128 m.E →
        Result (core.result.Result (Std.U64 × Std.U128) m.E)),
      x.val = (m.topIn s buy notional point backing field_bps certified).own ∧
      (∀ c, Interface.Refines m.code (K c) rd
        (premiumAt (m.topIn s buy notional point backing field_bps certified)
          (fun _ => m.readC c))) ∧
      m.crowd_premium_quote_e6 inst s buy notional point backing field_bps certified own_after =
        Aeneas.Std.bind (inst.call_once own_after x) K

end Interface.CrowdPremium
