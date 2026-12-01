/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.CrowdPremiumClosure
public import Headline.CrowdPremiumBooked

/-!
# Headline theorems on the crowd premium with the program's closure

`crowd_premium_quote_e6` (`programs/engine/src/accounting/solvency.rs:953`, program commit
5b65de6c) on a model of `Interface.CrowdPremiumClosure`, called as the wrapper's
`open_crowd_premium` calls it
(`programs/colada-wrapper/src/instructions/collateral_vnext.rs:3385-3430`), with the closure
that maps the own side's base before the trade to the base the trade books:

* `premium_closure`: on every input it returns, and its answer is `Spec.CrowdPremium.premium`
  with the closure's specification `Spec.CrowdPremiumClosure.ownAfter`
  (`Headline.CrowdPremiumBooked` reads that premium at the booked base);
* `extracted_open_booked`, `extracted_increase_booked`: off the exempt paths and the early
  returns, a returned pair `(p, b)` has `b` the booked base, `own + floor(notional × 2^64 /
  point)` for a fresh Open and `own − floor(size × 2^64 / entry) + floor(next × 2^64 / merged)`
  for an Increase, with `merged` the answer of `increase_entry_price` and the value assigned to
  `merged_entry`, and `p = floor(z1² / D) − floor(z0² / D)` at that base;
* `premium_bind`, `premium_at_bind`: on a model of `Interface.CrowdPremium`, for every closure,
  with no hypothesis on it, each premium function as one statement: `Ok (0, 0)` on its exempt
  paths and early returns, otherwise the call of the closure bound to a continuation that
  returns on every answer of the call and reads as the specification with that answer; a call
  that panics or does not terminate makes the premium panic with the same error or not
  terminate;
* `div_wide_digit_witness`, `backing_share_witness`, `premium_at_witness`: an input in the
  domain of each restricted statement of `Interface.CrowdPremium.Refines`.

The statements hold of any model satisfying the `Refines` they take; this file does not
establish that the extraction does. The closure of `Interface.CrowdPremiumClosure` is a
hand-written model of the wrapper's closure, not a translation of it.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.CrowdPremiumClosure
open Spec.CrowdPremium Spec.CrowdPremiumClosure Headline.CrowdPremium Headline.CrowdPremiumBooked
open RealSpec.IncreaseAt (entryPrice)
open RealSpec.IncreaseM (entryAfter INVALID_PRICE)
open RealSpec.PositionShape (OVERFLOW UNDERFLOW INVALID_DATA)

/-! ## Reading a model's answers -/

/-- The exempt paths read on the market solvency of a model. -/
theorem exempt_of_solv {m : Interface.CrowdPremium.Model} {s : m.M} {f : Nat}
    (hx : Exempt (m.solv s) f) :
    10000 ≤ f ∨ m.secure s = true ∨ (m.side s = none ∧ m.emptyLive s = false) := by
  rcases hx with h | h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨?_, h2⟩)
    cases h3 : m.side s with
    | none => rfl
    | some x =>
      have h4 : (m.solv s).side = (m.side s).map
          (fun x => (⟨(m.long x).val, (m.shortEntry x).val⟩ : Side)) := rfl
      rw [h3, h1] at h4
      cases h4

/-- A premium answer that reads as `(0, 0)` is `Ok (0, 0)`. -/
theorem ok_zero {E : Type} {code : E → Nat}
    {x : Result (core.result.Result (Std.U64 × Std.U128) E)}
    (h : Interface.Refines code x Interface.CrowdPremium.rd (.ok (0, 0))) :
    x = ok (.Ok (0#u64, 0#u128)) := by
  obtain ⟨v, hv, hrv⟩ := Interface.Refines.spec_ok h rfl
  rw [hv]
  obtain ⟨v1, v2⟩ := v
  simp only [Interface.CrowdPremium.rd, Prod.mk.injEq] at hrv
  have h1 : v1 = 0#u64 := UScalar.eq_of_val_eq hrv.1
  have h2 : v2 = 0#u128 := UScalar.eq_of_val_eq hrv.2
  rw [h1, h2]

/-! ## On a model with the program's closure -/

section Closure
open Interface.CrowdPremiumClosure
variable {m : Model} (hm : Refines m)
include hm

/-- With the program's closure, `crowd_premium_quote_e6` returns on every input, and its answer
    reads as `premium` with the closure's specification `ownAfter` at the closure's
    captures. -/
theorem premium_closure (s : m.base.M) (buy : Bool) (notional point backing : Std.U64)
    (field_bps : Std.U16) (certified increase : Bool) (read : Option (Std.I64 × Std.U64)) :
    Interface.Refines m.base.code
      (m.base.crowd_premium_quote_e6 m.inst s buy notional point backing field_bps certified
        (m.make increase buy notional point read)) Interface.CrowdPremium.rd
      (premium (m.base.solv s) buy notional.val point.val backing.val field_bps.val certified
        (ownAfter (closureIn increase buy notional point read))) := by
  by_cases hx : Exempt (m.base.solv s) field_bps.val
  · refine ⟨.Ok (0#u64, 0#u128), hm.base.premium_exempt m.inst s buy notional point backing
      field_bps certified _ (exempt_of_solv hx), ?_⟩
    rw [premium_exempt _ _ _ _ _ _ _ _ hx]
    rfl
  · obtain ⟨hf, hs, hside⟩ := not_exempt hx
    have hs' : m.base.secure s = false := hs
    have hside' : ((m.base.side s).isSome || m.base.emptyLive s) = true := by
      have h0 : ((m.base.solv s).side.isSome || (m.base.solv s).emptyLive) = true := hside
      simp only [Interface.CrowdPremium.Model.solv, Option.isSome_map] at h0
      exact h0
    rw [premium_eq _ _ _ _ _ _ _ _ hf hs hside]
    by_cases he : (m.base.topIn s buy notional point backing field_bps certified).early = none
    · obtain ⟨x, K, hxv, hK, heq⟩ := hm.base.premium_any m.inst s buy notional point backing
        field_bps certified (m.make increase buy notional point read) hf hs' hside' he
      obtain ⟨r, hr, hrs⟩ := hm.closure increase buy notional point read x
      rw [heq, hr, bind_ok]
      have h2 : premiumAt (topAt (m.base.solv s) buy notional.val point.val backing.val
          field_bps.val certified) (ownAfter (closureIn increase buy notional point read)) =
          premiumAt (m.base.topIn s buy notional point backing field_bps certified)
            (fun _ => m.base.readC r) := by
        show premiumAt (m.base.topIn s buy notional point backing field_bps certified) _ = _
        apply premiumAt_congr
        rw [← hxv, ← hrs]
        cases r <;> rfl
      rw [h2]
      exact hK r
    · have hk := hm.base.premium m.inst s buy notional point backing field_bps certified
        (m.make increase buy notional point read) (.Ok 0#u128) (fun _ _ _ he' => absurd he' he)
      rw [premium_eq _ _ _ _ _ _ _ _ hf hs hside] at hk
      cases hr : (m.base.topIn s buy notional point backing field_bps certified).early with
      | none => exact absurd hr he
      | some rr =>
        have hr' : (topAt (m.base.solv s) buy notional.val point.val backing.val field_bps.val
            certified).early = some rr := hr
        rw [premiumAt_early _ _ hr'] at hk ⊢
        exact hk

/-- On a fresh Open with the program's closure, when `crowd_premium_quote_e6` returns
    `Ok (p, b)` off its exempt paths and its early returns: `b` is the booked base
    `own + floor(notional × 2^64 / point)` and `p` is `floor(z1² / D) − floor(z0² / D)` at that
    base. -/
theorem extracted_open_booked (s : m.base.M) (buy : Bool) (notional point backing : Std.U64)
    (field_bps : Std.U16) (certified : Bool) (read : Option (Std.I64 × Std.U64))
    (hx : ¬ Exempt (m.base.solv s) field_bps.val)
    (he : (m.base.topIn s buy notional point backing field_bps certified).early = none)
    {p : Std.U64} {b : Std.U128}
    (h : m.base.crowd_premium_quote_e6 m.inst s buy notional point backing field_bps certified
      (m.make false buy notional point read) = ok (.Ok (p, b))) :
    b.val = own1Open (m.base.topIn s buy notional point backing field_bps certified).own
      notional.val point.val ∧
    p.val = (m.base.topIn s buy notional point backing field_bps certified).cost b.val := by
  have hs := Interface.Refines.ok_spec
    (premium_closure hm s buy notional point backing field_bps certified false read) h
  obtain ⟨hf, hs', hside⟩ := not_exempt hx
  rw [premium_eq _ _ _ _ _ _ _ _ hf hs' hside] at hs
  have hs2 : premiumAt (topAt (m.base.solv s) buy notional.val point.val backing.val
      field_bps.val certified) (ownAfter (closureIn false buy notional point read)) =
      .ok (p.val, b.val) := hs
  rcases premiumAt_ok _ _ hs2 with ⟨r, he', -, -⟩ | ⟨-, hg, hp⟩
  · have he2 : (topAt (m.base.solv s) buy notional.val point.val backing.val field_bps.val
        certified).early = none := he
    rw [he2] at he'
    cases he'
  · obtain ⟨hb, -, -⟩ := ownAfter_open_ok rfl hg
    exact ⟨hb, hp⟩

/-- On an Increase with the program's closure, of a position whose account reads the signed
    size `sz` and the entry price `entry`, when `crowd_premium_quote_e6` returns `Ok (p, b)` off
    its exempt paths and its early returns: `increase_entry_price` accepts the merged entry
    price `merged`, which is the value the closure assigns to `merged_entry`; `b` is the booked
    base `own − floor(|sz| × 2^64 / entry) + floor((|sz| + notional) × 2^64 / merged)` and `p`
    is `floor(z1² / D) − floor(z0² / D)` at that base. -/
theorem extracted_increase_booked (s : m.base.M) (buy : Bool) (notional point backing : Std.U64)
    (field_bps : Std.U16) (certified : Bool) (sz : Std.I64) (entry : Std.U64)
    (hx : ¬ Exempt (m.base.solv s) field_bps.val)
    (he : (m.base.topIn s buy notional point backing field_bps certified).early = none)
    {p : Std.U64} {b : Std.U128}
    (h : m.base.crowd_premium_quote_e6 m.inst s buy notional point backing field_bps certified
      (m.make true buy notional point (some (sz, entry))) = ok (.Ok (p, b))) :
    ∃ merged, entryPrice sz.val.natAbs entry.val notional.val (sz.val.natAbs + notional.val)
        point.val buy = .ok merged ∧
      (m.merged (m.make true buy notional point (some (sz, entry)))).val = merged ∧
      b.val = own1Increase (m.base.topIn s buy notional point backing field_bps certified).own
        sz.val.natAbs entry.val notional.val merged ∧
      p.val = (m.base.topIn s buy notional point backing field_bps certified).cost b.val := by
  have hs := Interface.Refines.ok_spec
    (premium_closure hm s buy notional point backing field_bps certified true (some (sz, entry)))
    h
  obtain ⟨hf, hs', hside⟩ := not_exempt hx
  rw [premium_eq _ _ _ _ _ _ _ _ hf hs' hside] at hs
  have hs2 : premiumAt (topAt (m.base.solv s) buy notional.val point.val backing.val
      field_bps.val certified) (ownAfter (closureIn true buy notional point (some (sz, entry)))) =
      .ok (p.val, b.val) := hs
  rcases premiumAt_ok _ _ hs2 with ⟨r, he', -, -⟩ | ⟨-, hg, hp⟩
  · have he2 : (topAt (m.base.solv s) buy notional.val point.val backing.val field_bps.val
        certified).early = none := he
    rw [he2] at he'
    cases he'
  · obtain ⟨sz', entry', merged, hr, hep, hma, -, -, -, -, hb, -⟩ := ownAfter_increase_ok rfl hg
    have hr' : some (sz.val, entry.val) = some (sz', entry') := hr
    cases hr'
    refine ⟨merged, hep, ?_, hb, hp⟩
    rw [hm.merged]
    exact hma

end Closure

/-! ## Each premium function as one statement, for every closure -/

section AnyClosure
open Interface.CrowdPremium
variable {m : Model} (hm : Refines m)
include hm

/-- `crowd_premium_quote_e6` on every input, for every closure, with no hypothesis on it, as one
    statement: on its exempt paths and its early returns it returns `Ok (0, 0)`, the closure not
    called; otherwise it equals the call of the closure at a value `x` equal to the own side's
    base, bound to a continuation `K` that returns on every answer `c` of the call, an `Ok` or
    an `Err`, and reads as `premium` with `c`. A call that panics or does not terminate makes
    the premium panic with the same error or not terminate (`bind`). -/
theorem premium_bind {T0 : Type}
    (inst : core.ops.function.FnOnce T0 Std.U128 (core.result.Result Std.U128 m.E)) (s : m.M)
    (buy : Bool) (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool)
    (own_after : T0) :
    ((Exempt (m.solv s) field_bps.val ∨
        (m.topIn s buy notional point backing field_bps certified).early ≠ none) →
      m.crowd_premium_quote_e6 inst s buy notional point backing field_bps certified own_after =
        ok (.Ok (0#u64, 0#u128))) ∧
    (¬ Exempt (m.solv s) field_bps.val →
      (m.topIn s buy notional point backing field_bps certified).early = none →
      ∃ (x : Std.U128) (K : core.result.Result Std.U128 m.E →
          Result (core.result.Result (Std.U64 × Std.U128) m.E)),
        x.val = (m.topIn s buy notional point backing field_bps certified).own ∧
        (∀ c, Interface.Refines m.code (K c) rd
          (premium (m.solv s) buy notional.val point.val backing.val field_bps.val certified
            (fun _ => m.readC c))) ∧
        m.crowd_premium_quote_e6 inst s buy notional point backing field_bps certified
          own_after = Aeneas.Std.bind (inst.call_once own_after x) K) := by
  refine ⟨fun hz => ?_, fun hx he => ?_⟩
  · by_cases hx : Exempt (m.solv s) field_bps.val
    · exact hm.premium_exempt inst s buy notional point backing field_bps certified own_after
        (exempt_of_solv hx)
    · have he : (m.topIn s buy notional point backing field_bps certified).early ≠ none := by
        rcases hz with h | h
        · exact absurd h hx
        · exact h
      obtain ⟨hf, hs, hside⟩ := not_exempt hx
      have hs' : m.secure s = false := hs
      have hside' : ((m.side s).isSome || m.emptyLive s) = true := by
        have h0 : ((m.solv s).side.isSome || (m.solv s).emptyLive) = true := hside
        simp only [Model.solv, Option.isSome_map] at h0
        exact h0
      have hk := hm.premium inst s buy notional point backing field_bps certified own_after
        (.Ok 0#u128) (fun _ _ _ he' => absurd he' he)
      rw [premium_eq _ _ _ _ _ _ _ _ hf hs hside] at hk
      cases hr : (m.topIn s buy notional point backing field_bps certified).early with
      | none => exact absurd hr he
      | some rr =>
        have hr' : (topAt (m.solv s) buy notional.val point.val backing.val field_bps.val
            certified).early = some rr := hr
        rw [premiumAt_early _ _ hr', early_zero _ hr'] at hk
        exact ok_zero hk
  · obtain ⟨hf, hs, hside⟩ := not_exempt hx
    have hs' : m.secure s = false := hs
    have hside' : ((m.side s).isSome || m.emptyLive s) = true := by
      have h0 : ((m.solv s).side.isSome || (m.solv s).emptyLive) = true := hside
      simp only [Model.solv, Option.isSome_map] at h0
      exact h0
    obtain ⟨x, K, hxv, hK, heq⟩ := hm.premium_any inst s buy notional point backing field_bps
      certified own_after hf hs' hside' he
    refine ⟨x, K, hxv, fun c => ?_, heq⟩
    rw [premium_eq _ _ _ _ _ _ _ _ hf hs hside]
    exact hK c

/-- `crowd_premium_quote_e6_at` on its domain (`shift < 128`, a nonzero divisor; the shipped 0
    and 2 are in it, `premium_at_witness`), for every closure, with no hypothesis on it, as one
    statement: on its early returns it returns `Ok (0, 0)`, the closure not called; otherwise it
    equals the call of the closure at a value `x` equal to the own side's base, bound to a
    continuation `K` that returns on every answer `c` of the call and reads as `premiumAt` with
    `c`. -/
theorem premium_at_bind {T0 : Type}
    (inst : core.ops.function.FnOnce T0 Std.U128 (core.result.Result Std.U128 m.E))
    (side : m.S) (gross_base : Std.U128) (gross_entry : Std.U64) (buy : Bool)
    (notional point backing : Std.U64) (field_bps : Std.U16) (certified : Bool) (own_after : T0)
    (shift : Std.U32) (divisor : Std.U64) (hs : shift.val < 128) (hd : divisor.val ≠ 0) :
    ((m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
        divisor).early ≠ none →
      m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
        field_bps certified own_after shift divisor = ok (.Ok (0#u64, 0#u128))) ∧
    ((m.atIn side gross_base gross_entry buy notional point backing field_bps certified shift
        divisor).early = none →
      ∃ (x : Std.U128) (K : core.result.Result Std.U128 m.E →
          Result (core.result.Result (Std.U64 × Std.U128) m.E)),
        x.val = (m.atIn side gross_base gross_entry buy notional point backing field_bps
          certified shift divisor).own ∧
        (∀ c, Interface.Refines m.code (K c) rd
          (premiumAt (m.atIn side gross_base gross_entry buy notional point backing field_bps
            certified shift divisor) (fun _ => m.readC c))) ∧
        m.crowd_premium_quote_e6_at inst side gross_base gross_entry buy notional point backing
          field_bps certified own_after shift divisor =
          Aeneas.Std.bind (inst.call_once own_after x) K) := by
  refine ⟨fun he => ?_, fun he => hm.premium_at_any inst side gross_base gross_entry buy notional
    point backing field_bps certified own_after shift divisor hs hd he⟩
  have hk := hm.premium_at inst side gross_base gross_entry buy notional point backing field_bps
    certified own_after shift divisor (.Ok 0#u128) hs hd (fun he' => absurd he' he)
  cases hr : (m.atIn side gross_base gross_entry buy notional point backing field_bps certified
      shift divisor).early with
  | none => exact absurd hr he
  | some rr =>
    rw [premiumAt_early _ _ hr, early_zero _ hr] at hk
    exact ok_zero hk

/-- The domain of `Refines.div_wide_digit` (`high < d`) holds at `high = 1`, `low = 0`, `d = 3`:
    the digit is `floor(2^64 / 3)`. -/
theorem div_wide_digit_witness :
    ∃ q, m.div_wide_digit 1#u64 0#u64 3#u64 = ok q ∧ q.val = 6148914691236517205 := by
  obtain ⟨q, h1, h2⟩ := hm.div_wide_digit 1#u64 0#u64 3#u64 (by decide)
  exact ⟨q, h1, by rw [h2]; decide⟩

/-- The domain of `Refines.backing_share` (`bps ≤ 10,000`) holds at the default floor of 500
    bps: on a backing of 1,000,000 the share is 50,000. -/
theorem backing_share_witness :
    ∃ r, m.backing_share 1000000#u64 500#u16 = ok r ∧ r.val = 50000 := by
  obtain ⟨r, h1, h2⟩ := hm.backing_share 1000000#u64 500#u16 (by decide)
  exact ⟨r, h1, by rw [h2]; decide⟩

end AnyClosure

/-- The domain of `Refines.premium_at` (`shift < 128`, a nonzero divisor) holds at the shipped
    constants `NET_HOT_OPPOSING_CREDIT_SHIFT = 0` and `NET_PREMIUM_WIDTH_DIVISOR = 2`. -/
theorem premium_at_witness : (0#u32 : Std.U32).val < 128 ∧ (2#u64 : Std.U64).val ≠ 0 := by
  decide

end Headline.CrowdPremiumClosure
