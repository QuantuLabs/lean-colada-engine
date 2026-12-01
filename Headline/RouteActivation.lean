/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.RouteActivation

/-!
# Headline theorems on the extracted `oracle::route::activation_depth_quote_e6`

Headline theorems on the extracted `oracle::route::activation_depth_quote_e6`, from
`Interface.RouteActivation`: refused with `OutOfEnvelope` exactly when the seed, the low price
or the normalized cap is zero or the collateral decimals are outside 6..9, and with no other
error; otherwise the seed's quote value at the low price credited at 50 % and capped at the
normalized cap; never above the cap nor above half the seed's value; a larger seed or a larger
low price never gives a smaller depth.

The theorems take the `Refines` statements of `Interface.RouteActivation` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.RouteActivation
open Interface.RouteActivation Spec.RouteActivation

/-- `activation_depth_quote_e6` refuses with `OutOfEnvelope` when the seed, the low price or the
    normalized cap is zero or the collateral decimals are outside 6..9; it never panics. -/
theorem activation_refuses {m : Model} (h : Refines m) (seed : Std.U64) (price : Std.U128)
    (d : Std.U8) (cap : Std.U64) (hr : refused seed.val price.val d.val cap.val) :
    ∃ e, m.activation_depth_quote_e6 seed price d cap = ok (.Err e) ∧
      m.math e = .OutOfEnvelope := by
  obtain ⟨r, hx, -, herr⟩ := h.activation_depth_quote_e6 seed price d cap
  obtain ⟨e, rfl, he⟩ := herr ((refused_iff _ _ _ _).mpr hr)
  exact ⟨e, hx, he⟩

/-- Every refusal of `activation_depth_quote_e6` is `OutOfEnvelope`, on a zero seed, low price or
    normalized cap or collateral decimals outside 6..9. -/
theorem activation_refusal {m : Model} (h : Refines m) {seed : Std.U64} {price : Std.U128}
    {d : Std.U8} {cap : Std.U64} {e : m.E}
    (hx : m.activation_depth_quote_e6 seed price d cap = ok (.Err e)) :
    m.math e = .OutOfEnvelope ∧ refused seed.val price.val d.val cap.val := by
  obtain ⟨r, hr, hok, herr⟩ := h.activation_depth_quote_e6 seed price d cap
  rw [hx] at hr
  have hr' := Result.ok_injective hr
  subst hr'
  cases hs : activationDepthQuoteE6 seed.val price.val d.val cap.val with
  | some v =>
    obtain ⟨x, hxe, -⟩ := hok v hs
    cases hxe
  | none =>
    obtain ⟨e', he', hm⟩ := herr hs
    cases he'
    exact ⟨hm, (refused_iff _ _ _ _).mp hs⟩

/-- On every other input `activation_depth_quote_e6` returns the seed's quote value at the low
    price `⌊seed · price · 10^6 / (10^d · 2^64)⌋` credited at 50 % (`⌊value · 5000 / 10000⌋`) and
    capped at the normalized cap; it never panics and never fails an arithmetic check. -/
theorem activation_value {m : Model} (h : Refines m) (seed : Std.U64) (price : Std.U128)
    (d : Std.U8) (cap : Std.U64) (hr : ¬ refused seed.val price.val d.val cap.val) :
    ∃ x, m.activation_depth_quote_e6 seed price d cap = ok (.Ok x) ∧
      x.val = min (seed.val * price.val * 1000000 / (10 ^ d.val * 2 ^ 64) * 5000 / 10000)
        cap.val := by
  obtain ⟨r, hx, hok, -⟩ := h.activation_depth_quote_e6 seed price d cap
  obtain ⟨x, rfl, hxv⟩ := hok _ (accepted hr)
  exact ⟨x, hx, hxv⟩

/-- An accepted activation depth is at most the normalized cap. -/
theorem activation_le_cap {m : Model} (h : Refines m) {seed : Std.U64} {price : Std.U128}
    {d : Std.U8} {cap x : Std.U64}
    (hx : m.activation_depth_quote_e6 seed price d cap = ok (.Ok x)) : x.val ≤ cap.val := by
  obtain ⟨r, hr, hok, herr⟩ := h.activation_depth_quote_e6 seed price d cap
  rw [hx] at hr
  have hr' := Result.ok_injective hr
  subst hr'
  cases hs : activationDepthQuoteE6 seed.val price.val d.val cap.val with
  | some v =>
    obtain ⟨x', hxe, hv⟩ := hok v hs
    cases hxe
    rw [hv]; exact le_cap hs
  | none =>
    obtain ⟨e, he, -⟩ := herr hs
    cases he

/-- An accepted activation depth is at most half the seed's quote value at the low price. -/
theorem activation_le_half_value {m : Model} (h : Refines m) {seed : Std.U64} {price : Std.U128}
    {d : Std.U8} {cap x : Std.U64}
    (hx : m.activation_depth_quote_e6 seed price d cap = ok (.Ok x)) :
    x.val ≤ seed.val * price.val * 1000000 / (10 ^ d.val * 2 ^ 64) / 2 := by
  obtain ⟨r, hr, hok, herr⟩ := h.activation_depth_quote_e6 seed price d cap
  rw [hx] at hr
  have hr' := Result.ok_injective hr
  subst hr'
  cases hs : activationDepthQuoteE6 seed.val price.val d.val cap.val with
  | some v =>
    obtain ⟨x', hxe, hv⟩ := hok v hs
    cases hxe
    rw [hv]; exact le_half_value hs
  | none =>
    obtain ⟨e, he, -⟩ := herr hs
    cases he

/-- The accepted value of `activation_depth_quote_e6` is its specification's. -/
theorem activation_spec {m : Model} (h : Refines m) {seed : Std.U64} {price : Std.U128}
    {d : Std.U8} {cap x : Std.U64}
    (hx : m.activation_depth_quote_e6 seed price d cap = ok (.Ok x)) :
    activationDepthQuoteE6 seed.val price.val d.val cap.val = some x.val := by
  obtain ⟨r, hr, hok, herr⟩ := h.activation_depth_quote_e6 seed price d cap
  rw [hx] at hr
  have hr' := Result.ok_injective hr
  subst hr'
  cases hs : activationDepthQuoteE6 seed.val price.val d.val cap.val with
  | some v =>
    obtain ⟨x', hxe, hv⟩ := hok v hs
    cases hxe
    rw [hv]
  | none =>
    obtain ⟨e, he, -⟩ := herr hs
    cases he

/-- A larger seed, all else equal, never gives a smaller accepted activation depth. -/
theorem activation_mono_seed {m : Model} (h : Refines m) {seed seed' : Std.U64}
    {price : Std.U128} {d : Std.U8} {cap x x' : Std.U64} (hs : seed.val ≤ seed'.val)
    (hx : m.activation_depth_quote_e6 seed price d cap = ok (.Ok x))
    (hx' : m.activation_depth_quote_e6 seed' price d cap = ok (.Ok x')) : x.val ≤ x'.val :=
  mono_seed hs (activation_spec h hx) (activation_spec h hx')

/-- A larger low price, all else equal, never gives a smaller accepted activation depth. -/
theorem activation_mono_price {m : Model} (h : Refines m) {seed : Std.U64}
    {price price' : Std.U128} {d : Std.U8} {cap x x' : Std.U64} (hp : price.val ≤ price'.val)
    (hx : m.activation_depth_quote_e6 seed price d cap = ok (.Ok x))
    (hx' : m.activation_depth_quote_e6 seed price' d cap = ok (.Ok x')) : x.val ≤ x'.val :=
  mono_price hp (activation_spec h hx) (activation_spec h hx')

end Headline.RouteActivation
