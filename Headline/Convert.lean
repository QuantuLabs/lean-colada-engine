/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Convert

/-!
# Headline theorems on the four extracted `convert` functions that do not use `U256`

Headline theorems on the four extracted `convert` functions that do not use `U256`, from
`Interface.Convert` and the specifications of `Spec/ConvertM.lean`.

Rust source: `convert.rs` under `programs/engine/src` at commit 8f7606dd, as `Interface.Convert`
gives it.

The theorems take the `Refines` statements of `Interface.Convert` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Convert
open Interface.Convert ColadaEngineM RealSpec.ConvertM

variable {m : Model}

/-- An answer that reads as `.ok w` is an `Ok` whose value reads as `w`. -/
theorem read_ok {T V : Type} {f : T → V} {x : core.result.Result T m.ME} {w : V}
    (h : m.read f x = .ok w) : ∃ v, x = .Ok v ∧ f v = w := by
  cases x with
  | Ok v => exact ⟨v, rfl, by simpa [Model.read] using h⟩
  | Err e => simp [Model.read] at h

/-- Two answers of `compose_dispersion_bps` that read the same are the same answer. -/
theorem read_inj (h : Refines m) {x y : core.result.Result Std.U16 m.ME}
    (hxy : m.read (·.val) x = m.read (·.val) y) : x = y := by
  cases x with
  | Ok a =>
    cases y with
    | Ok b =>
      simp only [Model.read, Except.ok.injEq] at hxy
      rw [UScalar.eq_of_val_eq hxy]
    | Err e => simp [Model.read] at hxy
  | Err e =>
    cases y with
    | Ok b => simp [Model.read] at hxy
    | Err e' =>
      simp only [Model.read, Except.error.injEq] at hxy
      rw [h.math_inj e e' hxy]

/-- When `compose_dispersion_bps` answers `v`, `v` is at least the sum of the two dispersions and
    at most 10000 bps. -/
theorem compose_dispersion_bounds (h : Refines m) {l r v : Std.U16}
    (hx : m.compose_dispersion_bps l r = ok (.Ok v)) :
    l.val + r.val ≤ v.val ∧ v.val ≤ 10000 := by
  obtain ⟨x, hx', hr⟩ := h.compose_dispersion_bps l r
  rw [hx] at hx'
  cases Result.ok_injective hx'
  exact composeDispersion_ok hr.symm

/-- `compose_dispersion_bps` does not depend on the order of its arguments. -/
theorem compose_dispersion_comm (h : Refines m) (l r : Std.U16) :
    m.compose_dispersion_bps l r = m.compose_dispersion_bps r l := by
  obtain ⟨x, hx, hrx⟩ := h.compose_dispersion_bps l r
  obtain ⟨y, hy, hry⟩ := h.compose_dispersion_bps r l
  rw [hx, hy, read_inj (x := x) (y := y) h (by rw [hrx, hry, composeDispersion_comm])]

/-- Composing a zero dispersion with a dispersion `r` of at most 10000 bps answers `r`. -/
theorem compose_dispersion_zero (h : Refines m) (r : Std.U16) (hr : r.val ≤ 10000) :
    ∃ v, m.compose_dispersion_bps 0#u16 r = ok (.Ok v) ∧ v.val = r.val := by
  obtain ⟨x, hx, hrx⟩ := h.compose_dispersion_bps 0#u16 r
  have h0 : (0#u16 : Std.U16).val = 0 := rfl
  rw [h0, composeDispersion_zero r.val hr] at hrx
  obtain ⟨v, rfl, hv⟩ := read_ok hrx
  exact ⟨v, hx, hv⟩

/-- When `checked_price_bounds` answers a band, it is the band `[lo, hi]` and `0 < lo ≤ hi`. -/
theorem checked_price_bounds_ok (h : Refines m) {lo hi : Std.U128} {b : m.PB}
    (hx : m.checked_price_bounds lo hi = ok (.Ok b)) :
    (m.p_lo b).val = lo.val ∧ (m.p_hi b).val = hi.val ∧ 0 < lo.val ∧ lo.val ≤ hi.val := by
  obtain ⟨x, hx', hr⟩ := h.checked_price_bounds lo hi
  rw [hx] at hx'
  cases Result.ok_injective hx'
  unfold checkedPriceBounds at hr
  simp only [Model.read, Model.bounds] at hr
  split at hr
  · cases hr
  · split at hr
    · cases hr
    · simp only [Except.ok.injEq, PriceBoundsQ64.mk.injEq] at hr
      omega

/-- `checked_price_bounds` accepts exactly the bands with `0 < lo ≤ hi`. -/
theorem checked_price_bounds_accepts (h : Refines m) (lo hi : Std.U128) :
    (∃ b, m.checked_price_bounds lo hi = ok (.Ok b)) ↔ 0 < lo.val ∧ lo.val ≤ hi.val := by
  constructor
  · rintro ⟨b, hb⟩
    exact (checked_price_bounds_ok h hb).2.2
  · intro hc
    obtain ⟨x, hx, hr⟩ := h.checked_price_bounds lo hi
    unfold checkedPriceBounds at hr
    rw [if_neg (show ¬ (lo.val = 0 ∨ hi.val = 0) by omega),
      if_neg (show ¬ lo.val > hi.val by omega)] at hr
    obtain ⟨v, rfl, -⟩ := read_ok hr
    exact ⟨v, hx⟩

/-- `collateralScale d` is `10 ^ d` for `6 ≤ d ≤ 9` and `InvalidDecimals` otherwise. -/
theorem collateralScale_eq (n : Nat) :
    collateralScale n = if 6 ≤ n ∧ n ≤ 9 then .ok (10 ^ n) else .error .invalidDecimals := by
  by_cases h6 : n = 6
  · subst h6; rfl
  by_cases h7 : n = 7
  · subst h7; rfl
  by_cases h8 : n = 8
  · subst h8; rfl
  by_cases h9 : n = 9
  · subst h9; rfl
  rw [if_neg (show ¬ (6 ≤ n ∧ n ≤ 9) by omega)]
  unfold collateralScale
  split <;> simp_all

/-- When `collateral_scale` answers `s`, the decimals are 6 to 9 and `s = 10 ^ decimals`, the atoms
    in one whole token. -/
theorem collateral_scale_ok (h : Refines m) {d : Std.U8} {s : Std.U64}
    (hx : m.collateral_scale d = ok (.Ok s)) :
    6 ≤ d.val ∧ d.val ≤ 9 ∧ s.val = 10 ^ d.val := by
  obtain ⟨x, hx', hr⟩ := h.collateral_scale d
  rw [hx] at hx'
  cases Result.ok_injective hx'
  rw [collateralScale_eq] at hr
  split at hr
  · rename_i hd
    simp only [Model.read, Except.ok.injEq] at hr
    exact ⟨hd.1, hd.2, hr⟩
  · simp [Model.read] at hr

/-- Outside 6 to 9 decimals, `collateral_scale` answers `InvalidDecimals`. -/
theorem collateral_scale_refuses (h : Refines m) (d : Std.U8) (hd : ¬ (6 ≤ d.val ∧ d.val ≤ 9)) :
    ∃ e, m.collateral_scale d = ok (.Err e) ∧ m.math e = .invalidDecimals := by
  obtain ⟨x, hx, hr⟩ := h.collateral_scale d
  rw [collateralScale_eq, if_neg hd] at hr
  cases x with
  | Ok v => simp [Model.read] at hr
  | Err e => exact ⟨e, hx, by simpa [Model.read] using hr⟩

end Headline.Convert
