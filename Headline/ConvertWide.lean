/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.ConvertWide
public import Props.ConvertWide

/-!
# Headline theorems on the `convert` functions that go through `U256` and the secure fills

Headline theorems on the extracted `convert` functions that go through `U256` and on the two
secure fills, from `Interface.ConvertWide` and the closed forms of `Props/ConvertWide.lean` and
`Spec/SecureFillM.lean`: a debit is the exact amount rounded up, a payout and a quote value the
exact amount rounded down, never a wrapped value; each refusal with its condition.

Rust source: `convert.rs`, `secure.rs` and `math.rs` under `programs/engine/src` at commit d8a4d29f,
as `Interface.ConvertWide` gives it.

The theorems take the `Refines` statements of `Interface.ConvertWide` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.ConvertWide
open Interface.ConvertWide ColadaEngineM ColadaEngineM.Convert RealSpec.ConvertWide
open RealSpec.SecureFillM
open Interface.U256 (value)

variable {m : Model}

/-- An answer that reads as `.ok w` is an `Ok` whose value reads as `w`. -/
theorem read_ok {T V : Type} {f : T → V} {x : core.result.Result T m.ME} {w : V}
    (h : m.read f x = .ok w) : ∃ v, x = .Ok v ∧ f v = w := by
  cases x with
  | Ok v => exact ⟨v, rfl, by simpa [Model.read] using h⟩
  | Err e => simp [Model.read] at h

/-- An answer that reads as `.error e` is an `Err` whose error reads as `e`. -/
theorem read_err {T V : Type} {f : T → V} {x : core.result.Result T m.ME} {e : MathError}
    (h : m.read f x = .error e) : ∃ e', x = .Err e' ∧ m.math e' = e := by
  cases x with
  | Ok v => simp [Model.read] at h
  | Err e' => exact ⟨e', rfl, by simpa [Model.read] using h⟩

theorem u128_le (p : Std.U128) : p.val ≤ U128_MAX := by
  have h := p.hBounds; simp only [UScalarTy.numBits] at h; unfold U128_MAX; omega

theorem u64_le (p : Std.U64) : p.val ≤ U64_MAX := by
  have h := p.hBounds; simp only [UScalarTy.numBits] at h; unfold U64_MAX; omega

theorem bounds_pLo (pr : m.PB) : (m.bounds pr).pLo = (m.p_lo pr).val := rfl

/-- Outside 6 to 9 decimals the scale is refused with `InvalidDecimals`. -/
theorem scale_err {d : Nat} (hd : d < 6 ∨ 9 < d) : collateralScale d = .error .invalidDecimals := by
  rcases scale_cases d with ⟨h, -⟩ | ⟨s, -, h6, h9⟩
  · exact h
  · omega

/-! ### `atoms_debit_ceil_wide` -/

/-- A debit is the exact amount rounded up: for decimals with a scale `s`, a nonzero price and a
    quote below the envelope (`quote · s < 2^192`), the answer `w` is the least number of atoms
    whose value at the price covers the quote: `quote · s · 2^64 ≤ w · price · 10^6`, and one atom
    less does not. -/
theorem debit_rounds_up (h : Refines m) {q : W} {p : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hz : p.val ≠ 0) (hq : value q * s < 2 ^ 192) :
    ∃ w, m.atoms_debit_ceil_wide q p d = ok (.Ok w) ∧
      value q * s * Q64 ≤ value w * (p.val * E6) ∧
      value w * (p.val * E6) < value q * s * Q64 + p.val * E6 := by
  obtain ⟨x, hx, hr⟩ := h.atoms_debit_ceil_wide q p d
  rw [atomsDebitCeilWide_ok (u128_le p) hs hz hq] at hr
  obtain ⟨w, rfl, hw⟩ := read_ok hr
  refine ⟨w, hx, ?_⟩
  rw [hw]
  exact ceilDiv_spec (Nat.mul_pos (Nat.pos_of_ne_zero hz) e6_pos)

/-- Refused with `InvalidDecimals` outside 6 to 9 decimals. -/
theorem debit_invalid_decimals (h : Refines m) (q : W) (p : Std.U128) {d : Std.U8}
    (hd : d.val < 6 ∨ 9 < d.val) :
    ∃ e, m.atoms_debit_ceil_wide q p d = ok (.Err e) ∧ m.math e = .invalidDecimals := by
  obtain ⟨x, hx, hr⟩ := h.atoms_debit_ceil_wide q p d
  rw [atomsDebitCeilWide_err (atomRatioWide_dec (scale_err hd))] at hr
  obtain ⟨e, rfl, he⟩ := read_err hr
  exact ⟨e, hx, he⟩

/-- Refused with `ZeroPrice` for a zero price. -/
theorem debit_zero_price (h : Refines m) (q : W) {p : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hz : p.val = 0) :
    ∃ e, m.atoms_debit_ceil_wide q p d = ok (.Err e) ∧ m.math e = .zeroPrice := by
  obtain ⟨x, hx, hr⟩ := h.atoms_debit_ceil_wide q p d
  rw [hz, atomsDebitCeilWide_err (atomRatioWide_zero hs)] at hr
  obtain ⟨e, rfl, he⟩ := read_err hr
  exact ⟨e, hx, he⟩

/-- Refused with `OutOfEnvelope` from `quote · s ≥ 2^192` on. -/
theorem debit_out_of_envelope (h : Refines m) {q : W} {p : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hz : p.val ≠ 0) (hq : 2 ^ 192 ≤ value q * s) :
    ∃ e, m.atoms_debit_ceil_wide q p d = ok (.Err e) ∧ m.math e = .outOfEnvelope := by
  obtain ⟨x, hx, hr⟩ := h.atoms_debit_ceil_wide q p d
  rw [atomsDebitCeilWide_err (atomRatioWide_env hs hz (Nat.not_lt.mpr hq))] at hr
  obtain ⟨e, rfl, he⟩ := read_err hr
  exact ⟨e, hx, he⟩

/-! ### `atoms_payout_floor_wide` -/

/-- A payout is the exact amount rounded down: under the same conditions, the answer `w` is the
    largest number of atoms whose value at the price does not exceed the quote. -/
theorem payout_rounds_down (h : Refines m) {q : W} {p : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hz : p.val ≠ 0) (hq : value q * s < 2 ^ 192) :
    ∃ w, m.atoms_payout_floor_wide q p d = ok (.Ok w) ∧
      value w * (p.val * E6) ≤ value q * s * Q64 ∧
      value q * s * Q64 < (value w + 1) * (p.val * E6) := by
  obtain ⟨x, hx, hr⟩ := h.atoms_payout_floor_wide q p d
  rw [atomsPayoutFloorWide_ok (u128_le p) hs hz hq] at hr
  obtain ⟨w, rfl, hw⟩ := read_ok hr
  refine ⟨w, hx, ?_⟩
  rw [hw]
  exact floor_spec (Nat.mul_pos (Nat.pos_of_ne_zero hz) e6_pos)

/-- Refused with `InvalidDecimals` outside 6 to 9 decimals. -/
theorem payout_invalid_decimals (h : Refines m) (q : W) (p : Std.U128) {d : Std.U8}
    (hd : d.val < 6 ∨ 9 < d.val) :
    ∃ e, m.atoms_payout_floor_wide q p d = ok (.Err e) ∧ m.math e = .invalidDecimals := by
  obtain ⟨x, hx, hr⟩ := h.atoms_payout_floor_wide q p d
  rw [atomsPayoutFloorWide_err (atomRatioWide_dec (scale_err hd))] at hr
  obtain ⟨e, rfl, he⟩ := read_err hr
  exact ⟨e, hx, he⟩

/-- Refused with `ZeroPrice` for a zero price. -/
theorem payout_zero_price (h : Refines m) (q : W) {p : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hz : p.val = 0) :
    ∃ e, m.atoms_payout_floor_wide q p d = ok (.Err e) ∧ m.math e = .zeroPrice := by
  obtain ⟨x, hx, hr⟩ := h.atoms_payout_floor_wide q p d
  rw [hz, atomsPayoutFloorWide_err (atomRatioWide_zero hs)] at hr
  obtain ⟨e, rfl, he⟩ := read_err hr
  exact ⟨e, hx, he⟩

/-- Refused with `OutOfEnvelope` from `quote · s ≥ 2^192` on. -/
theorem payout_out_of_envelope (h : Refines m) {q : W} {p : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hz : p.val ≠ 0) (hq : 2 ^ 192 ≤ value q * s) :
    ∃ e, m.atoms_payout_floor_wide q p d = ok (.Err e) ∧ m.math e = .outOfEnvelope := by
  obtain ⟨x, hx, hr⟩ := h.atoms_payout_floor_wide q p d
  rw [atomsPayoutFloorWide_err (atomRatioWide_env hs hz (Nat.not_lt.mpr hq))] at hr
  obtain ⟨e, rfl, he⟩ := read_err hr
  exact ⟨e, hx, he⟩

/-! ### `quote_e6_floor_wide` and `credited_quote_e6_wide` -/

/-- A quote value is the exact amount rounded down: for decimals with a scale `s` and a nonzero
    price, the answer `w` is `⌊atoms · price · 10^6 / (s · 2^64)⌋`; a `u64` amount at a `u128`
    price never leaves the envelope. -/
theorem quote_rounds_down (h : Refines m) (atoms : Std.U64) {p : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hz : p.val ≠ 0) :
    ∃ w, m.quote_e6_floor_wide atoms p d = ok (.Ok w) ∧
      value w * (s * Q64) ≤ atoms.val * p.val * E6 ∧
      atoms.val * p.val * E6 < (value w + 1) * (s * Q64) := by
  obtain ⟨x, hx, hr⟩ := h.quote_e6_floor_wide atoms p d
  rw [quoteE6FloorWide_ok (u64_le atoms) (u128_le p) hs hz] at hr
  obtain ⟨w, rfl, hw⟩ := read_ok hr
  refine ⟨w, hx, ?_⟩
  rw [hw]
  exact floor_spec (Nat.mul_pos (scale_bounds hs).1 q64_pos)

/-- Refused with `InvalidDecimals` outside 6 to 9 decimals. -/
theorem quote_invalid_decimals (h : Refines m) (atoms : Std.U64) (p : Std.U128) {d : Std.U8}
    (hd : d.val < 6 ∨ 9 < d.val) :
    ∃ e, m.quote_e6_floor_wide atoms p d = ok (.Err e) ∧ m.math e = .invalidDecimals := by
  obtain ⟨x, hx, hr⟩ := h.quote_e6_floor_wide atoms p d
  rw [quoteE6FloorWide_dec (scale_err hd)] at hr
  obtain ⟨e, rfl, he⟩ := read_err hr
  exact ⟨e, hx, he⟩

/-- Refused with `ZeroPrice` for a zero price. -/
theorem quote_zero_price (h : Refines m) (atoms : Std.U64) {p : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hz : p.val = 0) :
    ∃ e, m.quote_e6_floor_wide atoms p d = ok (.Err e) ∧ m.math e = .zeroPrice := by
  obtain ⟨x, hx, hr⟩ := h.quote_e6_floor_wide atoms p d
  rw [hz, quoteE6FloorWide_zero hs] at hr
  obtain ⟨e, rfl, he⟩ := read_err hr
  exact ⟨e, hx, he⟩

/-- The credited value is the quote value rounded down, then multiplied by 5000/10000 and rounded
    down; never refused for decimals with a scale and a nonzero price. -/
theorem credited_value (h : Refines m) (atoms : Std.U64) {p : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hz : p.val ≠ 0) :
    ∃ w, m.credited_quote_e6_wide atoms p d = ok (.Ok w) ∧
      value w = atoms.val * p.val * E6 / (s * Q64) * CF_BPS / BPS := by
  obtain ⟨x, hx, hr⟩ := h.credited_quote_e6_wide atoms p d
  rw [creditedQuoteE6Wide_ok (u64_le atoms) (u128_le p) hs hz] at hr
  obtain ⟨w, rfl, hw⟩ := read_ok hr
  exact ⟨w, hx, hw⟩

/-- `cap_quote_wide` answers the smaller of the value and the cap, for every value. -/
theorem cap_min (h : Refines m) (v : W) (cap : Std.U64) :
    ∃ c, m.cap_quote_wide v cap = ok c ∧ c.val = min (value v) cap.val := by
  obtain ⟨c, hc, hv⟩ := h.cap_quote_wide v cap
  exact ⟨c, hc, by rw [hv, capQuoteWide_min (u64_le cap)]⟩

/-! ### `open_pre_haircut_requirement` -/

/-- The pre-haircut requirement is twice the initial margin. -/
theorem openRequired_eq (im : Nat) : openRequired im = 2 * im := by
  unfold openRequired ceilDiv BPS CF_BPS; omega

/-- For decimals with a scale `s` and a nonzero low price, when the atoms of the requirement (the
    requirement at the low price, rounded up) are at most the free atoms: the answer is the
    requirement and these atoms. -/
theorem open_ok (h : Refines m) {im : Std.U64} {pr : m.PB} {d : Std.U8} {free : Std.U64} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hz : (m.p_lo pr).val ≠ 0)
    (ha : openAtoms im.val s (m.p_lo pr).val ≤ free.val) :
    ∃ o, m.open_pre_haircut_requirement im pr d free = ok (.Ok o) ∧
      value (m.required_pre_haircut_quote_e6_wide o) = 2 * im.val ∧
      (m.required_allocation_atoms o).val = openAtoms im.val s (m.p_lo pr).val := by
  obtain ⟨x, hx, hr⟩ := h.open_pre_haircut_requirement im pr d free
  have hf := u64_le free
  rw [openPre_eq (prices := m.bounds pr) (u64_le im) (u128_le (m.p_lo pr)) hz hs, bounds_pLo,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_trans ha hf)), ite_eq_right (Nat.not_lt.mpr ha)] at hr
  obtain ⟨o, rfl, ho⟩ := read_ok hr
  simp only [Model.openReq, OpenRequirement.mk.injEq] at ho
  exact ⟨o, hx, by rw [ho.1, openRequired_eq], ho.2⟩

/-- Refused with `InsufficientFreeAtoms` when the atoms of the requirement are above the free
    atoms and fit in `u64`, with `InvalidNarrowing` above `u64`. -/
theorem open_refused (h : Refines m) {im : Std.U64} {pr : m.PB} {d : Std.U8} {free : Std.U64}
    {s : Nat} (hs : collateralScale d.val = .ok s) (hz : (m.p_lo pr).val ≠ 0)
    (ha : free.val < openAtoms im.val s (m.p_lo pr).val) :
    ∃ e, m.open_pre_haircut_requirement im pr d free = ok (.Err e) ∧
      (openAtoms im.val s (m.p_lo pr).val ≤ U64_MAX → m.math e = .insufficientFreeAtoms) ∧
      (U64_MAX < openAtoms im.val s (m.p_lo pr).val → m.math e = .invalidNarrowing) := by
  obtain ⟨x, hx, hr⟩ := h.open_pre_haircut_requirement im pr d free
  rw [openPre_eq (prices := m.bounds pr) (u64_le im) (u128_le (m.p_lo pr)) hz hs, bounds_pLo] at hr
  by_cases hn : U64_MAX < openAtoms im.val s (m.p_lo pr).val
  · rw [ite_eq_left hn] at hr
    obtain ⟨e, rfl, he⟩ := read_err hr
    exact ⟨e, hx, fun h' => absurd hn (Nat.not_lt.mpr h'), fun _ => he⟩
  · rw [ite_eq_right hn, ite_eq_left ha] at hr
    obtain ⟨e, rfl, he⟩ := read_err hr
    exact ⟨e, hx, fun _ => he, fun h' => absurd h' hn⟩

/-! ### `final_debit_partition` -/

/-- For decimals with a scale `s` and a nonzero low price: the theoretical debit is the loss
    converted at the low price, rounded up; the atoms debited are the smaller of it and the
    eligible atoms; the covered and uncovered losses add up to the loss; when the debit fits in
    the eligible atoms, nothing is uncovered. -/
theorem final_partition (h : Refines m) (loss : Std.U64) {pr : m.PB} {d : Std.U8} (el : Std.U64)
    {s : Nat} (hs : collateralScale d.val = .ok s) (hz : (m.p_lo pr).val ≠ 0) :
    ∃ f, m.final_debit_partition loss pr d el = ok (.Ok f) ∧
      value (m.theoretical_debit_atoms_wide f) =
        ceilDiv (loss.val * s * Q64) ((m.p_lo pr).val * E6) ∧
      (m.debited_atoms f).val = min (value (m.theoretical_debit_atoms_wide f)) el.val ∧
      (m.covered_loss_quote_e6 f).val + (m.uncovered_loss_quote_e6 f).val = loss.val ∧
      (value (m.theoretical_debit_atoms_wide f) ≤ el.val →
        (m.uncovered_loss_quote_e6 f).val = 0) := by
  obtain ⟨x, hx, hr⟩ := h.final_debit_partition loss pr d el
  by_cases hfit : ceilDiv (loss.val * s * Q64) ((m.p_lo pr).val * E6) ≤ el.val
  · rw [finalDebit_full (prices := m.bounds pr) (u64_le loss) (u64_le el) (u128_le (m.p_lo pr))
      hz hs hfit, bounds_pLo] at hr
    obtain ⟨f, rfl, hf⟩ := read_ok hr
    simp only [Model.partition, FinalDebitPartition.mk.injEq] at hf
    obtain ⟨h1, h2, h3, h4⟩ := hf
    refine ⟨f, hx, h1, ?_, ?_, fun _ => h4⟩
    · rw [h2, h1, Nat.min_eq_left hfit]
    · rw [h3, h4, Nat.add_zero]
  · have hlt : el.val < ceilDiv (loss.val * s * Q64) ((m.p_lo pr).val * E6) := Nat.lt_of_not_le hfit
    rw [finalDebit_partial (prices := m.bounds pr) (u64_le loss) (u64_le el) (u128_le (m.p_lo pr))
      hz hs hlt, bounds_pLo] at hr
    obtain ⟨f, rfl, hf⟩ := read_ok hr
    simp only [Model.partition, FinalDebitPartition.mk.injEq] at hf
    obtain ⟨h1, h2, h3, h4⟩ := hf
    refine ⟨f, hx, h1, ?_, ?_, fun h' => absurd (h1 ▸ h') hfit⟩
    · rw [h2, h1, Nat.min_eq_right (Nat.le_of_lt hlt)]
    · rw [h3, h4]
      exact Nat.add_sub_cancel' (Nat.min_le_right _ _)

/-! ### `compose_confidence_bps` -/

/-- For `0 < lower ≤ point ≤ upper`, the answer is the half-width of the band in bps of `point`,
    rounded up, when it is at most 65535. -/
theorem compose_ok (h : Refines m) {point lower upper : Std.U128}
    (h0 : 0 < lower.val) (h1 : lower.val ≤ point.val) (h2 : point.val ≤ upper.val)
    (hb : ceilDiv (max (point.val - lower.val) (upper.val - point.val) * BPS) point.val ≤ 65535) :
    ∃ v, m.compose_confidence_bps point lower upper = ok (.Ok v) ∧
      v.val = ceilDiv (max (point.val - lower.val) (upper.val - point.val) * BPS) point.val := by
  obtain ⟨x, hx, hr⟩ := h.compose_confidence_bps point lower upper
  rw [composeConfidence_ok (u128_le upper) h0 h1 h2, ite_eq_right (Nat.not_lt.mpr hb)] at hr
  obtain ⟨v, rfl, hv⟩ := read_ok hr
  exact ⟨v, hx, hv⟩

/-- Refused with `InvertedPriceBounds` unless `0 < lower ≤ point ≤ upper`. -/
theorem compose_inverted (h : Refines m) {point lower upper : Std.U128}
    (hc : point.val = 0 ∨ lower.val = 0 ∨ lower.val > point.val ∨ point.val > upper.val) :
    ∃ e, m.compose_confidence_bps point lower upper = ok (.Err e) ∧
      m.math e = .invertedPriceBounds := by
  obtain ⟨x, hx, hr⟩ := h.compose_confidence_bps point lower upper
  rw [composeConfidence_inv hc] at hr
  obtain ⟨e, rfl, he⟩ := read_err hr
  exact ⟨e, hx, he⟩

/-- Refused with `OutOfEnvelope` when the half-width is above 65535 bps. -/
theorem compose_out_of_envelope (h : Refines m) {point lower upper : Std.U128}
    (h0 : 0 < lower.val) (h1 : lower.val ≤ point.val) (h2 : point.val ≤ upper.val)
    (hb : 65535 < ceilDiv (max (point.val - lower.val) (upper.val - point.val) * BPS) point.val) :
    ∃ e, m.compose_confidence_bps point lower upper = ok (.Err e) ∧
      m.math e = .outOfEnvelope := by
  obtain ⟨x, hx, hr⟩ := h.compose_confidence_bps point lower upper
  rw [composeConfidence_ok (u128_le upper) h0 h1 h2, ite_eq_left hb] at hr
  obtain ⟨e, rfl, he⟩ := read_err hr
  exact ⟨e, hx, he⟩

/-! ### The secure fills -/

/-- A checked buy fill that answers `v`: `v` is at least the oracle price, `v · 2^32` at least the
    reference, and `v` pays at least the quote rescaled to the worse of the two. -/
theorem checked_buy_bounds (h : Refines m) {x p : Std.U64} {ref : Std.U128} {v : Std.U64}
    (hx : m.checked_secure_fill x p ref true = ok (.Ok v)) :
    p.val ≤ v.val ∧ ref.val ≤ v.val * 2 ^ 32 ∧
      max (p.val * 2 ^ 32) ref.val * x.val ≤ v.val * (max p.val 1 * 2 ^ 32) ∧
      (0 < p.val → x.val ≤ v.val) := by
  obtain ⟨r, hr, hrs⟩ := h.checked_secure_fill x p ref true
  rw [hx] at hr
  cases Result.ok_injective hr
  have e : checkedFill x.val p.val ref.val true = .ok v.val := hrs.symm
  exact checkedFill_buy e

/-- A checked sell fill that answers `v`: `v` is at least 1, and either 1 or at most the oracle
    price, `v · 2^32` at most the reference, at most the quote and at most the quote rescaled to
    the worse of the two. -/
theorem checked_sell_bounds (h : Refines m) {x p : Std.U64} {ref : Std.U128} {v : Std.U64}
    (hx : m.checked_secure_fill x p ref false = ok (.Ok v)) :
    1 ≤ v.val ∧ (v.val = 1 ∨ (v.val ≤ p.val ∧ v.val * 2 ^ 32 ≤ ref.val ∧ v.val ≤ x.val ∧
      v.val * (max p.val 1 * 2 ^ 32) ≤ min (p.val * 2 ^ 32) ref.val * x.val)) := by
  obtain ⟨r, hr, hrs⟩ := h.checked_secure_fill x p ref false
  rw [hx] at hr
  cases Result.ok_injective hr
  have e : checkedFill x.val p.val ref.val false = .ok v.val := hrs.symm
  exact checkedFill_sell e

/-- `secure_fill` answers what `checked_secure_fill` answers when the checked one succeeds. -/
theorem fill_agrees (h : Refines m) {x p : Std.U64} {ref : Std.U128} {buy : Bool} {v : Std.U64}
    (hx : m.checked_secure_fill x p ref buy = ok (.Ok v)) :
    ∃ w, m.secure_fill x p ref buy = ok w ∧ w.val = v.val := by
  obtain ⟨r, hr, hrs⟩ := h.checked_secure_fill x p ref buy
  rw [hx] at hr
  cases Result.ok_injective hr
  have e : checkedFill x.val p.val ref.val buy = .ok v.val := hrs.symm
  obtain ⟨w, hw, hwv⟩ := h.secure_fill x p ref buy
  exact ⟨w, hw, by rw [hwv]; exact fill_eq_checked _ _ _ _ _ e⟩

/-- When the checked buy fill refuses, `secure_fill` answers `u64::MAX`. -/
theorem fill_buy_saturates (h : Refines m) {x p : Std.U64} {ref : Std.U128} {e : m.ME}
    (hx : m.checked_secure_fill x p ref true = ok (.Err e)) :
    ∃ w, m.secure_fill x p ref true = ok w ∧ w.val = U64_MAX := by
  obtain ⟨r, hr, hrs⟩ := h.checked_secure_fill x p ref true
  rw [hx] at hr
  cases Result.ok_injective hr
  have e' : checkedFill x.val p.val ref.val true = .error (m.math e) := hrs.symm
  obtain ⟨w, hw, hwv⟩ := h.secure_fill x p ref true
  exact ⟨w, hw, by rw [hwv]; exact checkedFill_buy_error e'⟩

/-- When the checked sell fill refuses, `secure_fill` answers 1 or `u64::MAX`. -/
theorem fill_sell_saturates (h : Refines m) {x p : Std.U64} {ref : Std.U128} {e : m.ME}
    (hx : m.checked_secure_fill x p ref false = ok (.Err e)) :
    ∃ w, m.secure_fill x p ref false = ok w ∧ (w.val = 1 ∨ w.val = U64_MAX) := by
  obtain ⟨r, hr, hrs⟩ := h.checked_secure_fill x p ref false
  rw [hx] at hr
  cases Result.ok_injective hr
  have e' : checkedFill x.val p.val ref.val false = .error (m.math e) := hrs.symm
  obtain ⟨w, hw, hwv⟩ := h.secure_fill x p ref false
  exact ⟨w, hw, by rw [hwv]; exact checkedFill_sell_error e'⟩

end Headline.ConvertWide
