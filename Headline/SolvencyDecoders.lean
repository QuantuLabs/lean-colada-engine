/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.SolvencyDecoders

/-!
# Headline theorems on the three field decoders of `MarketSolvencyVNext::decode`

From `Interface.SolvencyDecoders`: `decode_secure_reference`, `decode_closeout_capacity` and
`decode_loss_or_side` (`programs/engine/src/state/accounts.rs:692-759`, program commit 5b65de6c)
return on every input; on an input shorter than 672, 768 and 632 bytes respectively they raise
`InvalidAccountData`, and `decode_loss_or_side` raises it for a nonzero `long_entry_max` without
the side marker. Concrete inputs show each specification decoding a part, answering `None`, and
refusing.

The statements hold of any model that satisfies `Interface.SolvencyDecoders.Refines`; this file
does not establish that the extraction does.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.SolvencyDecoders
open Interface.SolvencyDecoders Spec.SolvencyDecoders Spec.CodecBytes

variable {m : Model}

/-- A function whose answer reads as the error `c` returns an error whose code is `c`. -/
theorem refused {T V E : Type} {code : E → Nat} {x : Result (core.result.Result T E)}
    {f : T → V} {c : Nat} (h : Interface.Refines code x f (.error c)) :
    ∃ e, x = ok (.Err e) ∧ code e = c := by
  obtain ⟨r, hr, hs⟩ := h
  rcases r with v | e
  · simp [Interface.readR] at hs
  · simp only [Interface.readR, Except.error.injEq] at hs
    exact ⟨e, hr, hs⟩

/-- None of the three decoders panics: each returns on every input. -/
theorem decoders_return (h : Refines m) (b : Slice Std.U8) (l : Std.U64) :
    (∃ r, m.decode_secure_reference b = ok r) ∧ (∃ r, m.decode_closeout_capacity b = ok r) ∧
      (∃ r, m.decode_loss_or_side b l = ok r) := by
  obtain ⟨r1, h1, -⟩ := h.decode_secure_reference b
  obtain ⟨r2, h2, -⟩ := h.decode_closeout_capacity b
  obtain ⟨r3, h3, -⟩ := h.decode_loss_or_side b l
  exact ⟨⟨r1, h1⟩, ⟨r2, h2⟩, ⟨r3, h3⟩⟩

/-- On fewer than 672 bytes, `decode_secure_reference` raises `InvalidAccountData`. -/
theorem secure_short (h : Refines m) (b : Slice Std.U8) (hb : b.val.length < 672) :
    ∃ e, m.decode_secure_reference b = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have hs := h.decode_secure_reference b
  unfold secureReference at hs
  rw [ite_eq_left (by rw [List.length_map]; exact hb)] at hs
  exact refused hs

/-- On fewer than 768 bytes, `decode_closeout_capacity` raises `InvalidAccountData`. -/
theorem capacity_short (h : Refines m) (b : Slice Std.U8) (hb : b.val.length < 768) :
    ∃ e, m.decode_closeout_capacity b = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have hs := h.decode_closeout_capacity b
  unfold closeoutCapacity at hs
  rw [ite_eq_left (by rw [List.length_map]; exact hb)] at hs
  exact refused hs

/-- On fewer than 632 bytes, `decode_loss_or_side` raises `InvalidAccountData`. -/
theorem loss_or_side_short (h : Refines m) (b : Slice Std.U8) (l : Std.U64)
    (hb : b.val.length < 632) :
    ∃ e, m.decode_loss_or_side b l = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have hs := h.decode_loss_or_side b l
  unfold lossOrSide at hs
  rw [ite_eq_left (by rw [List.length_map]; exact hb)] at hs
  exact refused hs

/-- Without the side marker at 600, a nonzero `long_entry_max` makes `decode_loss_or_side`
    raise `InvalidAccountData`, whatever else the input holds. -/
theorem loss_or_side_unmarked_max (h : Refines m) (b : Slice Std.U8) (l : Std.U64)
    (hm : seg (b.val.map (·.val)) 600 8 ≠ SIDE_MARKER) (hl : l.val ≠ 0) :
    ∃ e, m.decode_loss_or_side b l = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have hs := h.decode_loss_or_side b l
  unfold lossOrSide at hs
  rw [ite_eq_right hm, ite_eq_left hl, ite_self] at hs
  exact refused hs

/-! ## Witnesses -/

/-- The hypotheses of `secure_short`, `capacity_short` and `loss_or_side_short` hold on the empty
    input: the three decoders raise `InvalidAccountData` on it. -/
theorem decoders_short_witness (h : Refines m) :
    (∃ e, m.decode_secure_reference (Slice.new Std.U8) = ok (.Err e) ∧
        m.code e = INVALID_ACCOUNT_DATA) ∧
      (∃ e, m.decode_closeout_capacity (Slice.new Std.U8) = ok (.Err e) ∧
        m.code e = INVALID_ACCOUNT_DATA) ∧
      (∃ e, m.decode_loss_or_side (Slice.new Std.U8) 0#u64 = ok (.Err e) ∧
        m.code e = INVALID_ACCOUNT_DATA) :=
  ⟨secure_short h _ (by decide), capacity_short h _ (by decide),
    loss_or_side_short h _ _ (by decide)⟩

/-- The hypotheses of `loss_or_side_unmarked_max` hold on the empty input with a
    `long_entry_max` of 1. -/
theorem loss_or_side_unmarked_max_witness (h : Refines m) :
    ∃ e, m.decode_loss_or_side (Slice.new Std.U8) 1#u64 = ok (.Err e) ∧
      m.code e = INVALID_ACCOUNT_DATA :=
  loss_or_side_unmarked_max h _ _ (by decide) (by decide)

/-! ## Concrete inputs -/

set_option maxRecDepth 20000 in
/-- 672 zero bytes: no secure reference. -/
theorem secureReference_zeros : secureReference (zeros 672) = .ok none := by
  rfl

set_option maxRecDepth 20000 in
/-- The lifted marker at 632, then `ref_q32` 5, `slot` 6 and `unix` 7. -/
theorem secureReference_lifted :
    secureReference (zeros 632 ++ LIFTED_MARKER ++ le 16 5 ++ le 8 6 ++ le 8 7) =
      .ok (some ⟨true, 5, 6, 7⟩) := by
  rfl

set_option maxRecDepth 20000 in
/-- `secureReference` refuses 671 bytes. -/
theorem secureReference_rejects_short :
    secureReference (zeros 671) = .error INVALID_ACCOUNT_DATA := by
  rfl

set_option maxRecDepth 20000 in
/-- `secureReference` refuses a nonzero byte at 632 that does not start a marker. -/
theorem secureReference_rejects_unmarked :
    secureReference (zeros 632 ++ [1] ++ zeros 39) = .error INVALID_ACCOUNT_DATA := by
  rfl

set_option maxRecDepth 20000 in
/-- 768 zero bytes: no closeout capacity. -/
theorem closeoutCapacity_zeros : closeoutCapacity (zeros 768) = .ok none := by
  rfl

set_option maxRecDepth 20000 in
/-- The capacity marker at 672, `ready` byte 1, then 1, 2, 3, the hash of 32 bytes 9, and 4. -/
theorem closeoutCapacity_ready :
    closeoutCapacity (zeros 672 ++ CAPACITY_MARKER ++ [1] ++ zeros 7 ++ le 8 1 ++ le 8 2 ++
      le 8 3 ++ List.replicate 32 9 ++ le 8 4 ++ zeros 16) =
      .ok (some ⟨true, 1, 2, 3, List.replicate 32 9, 4⟩) := by
  rfl

set_option maxRecDepth 20000 in
/-- `closeoutCapacity` refuses a `ready` byte of 2. -/
theorem closeoutCapacity_rejects_ready_two :
    closeoutCapacity (zeros 672 ++ CAPACITY_MARKER ++ [2] ++ zeros 87) =
      .error INVALID_ACCOUNT_DATA := by
  rfl

set_option maxRecDepth 20000 in
/-- 632 zero bytes and a zero `long_entry_max`: no funded loss part, no side aggregates. -/
theorem lossOrSide_zeros : lossOrSide (zeros 632) 0 = .ok (none, none) := by
  rfl

set_option maxRecDepth 20000 in
/-- The side marker at 600, then 3 and 4, with `long_entry_max` 5. -/
theorem lossOrSide_side :
    lossOrSide (zeros 600 ++ SIDE_MARKER ++ le 16 3 ++ le 8 4) 5 =
      .ok (none, some ⟨3, 4, 5⟩) := by
  rfl

set_option maxRecDepth 20000 in
/-- `lossOrSide` refuses a `long_entry_max` of 1 without the side marker. -/
theorem lossOrSide_rejects_max : lossOrSide (zeros 632) 1 = .error INVALID_ACCOUNT_DATA := by
  rfl

end Headline.SolvencyDecoders
