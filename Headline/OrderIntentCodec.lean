/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OrderIntentCodec
public import Interface.CodecVals
public import Props.OrderIntentCodec

/-!
# Headline theorems on the extracted codec of the order intent record

Headline theorems on the extracted codec of the order intent record (`state/orders.rs`,
`OrderIntentVNext`, 640 bytes), from `Interface.OrderIntentCodec` and `Props.OrderIntentCodec`.

The theorems take the `Refines` statements of `Interface.OrderIntentCodec` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OrderIntentCodec
open Interface.OrderIntentCodec Interface.CodecVals Spec.OrderIntentCodec

variable {m : Model}

/-- A record that `encode` accepts decodes back to itself: `decode ∘ encode = id`. -/
theorem decode_encode (h : Refines m) {x : m.R} {a : Array Std.U8 640#usize}
    (he : m.encode x = ok (.Ok a)) : m.decode a.to_slice = ok (.Ok x) := by
  have hs := Interface.Refines.ok_spec (h.encode x) he
  unfold Spec.OrderIntentCodec.encode at hs
  split at hs
  · rename_i hv
    replace hs := Except.ok.inj hs
    obtain ⟨r, hr, hrs⟩ := h.decode a.to_slice
    have hval : a.to_slice.val.map (·.val) = bytes (m.view x) := by
      rw [Array.val_to_slice, hs]
    rw [hval, Props.OrderIntentCodec.decode_bytes _ (h.view_fits x) hv] at hrs
    rw [hr]
    cases r with
    | Ok y =>
      simp only [Interface.readR, Except.ok.injEq] at hrs
      rw [h.view_inj _ _ hrs]
    | Err e => simp [Interface.readR] at hrs
  · cases hs

/-- Bytes that `decode` accepts are encoded back to the same bytes: `encode ∘ decode = id`. -/
theorem encode_decode (h : Refines m) {b : Slice Std.U8} {x : m.R}
    (hd : m.decode b = ok (.Ok x)) :
    ∃ a : Array Std.U8 640#usize, m.encode x = ok (.Ok a) ∧ a.val = b.val := by
  have hs := Interface.Refines.ok_spec (h.decode b) hd
  obtain ⟨hv, hbytes⟩ := Props.OrderIntentCodec.bytes_decode _ (vals_bytes b.val) _ hs
  obtain ⟨r, hr, hrs⟩ := h.encode x
  unfold Spec.OrderIntentCodec.encode at hrs
  rw [if_pos hv] at hrs
  cases r with
  | Ok a =>
    simp only [Interface.readR, Except.ok.injEq] at hrs
    exact ⟨a, hr, vals_inj (by rw [hrs, hbytes])⟩
  | Err e => simp [Interface.readR] at hrs

/-- `decode` accepts exactly the bytes that pass its checks (640 bytes, the magic `orderv1_`, the
    version 1, byte 15 and bytes 534..536 and 608..640 zero) and whose fields pass the check of
    `encode`; it then returns the fields read at their offsets. -/
theorem decode_accepts (h : Refines m) (b : Slice Std.U8) (x : m.R) :
    m.decode b = ok (.Ok x) ↔
      (header (b.val.map (·.val)) && valid (fields (b.val.map (·.val)))) = true ∧
        m.view x = fields (b.val.map (·.val)) := by
  obtain ⟨r, hr, hrs⟩ := h.decode b
  rw [hr]
  unfold Spec.OrderIntentCodec.decode at hrs
  constructor
  · intro he
    have he := Result.ok_injective he
    subst he
    split at hrs
    · rename_i hc
      simp only [Interface.readR, Except.ok.injEq] at hrs
      exact ⟨hc, hrs⟩
    · simp [Interface.readR] at hrs
  · rintro ⟨hc, hx⟩
    rw [if_pos hc] at hrs
    cases r with
    | Ok y =>
      simp only [Interface.readR, Except.ok.injEq] at hrs
      rw [h.view_inj _ _ (hrs.trans hx.symm)]
    | Err e => simp [Interface.readR] at hrs

/-- Every refusal of `decode` is `InvalidAccountData`; `decode` never panics. -/
theorem decode_refuses (h : Refines m) (b : Slice Std.U8) (e : m.E)
    (he : m.decode b = ok (.Err e)) : m.code e = INVALID_ACCOUNT_DATA := by
  have hs := Interface.Refines.err_spec (h.decode b) he
  exact Props.OrderIntentCodec.decode_error _ _ hs

/-- `encode` refuses exactly the records that fail one of its four checks
    (`Spec.OrderIntentCodec.fieldsOk`, `nonceRefused`, `reservationRefused`, `triggerRefused`), with
    `InvalidAccountData`. -/
theorem encode_refuses (h : Refines m) (x : m.R) :
    (∃ e, m.encode x = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA) ↔
      valid (m.view x) = false := by
  obtain ⟨r, hr, hrs⟩ := h.encode x
  rw [hr]
  unfold Spec.OrderIntentCodec.encode at hrs
  cases hv : valid (m.view x) <;> rw [hv] at hrs <;> cases r <;>
    simp_all [Interface.readR]

end Headline.OrderIntentCodec
