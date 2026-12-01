/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CrossBucketCodec
public import Interface.CodecVals
public import Props.CrossBucketCodec

/-!
# Headline theorems on the extracted codec of the cross bucket record

Headline theorems on the extracted codec of the cross bucket record (`state/cross.rs`,
`CrossBucketVNext`, 256 bytes), from `Interface.CrossBucketCodec` and `Props.CrossBucketCodec`.

The theorems take the `Refines` statements of `Interface.CrossBucketCodec` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.CrossBucketCodec
open Interface.CrossBucketCodec Interface.CodecVals Spec.CrossBucketCodec

variable {m : Model}

/-- A record that `encode` accepts decodes back to itself: `decode ∘ encode = id`. -/
theorem decode_encode (h : Refines m) {x : m.R} {a : Array Std.U8 256#usize}
    (he : m.encode x = ok (.Ok a)) : m.decode a.to_slice = ok (.Ok x) := by
  have hs := Interface.Refines.ok_spec (h.encode x) he
  unfold Spec.CrossBucketCodec.encode at hs
  split at hs
  · rename_i hv
    injection hs with hs
    obtain ⟨r, hr, hrs⟩ := h.decode a.to_slice
    have hval : a.to_slice.val.map (·.val) = bytes (m.view x) := by
      rw [Array.val_to_slice, hs]
    rw [hval, Props.CrossBucketCodec.decode_bytes _ (h.view_fits x) hv] at hrs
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
    ∃ a : Array Std.U8 256#usize, m.encode x = ok (.Ok a) ∧ a.val = b.val := by
  have hs := Interface.Refines.ok_spec (h.decode b) hd
  obtain ⟨hv, hbytes⟩ := Props.CrossBucketCodec.bytes_decode _ (vals_bytes b.val) _ hs
  obtain ⟨r, hr, hrs⟩ := h.encode x
  unfold Spec.CrossBucketCodec.encode at hrs
  rw [if_pos hv] at hrs
  cases r with
  | Ok a =>
    simp only [Interface.readR, Except.ok.injEq] at hrs
    exact ⟨a, hr, vals_inj (by rw [hrs, hbytes])⟩
  | Err e => simp [Interface.readR] at hrs

/-- `decode` accepts exactly the bytes that pass its checks (256 bytes, the magic `xcrsbv10`, the
    version 1, bytes 12..16 and 208..256 zero) and whose fields pass the check of `encode`; it then
    returns the fields read at their offsets. -/
theorem decode_accepts (h : Refines m) (b : Slice Std.U8) (x : m.R) :
    m.decode b = ok (.Ok x) ↔
      (header (b.val.map (·.val)) && valid (fields (b.val.map (·.val)))) = true ∧
        m.view x = fields (b.val.map (·.val)) := by
  obtain ⟨r, hr, hrs⟩ := h.decode b
  rw [hr]
  unfold Spec.CrossBucketCodec.decode at hrs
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
  exact Props.CrossBucketCodec.decode_error _ _ hs

/-- `encode` refuses exactly the records whose collateral decimals are outside 6..=9, whose mint
    shape is outside 1..=3, or whose trader root, owner, collateral mint, token program or vault is
    32 zero bytes, with `InvalidAccountData`. -/
theorem encode_refuses (h : Refines m) (x : m.R) :
    (∃ e, m.encode x = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA) ↔
      valid (m.view x) = false := by
  obtain ⟨r, hr, hrs⟩ := h.encode x
  rw [hr]
  unfold Spec.CrossBucketCodec.encode at hrs
  cases hv : valid (m.view x) <;> rw [hv] at hrs <;> cases r <;>
    simp_all [Interface.readR]

end Headline.CrossBucketCodec
