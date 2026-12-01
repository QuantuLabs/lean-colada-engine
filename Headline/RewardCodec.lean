/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.RewardCodec
public import Interface.CodecVals
public import Props.RewardCodec

/-!
# Headline theorems on the extracted codec of the close reward record

Headline theorems on the extracted codec of the close reward record (`state/reward.rs`,
`CloseRewardVNext`, 192 bytes), from `Interface.RewardCodec` and `Props.RewardCodec`.

The theorems take the `Refines` statements of `Interface.RewardCodec` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.RewardCodec
open Interface.RewardCodec Interface.CodecVals Spec.RewardCodec

variable {m : Model}

/-- A record that `encode` accepts decodes back to itself: `decode ∘ encode = id`. -/
theorem decode_encode (h : Refines m) {x : m.R} {a : Array Std.U8 192#usize}
    (he : m.encode x = ok (.Ok a)) : m.decode a.to_slice = ok (.Ok x) := by
  have hs := Interface.Refines.ok_spec (h.encode x) he
  unfold Spec.RewardCodec.encode at hs
  split at hs
  · rename_i hv
    injection hs with hs
    obtain ⟨r, hr, hrs⟩ := h.decode a.to_slice
    have hval : a.to_slice.val.map (·.val) = bytes (m.view x) := by
      rw [Array.val_to_slice, hs]
    rw [hval, Props.RewardCodec.decode_bytes _ (h.view_fits x) hv] at hrs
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
    ∃ a : Array Std.U8 192#usize, m.encode x = ok (.Ok a) ∧ a.val = b.val := by
  have hs := Interface.Refines.ok_spec (h.decode b) hd
  obtain ⟨hv, hbytes⟩ := Props.RewardCodec.bytes_decode _ (vals_bytes b.val) _ hs
  obtain ⟨r, hr, hrs⟩ := h.encode x
  unfold Spec.RewardCodec.encode at hrs
  rw [if_pos hv] at hrs
  cases r with
  | Ok a =>
    simp only [Interface.readR, Except.ok.injEq] at hrs
    exact ⟨a, hr, vals_inj (by rw [hrs, hbytes])⟩
  | Err e => simp [Interface.readR] at hrs

/-- `decode` accepts exactly the bytes that pass its checks (192 bytes, the magic `clsrwrd1`, the
    version 1, bytes 10..16 and 188..192 zero) and whose fields pass the check of `encode`; it then
    returns the fields read at their offsets. -/
theorem decode_accepts (h : Refines m) (b : Slice Std.U8) (x : m.R) :
    m.decode b = ok (.Ok x) ↔
      (header (b.val.map (·.val)) && valid (fields (b.val.map (·.val)))) = true ∧
        m.view x = fields (b.val.map (·.val)) := by
  obtain ⟨r, hr, hrs⟩ := h.decode b
  rw [hr]
  unfold Spec.RewardCodec.decode at hrs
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
  exact Props.RewardCodec.decode_error _ _ hs

/-- `encode` refuses exactly the records whose beneficiary, market, collateral descriptor or
    descriptor hash is 32 zero bytes, with `InvalidAccountData`. -/
theorem encode_refuses (h : Refines m) (x : m.R) :
    (∃ e, m.encode x = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA) ↔
      valid (m.view x) = false := by
  obtain ⟨r, hr, hrs⟩ := h.encode x
  rw [hr]
  unfold Spec.RewardCodec.encode at hrs
  cases hv : valid (m.view x) <;> rw [hv] at hrs <;> cases r <;>
    simp_all [Interface.readR]

end Headline.RewardCodec
