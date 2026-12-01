/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.EpisodeCodec
public import Interface.CodecVals
public import Props.EpisodeCodec

/-!
# Headline theorems on the extracted codec of the episode record

Headline theorems on the extracted codec of the episode record (`state/episode.rs`), from
`Interface.EpisodeCodec` and `Props/EpisodeCodec.lean`: the two round trips, the refusals, and the
net result.

The theorems take the `Refines` statements of `Interface.EpisodeCodec` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.EpisodeCodec
open Interface Spec.EpisodeCodec

/-- When `encode` accepts a record, `decode` of the bytes it returns gives the record back. -/
theorem decode_encode {m : EpisodeCodec.Model} (h : EpisodeCodec.Refines m) (x : m.R)
    (out : Array Std.U8 256#usize) (hx : m.encode x = ok (.Ok out)) (input : Slice Std.U8)
    (hi : input.val = out.val) : m.decode input = ok (.Ok x) := by
  have he := (h.encode x).ok_spec hx
  by_cases hv : valid (m.view x) = true
  · have hb : bytes (m.view x) = out.val.map (·.val) := by
      simp only [Spec.EpisodeCodec.encode, hv, if_true] at he
      exact Except.ok.inj he
    obtain ⟨y, hy, hyv⟩ := (h.decode input).spec_ok (w := m.view x) (by
      rw [hi, ← hb]
      exact Props.EpisodeCodec.decode_bytes _ (h.view_fits x) hv)
    rw [hy, h.view_inj y x hyv]
  · simp [Spec.EpisodeCodec.encode, hv] at he

/-- When `decode` accepts bytes, `encode` of the record it returns gives the same bytes back. -/
theorem encode_decode {m : EpisodeCodec.Model} (h : EpisodeCodec.Refines m) (b : Slice Std.U8)
    (x : m.R) (hd : m.decode b = ok (.Ok x)) :
    ∃ out : Array Std.U8 256#usize, m.encode x = ok (.Ok out) ∧ out.val = b.val := by
  have hs := (h.decode b).ok_spec hd
  obtain ⟨hv, hb⟩ := Props.EpisodeCodec.bytes_decode _ (CodecVals.vals_bytes b.val) _ hs
  have he : Spec.EpisodeCodec.encode (m.view x) = .ok (b.val.map (·.val)) := by
    simp [Spec.EpisodeCodec.encode, hv, hb]
  obtain ⟨out, hout, hov⟩ := (h.encode x).spec_ok he
  exact ⟨out, hout, CodecVals.vals_inj hov⟩

/-- `encode` refuses a record, with `InvalidAccountData`, exactly when it fails the checks: a
    status other than 1, 2 and 3, a flag bit outside the three flags, or an armed episode (status
    1) with a sealed slot, a sealed timestamp or a final nonce other than 0. Otherwise it returns.
    -/
theorem encode_refuses {m : EpisodeCodec.Model} (h : EpisodeCodec.Refines m) (x : m.R) :
    (∃ e, m.encode x = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA) ↔
      ¬ (((m.view x).status = 1 ∨ (m.view x).status = 2 ∨ (m.view x).status = 3) ∧
        (m.view x).flags < 8 ∧ ((m.view x).status = 1 → (m.view x).sealed_slot = 0 ∧
          (m.view x).sealed_unix_ts = 0 ∧ (m.view x).final_nonce = 0)) := by
  rw [← Props.EpisodeCodec.valid_iff]
  constructor
  · rintro ⟨e, he, hc⟩ hv
    have := (h.encode x).err_spec he
    simp [Spec.EpisodeCodec.encode, hv] at this
  · intro hv
    have hs : Spec.EpisodeCodec.encode (m.view x) = .error INVALID_ACCOUNT_DATA := by
      simp [Spec.EpisodeCodec.encode, hv]
    exact (h.encode x).spec_err hs

/-- `decode` refuses bytes, with `InvalidAccountData`, exactly when they fail its checks (256
    bytes, the magic `vnepis01`, the version 1, bytes 12..16 and 232..256 zero) or the fields read
    fail the checks of `encode`; it never panics. -/
theorem decode_refuses {m : EpisodeCodec.Model} (h : EpisodeCodec.Refines m) (b : Slice Std.U8) :
    (∃ e, m.decode b = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA) ↔
      (header (b.val.map (·.val)) && valid (fields (b.val.map (·.val)))) = false := by
  constructor
  · rintro ⟨e, he, hc⟩
    have := (h.decode b).err_spec he
    exact ((Props.EpisodeCodec.decode_error _ _).1 this).1
  · intro hv
    exact (h.decode b).spec_err ((Props.EpisodeCodec.decode_error _ _).2 ⟨hv, rfl⟩)

/-- `net_pnl_quote_e6` never fails: it returns the gross credit minus the loss minus the fee,
    exactly. -/
theorem net_pnl_exact {m : EpisodeCodec.Model} (h : EpisodeCodec.Refines m) (x : m.R) :
    ∃ v : Std.I128, m.net_pnl_quote_e6 x = ok (.Ok v) ∧
      v.val = ((m.view x).gross_credit_quote_e6 : Int) - (m.view x).loss_quote_e6 -
        (m.view x).fee_quote_e6 :=
  (h.net_pnl x).spec_ok rfl

end Headline.EpisodeCodec
