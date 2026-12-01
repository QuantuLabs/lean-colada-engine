/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.MarketCodec
public import Interface.CodecVals
public import Props.MarketCodec

/-!
# Headline theorems on the extracted codec of the market record

Headline theorems on the extracted codec of the market record (`state/matcher.rs`), from
`Interface.MarketCodec` and `Props/MarketCodec.lean`: `encode` never fails and writes each field
at its offset; the two round trips; what `decode` accepts and each refusal with its condition.

The theorems take the `Refines` statements of `Interface.MarketCodec` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.MarketCodec
open Interface Spec.CodecBytes Spec.MarketCodec

/-- `encode` never fails: whatever the array it writes into, it returns the 576 bytes of the record,
    and the fields `decode` would read from them, each at its offset, are the record's. -/
theorem encode_fields {m : MarketCodec.Model} (h : MarketCodec.Refines m) (x : m.R)
    (out : Array Std.U8 576#usize) :
    ∃ a, m.encode x out = ok a ∧ a.val.map (·.val) = bytes (m.view x) ∧
      fields (a.val.map (·.val)) = m.view x := by
  obtain ⟨a, ha, hv⟩ := h.encode x out
  exact ⟨a, ha, hv, by rw [hv]; exact Props.MarketCodec.fields_bytes _ (h.view_fits x)⟩

/-- `encode` does not read the array it writes into: two calls give the same bytes. -/
theorem encode_ignores_out {m : MarketCodec.Model} (h : MarketCodec.Refines m) (x : m.R)
    (out out' a a' : Array Std.U8 576#usize) (ha : m.encode x out = ok a)
    (ha' : m.encode x out' = ok a') : a = a' := by
  obtain ⟨b, hb, hbv⟩ := h.encode x out
  obtain ⟨b', hb', hbv'⟩ := h.encode x out'
  rw [ha] at hb
  rw [ha'] at hb'
  have e1 := Result.ok_injective hb
  have e2 := Result.ok_injective hb'
  subst e1
  subst e2
  apply Aeneas.Std.Array.ext
  exact CodecVals.vals_inj (hbv.trans hbv'.symm)

/-- When `decode` would accept the record (a close phase of at most 4 and the ten constants),
    `decode` of the bytes `encode` writes gives the record back. -/
theorem decode_encode {m : MarketCodec.Model} (h : MarketCodec.Refines m) (x : m.R)
    (out a : Array Std.U8 576#usize) (ha : m.encode x out = ok a) (hv : valid (m.view x) = true)
    (input : Slice Std.U8) (hi : input.val = a.val) : m.decode input = ok (.Ok x) := by
  obtain ⟨a', ha', hav⟩ := h.encode x out
  rw [ha] at ha'
  have e := Result.ok_injective ha'
  subst e
  obtain ⟨y, hy, hyv⟩ := (h.decode input).spec_ok (w := m.view x) (by
    rw [hi, hav]
    exact Props.MarketCodec.decode_bytes _ (h.view_fits x) hv)
  rw [hy, h.view_inj y x hyv]

/-- When `decode` accepts bytes, `encode` of the record it returns writes the same bytes back. -/
theorem encode_decode {m : MarketCodec.Model} (h : MarketCodec.Refines m) (b : Slice Std.U8)
    (x : m.R) (hd : m.decode b = ok (.Ok x)) (out : Array Std.U8 576#usize) :
    ∃ a, m.encode x out = ok a ∧ a.val = b.val := by
  have hs := (h.decode b).ok_spec hd
  obtain ⟨-, hb⟩ := Props.MarketCodec.bytes_decode _ (CodecVals.vals_bytes b.val) _ hs
  obtain ⟨a, ha, hav⟩ := h.encode x out
  exact ⟨a, ha, CodecVals.vals_inj (hav.trans hb)⟩

/-- `decode` accepts exactly the bytes that pass the checks of `header` (576 bytes, the
    discriminator `mktclv16`, the version 1, bytes 11..16 zero) and whose fields pass the checks of
    `valid` (a close phase of at most 4 and the ten constants); the record it returns reads as the
    fields at their offsets. -/
theorem decode_accepts {m : MarketCodec.Model} (h : MarketCodec.Refines m) (b : Slice Std.U8) :
    (∃ x, m.decode b = ok (.Ok x)) ↔
      header (b.val.map (·.val)) = true ∧ valid (fields (b.val.map (·.val))) = true := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hh, hv, -⟩ := (Props.MarketCodec.decode_ok_iff _ _).1 ((h.decode b).ok_spec hx)
    exact ⟨hh, hv⟩
  · rintro ⟨hh, hv⟩
    obtain ⟨x, hx, -⟩ := (h.decode b).spec_ok
      ((Props.MarketCodec.decode_ok_iff _ _).2 ⟨hh, hv, rfl⟩)
    exact ⟨x, hx⟩

/-- The record `decode` returns reads as the fields at their offsets. -/
theorem decode_fields {m : MarketCodec.Model} (h : MarketCodec.Refines m) (b : Slice Std.U8)
    (x : m.R) (hx : m.decode b = ok (.Ok x)) : m.view x = fields (b.val.map (·.val)) := by
  obtain ⟨-, -, hf⟩ := (Props.MarketCodec.decode_ok_iff _ _).1 ((h.decode b).ok_spec hx)
  exact hf.symm

/-- Input of a length other than 576: refused with `VNextAccountLength` (40). -/
theorem decode_refuses_length {m : MarketCodec.Model} (h : MarketCodec.Refines m)
    (b : Slice Std.U8) (hl : b.val.length ≠ 576) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_LENGTH :=
  (h.decode b).spec_err (Props.MarketCodec.decode_length _ (by simpa using hl))

/-- 576 bytes not starting with `mktclv16`: refused with `VNextAccountDiscriminator` (41). -/
theorem decode_refuses_discriminator {m : MarketCodec.Model} (h : MarketCodec.Refines m)
    (b : Slice Std.U8) (hl : b.val.length = 576) (hd : seg (b.val.map (·.val)) 0 8 ≠ DISC) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_DISCRIMINATOR :=
  (h.decode b).spec_err (Props.MarketCodec.decode_discriminator _ (by simpa using hl) hd)

/-- Then a byte 8 other than 1: refused with `VNextAccountVersion` (42). -/
theorem decode_refuses_version {m : MarketCodec.Model} (h : MarketCodec.Refines m)
    (b : Slice Std.U8) (hl : b.val.length = 576) (hd : seg (b.val.map (·.val)) 0 8 = DISC)
    (h8 : seg (b.val.map (·.val)) 8 1 ≠ [1]) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_VERSION :=
  (h.decode b).spec_err (Props.MarketCodec.decode_version _ (by simpa using hl) hd h8)

/-- Then a nonzero byte in 11..16: refused with `VNextAccountReserved` (43). -/
theorem decode_refuses_reserved {m : MarketCodec.Model} (h : MarketCodec.Refines m)
    (b : Slice Std.U8) (hl : b.val.length = 576) (hd : seg (b.val.map (·.val)) 0 8 = DISC)
    (h8 : seg (b.val.map (·.val)) 8 1 = [1]) (hz : seg (b.val.map (·.val)) 11 5 ≠ zeros 5) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED :=
  (h.decode b).spec_err (Props.MarketCodec.decode_reserved _ (by simpa using hl) hd h8 hz)

/-- Then a close phase (byte 463) above 4: refused with `VNextAccountReserved` (43). -/
theorem decode_refuses_close_phase {m : MarketCodec.Model} (h : MarketCodec.Refines m)
    (b : Slice Std.U8) (hh : header (b.val.map (·.val)) = true)
    (hc : 4 < (seg (b.val.map (·.val)) 463 1).headD 0) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED :=
  (h.decode b).spec_err (Props.MarketCodec.decode_close_phase _ hh hc)

/-- Then a field that fails one of the ten constants of `consts`: refused with
    `VNextAccountVersion` (42). -/
theorem decode_refuses_consts {m : MarketCodec.Model} (h : MarketCodec.Refines m)
    (b : Slice Std.U8) (hh : header (b.val.map (·.val)) = true)
    (hc : (seg (b.val.map (·.val)) 463 1).headD 0 ≤ 4)
    (hk : consts (fields (b.val.map (·.val))) = false) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_VERSION :=
  (h.decode b).spec_err (Props.MarketCodec.decode_consts _ hh hc hk)

end Headline.MarketCodec
