/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.RuntimeCodec
public import Interface.CodecVals
public import Props.RuntimeCodec

/-!
# Headline theorems on the extracted codec of the runtime record

Headline theorems on the extracted codec of the runtime record (`state/matcher.rs`), from
`Interface.RuntimeCodec` and `Props/RuntimeCodec.lean`: `encode` never fails and writes each field
at its offset; the two round trips; what an accepted record satisfies; each refusal of `decode`
with its condition.

The theorems take the `Refines` statements of `Interface.RuntimeCodec` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.RuntimeCodec
open Interface Spec.CodecBytes Spec.RuntimeCodec

/-- `encode` never fails: whatever the array it writes into, it returns the 512 bytes of the record,
    and the fields `decode` would read from them, each at its offset, are the record's. -/
theorem encode_fields {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m) (x : m.R)
    (out : Array Std.U8 512#usize) :
    ∃ a, m.encode x out = ok a ∧ a.val.map (·.val) = bytes (m.view x) ∧
      fields (a.val.map (·.val)) = m.view x := by
  obtain ⟨a, ha, hv⟩ := h.encode x out
  exact ⟨a, ha, hv, by rw [hv]; exact Props.RuntimeCodec.fields_bytes _ (h.view_fits x)⟩

/-- `encode` does not read the array it writes into: two calls give the same bytes. -/
theorem encode_ignores_out {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m) (x : m.R)
    (out out' a a' : Array Std.U8 512#usize) (ha : m.encode x out = ok a)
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

/-- When the record passes `valid` (the range checks and the recovery check), `decode` of the bytes
    `encode` writes gives the record back. -/
theorem decode_encode {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m) (x : m.R)
    (out a : Array Std.U8 512#usize) (ha : m.encode x out = ok a) (hv : valid (m.view x) = true)
    (input : Slice Std.U8) (hi : input.val = a.val) : m.decode input = ok (.Ok x) := by
  obtain ⟨a', ha', hav⟩ := h.encode x out
  rw [ha] at ha'
  have e := Result.ok_injective ha'
  subst e
  obtain ⟨y, hy, hyv⟩ := (h.decode input).spec_ok (w := m.view x) (by
    rw [hi, hav]
    exact Props.RuntimeCodec.decode_bytes _ (h.view_fits x) hv)
  rw [hy, h.view_inj y x hyv]

/-- When `decode` accepts bytes, `encode` of the record it returns writes the same bytes back. -/
theorem encode_decode {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m) (b : Slice Std.U8)
    (x : m.R) (hd : m.decode b = ok (.Ok x)) (out : Array Std.U8 512#usize) :
    ∃ a, m.encode x out = ok a ∧ a.val = b.val := by
  have hs := (h.decode b).ok_spec hd
  obtain ⟨-, hb⟩ := Props.RuntimeCodec.bytes_decode _ (CodecVals.vals_bytes b.val) _ hs
  obtain ⟨a, ha, hav⟩ := h.encode x out
  exact ⟨a, ha, CodecVals.vals_inj (hav.trans hb)⟩

/-- `decode` accepts exactly the bytes that pass the checks of `header` (512 bytes, the
    discriminator `runclv16`, the version 1, bytes 11..16 zero), with bytes 364..368 zero, whose
    fields pass the range checks and the recovery check. -/
theorem decode_accepts {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m) (b : Slice Std.U8) :
    (∃ x, m.decode b = ok (.Ok x)) ↔
      header (b.val.map (·.val)) = true ∧ seg (b.val.map (·.val)) 364 4 = zeros 4 ∧
        ranges (fields (b.val.map (·.val))) = true ∧
        recovery (fields (b.val.map (·.val))) (seg (b.val.map (·.val)) 400 112 == zeros 112) =
            true := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hh, hg, hr, hrec, -⟩ := (Props.RuntimeCodec.decode_ok_iff _ _).1
        ((h.decode b).ok_spec hx)
    exact ⟨hh, hg, hr, hrec⟩
  · rintro ⟨hh, hg, hr, hrec⟩
    obtain ⟨x, hx, -⟩ := (h.decode b).spec_ok
      ((Props.RuntimeCodec.decode_ok_iff _ _).2 ⟨hh, hg, hr, hrec, rfl⟩)
    exact ⟨x, hx⟩

/-- The record `decode` returns reads as the fields at their offsets. -/
theorem decode_fields {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m) (b : Slice Std.U8)
    (x : m.R) (hx : m.decode b = ok (.Ok x)) : m.view x = fields (b.val.map (·.val)) := by
  obtain ⟨-, -, -, -, hf⟩ := (Props.RuntimeCodec.decode_ok_iff _ _).1 ((h.decode b).ok_spec hx)
  exact hf.symm

/-- A record `decode` returns passes `valid`: an execution guard level of at most 6, an oracle
    status of at most 4, an accepted oracle source 0 or 2, a parent lifecycle mode of at most 3. -/
theorem decode_ranges {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m) (b : Slice Std.U8)
    (x : m.R) (hx : m.decode b = ok (.Ok x)) :
    (m.view x).execution_guard_level ≤ 6 ∧ (m.view x).oracle_status ≤ 4 ∧
      ((m.view x).accepted_oracle_source = 0 ∨ (m.view x).accepted_oracle_source = 2) ∧
      (m.view x).parent_lifecycle_mode ≤ 3 := by
  obtain ⟨hv, -⟩ := Props.RuntimeCodec.bytes_decode _ (CodecVals.vals_bytes b.val) _
    ((h.decode b).ok_spec hx)
  exact (Props.RuntimeCodec.ranges_iff _).1 ((Props.RuntimeCodec.valid_iff _).1 hv).1

/-- A record `decode` returns with oracle status 4 (recovery) has execution guard level 4 and a
    canonical recovery candidate (`Props.RuntimeCodec.canonical_iff` in words). -/
theorem decode_in_recovery {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m) (b : Slice Std.U8)
    (x : m.R) (hx : m.decode b = ok (.Ok x)) (hs : (m.view x).oracle_status = 4) :
    (m.view x).execution_guard_level = 4 ∧ canonical (m.view x) = true := by
  obtain ⟨hv, -⟩ := Props.RuntimeCodec.bytes_decode _ (CodecVals.vals_bytes b.val) _
    ((h.decode b).ok_spec hx)
  have := ((Props.RuntimeCodec.valid_iff _).1 hv).2
  simpa only [hs, eq_self_iff_true, ↓reduceIte] using this

/-- A record `decode` returns with an oracle status other than 4 has its recovery fields zero: the
    bytes `tail` of these fields are 112 zero bytes. -/
theorem decode_not_recovery {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m) (b : Slice Std.U8)
    (x : m.R) (hx : m.decode b = ok (.Ok x)) (hs : (m.view x).oracle_status ≠ 4) :
    tail (m.view x) = zeros 112 := by
  obtain ⟨hv, -⟩ := Props.RuntimeCodec.bytes_decode _ (CodecVals.vals_bytes b.val) _
    ((h.decode b).ok_spec hx)
  have := ((Props.RuntimeCodec.valid_iff _).1 hv).2
  simpa only [hs, ↓reduceIte] using this

/-- Input of a length other than 512: refused with `VNextAccountLength` (40). -/
theorem decode_refuses_length {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m)
    (b : Slice Std.U8) (hl : b.val.length ≠ 512) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_LENGTH :=
  (h.decode b).spec_err (Props.RuntimeCodec.decode_length _ (by simpa using hl))

/-- 512 bytes not starting with `runclv16`: refused with `VNextAccountDiscriminator` (41). -/
theorem decode_refuses_discriminator {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m)
    (b : Slice Std.U8) (hl : b.val.length = 512) (hd : seg (b.val.map (·.val)) 0 8 ≠ DISC) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_DISCRIMINATOR :=
  (h.decode b).spec_err (Props.RuntimeCodec.decode_discriminator _ (by simpa using hl) hd)

/-- Then a byte 8 other than 1: refused with `VNextAccountVersion` (42). -/
theorem decode_refuses_version {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m)
    (b : Slice Std.U8) (hl : b.val.length = 512) (hd : seg (b.val.map (·.val)) 0 8 = DISC)
    (h8 : seg (b.val.map (·.val)) 8 1 ≠ [1]) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_VERSION :=
  (h.decode b).spec_err (Props.RuntimeCodec.decode_version _ (by simpa using hl) hd h8)

/-- Then a nonzero byte in 11..16: refused with `VNextAccountReserved` (43). -/
theorem decode_refuses_reserved {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m)
    (b : Slice Std.U8) (hl : b.val.length = 512) (hd : seg (b.val.map (·.val)) 0 8 = DISC)
    (h8 : seg (b.val.map (·.val)) 8 1 = [1]) (hz : seg (b.val.map (·.val)) 11 5 ≠ zeros 5) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED :=
  (h.decode b).spec_err (Props.RuntimeCodec.decode_reserved _ (by simpa using hl) hd h8 hz)

/-- Then a nonzero byte in 364..368: refused with `VNextAccountReserved` (43). -/
theorem decode_refuses_gap {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m)
    (b : Slice Std.U8) (hh : header (b.val.map (·.val)) = true)
    (hg : seg (b.val.map (·.val)) 364 4 ≠ zeros 4) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED :=
  (h.decode b).spec_err (Props.RuntimeCodec.decode_gap _ hh hg)

/-- Then fields that fail a range check: refused with `VNextAccountReserved` (43). -/
theorem decode_refuses_ranges {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m)
    (b : Slice Std.U8) (hh : header (b.val.map (·.val)) = true)
    (hg : seg (b.val.map (·.val)) 364 4 = zeros 4)
    (hr : ranges (fields (b.val.map (·.val))) = false) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED :=
  (h.decode b).spec_err (Props.RuntimeCodec.decode_ranges _ hh hg hr)

/-- Then fields that fail the recovery check (status 4 without guard level 4 and a canonical
    candidate, or another status with a nonzero byte in 400..512): refused with
    `VNextAccountReserved` (43). -/
theorem decode_refuses_recovery {m : RuntimeCodec.Model} (h : RuntimeCodec.Refines m)
    (b : Slice Std.U8) (hh : header (b.val.map (·.val)) = true)
    (hg : seg (b.val.map (·.val)) 364 4 = zeros 4)
    (hr : ranges (fields (b.val.map (·.val))) = true)
    (hrec : recovery (fields (b.val.map (·.val)))
        (seg (b.val.map (·.val)) 400 112 == zeros 112) = false) :
    ∃ e, m.decode b = ok (.Err e) ∧ m.code e = VNEXT_ACCOUNT_RESERVED :=
  (h.decode b).spec_err (Props.RuntimeCodec.decode_recovery _ hh hg hr hrec)

end Headline.RuntimeCodec
