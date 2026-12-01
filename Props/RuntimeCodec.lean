/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.RuntimeCodec

/-!
# The round trips of the runtime record on its specification

The round trips of the runtime record on its specification (`Spec/RuntimeCodec.lean`): `decode`
of the bytes of a record that fits its Rust types and passes `valid` returns the record; bytes that
`decode` accepts are the bytes of the record it returns; what each refusal means. Plain Lean.

Rust source: `state/matcher.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.RuntimeCodec` gives it.

Proven on the specification only; `Headline.RuntimeCodec` states them on the extracted functions.
-/

@[expose] public section

namespace Props.RuntimeCodec
open Spec.CodecBytes Spec.RuntimeCodec

theorem DISC_length : DISC.length = 8 := by decide

theorem bytes_length (r : Record) (h : Fits r) : (bytes r).length = 512 := by
  obtain ⟨f0, f1, ⟨k2, -⟩, f3, ⟨k4, -⟩, ⟨k5, -⟩, ⟨k6, -⟩, f7, f8, f9, f10, f11, f12, f13, f14, f15,
      f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, ⟨k33, -⟩,
      ⟨k34, -⟩, f35, f36, f37, f38, f39, f40, ⟨k41, -⟩, f42, f43, f44⟩ := h
  simp only [bytes, List.length_append, DISC_length, List.length_cons, List.length_nil, k2, k4, k5,
      k6, k33, k34, k41, le_length, zeros_length, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- The fields read from the bytes of a record that fits are the record's: each field is written
    at the offset `decode` reads it from. -/
theorem fields_bytes (r : Record) (h : Fits r) : fields (bytes r) = r := by
  obtain ⟨f0, f1, ⟨k2, -⟩, f3, ⟨k4, -⟩, ⟨k5, -⟩, ⟨k6, -⟩, f7, f8, f9, f10, f11, f12, f13, f14, f15,
      f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, ⟨k33, -⟩,
      ⟨k34, -⟩, f35, f36, f37, f38, f39, f40, ⟨k41, -⟩, f42, f43, f44⟩ := h
  simp (disch := first
      | assumption
      | (simp only [List.length_append, DISC_length, List.length_cons, List.length_nil, k2, k4,
          k5, k6, k33, k34, k41, le_length, zeros_length]; try omega)) only
      [fields, bytes, seg_append_left,
    seg_append_right, List.length_append, DISC_length, List.length_cons, List.length_nil, k2, k4,
        k5, k6, k33, k34, k41, le_length, zeros_length, seg_self,
    List.headD_cons, leValue_le, Nat.reduceAdd, Nat.reduceSub]

set_option linter.unusedSimpArgs false in
/-- The bytes of a record that fits pass the checks of `header`. -/
theorem header_bytes (r : Record) (h : Fits r) : header (bytes r) = true := by
  have hlen := bytes_length r h
  obtain ⟨f0, f1, ⟨k2, -⟩, f3, ⟨k4, -⟩, ⟨k5, -⟩, ⟨k6, -⟩, f7, f8, f9, f10, f11, f12, f13, f14, f15,
      f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, ⟨k33, -⟩,
      ⟨k34, -⟩, f35, f36, f37, f38, f39, f40, ⟨k41, -⟩, f42, f43, f44⟩ := h
  simp only [header, hlen, beq_self_eq_true, Bool.true_and]
  simp (disch := (simp only [List.length_append, DISC_length, List.length_cons, List.length_nil, k2,
      k4, k5, k6, k33, k34, k41, le_length, zeros_length]; try omega)) only [bytes,
      seg_append_left, seg_append_right,
    List.length_append, DISC_length, List.length_cons, List.length_nil, k2, k4, k5, k6, k33, k34,
        k41, le_length, zeros_length, seg_self, beq_self_eq_true,
    Bool.and_self, Bool.and_true, Bool.true_and, Nat.reduceAdd, Nat.reduceSub]

set_option linter.unusedSimpArgs false in
/-- Bytes 364..368 of the bytes of a record that fits are zero. -/
theorem gap_bytes (r : Record) (h : Fits r) : seg (bytes r) 364 4 = zeros 4 := by
  obtain ⟨f0, f1, ⟨k2, -⟩, f3, ⟨k4, -⟩, ⟨k5, -⟩, ⟨k6, -⟩, f7, f8, f9, f10, f11, f12, f13, f14, f15,
      f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, ⟨k33, -⟩,
      ⟨k34, -⟩, f35, f36, f37, f38, f39, f40, ⟨k41, -⟩, f42, f43, f44⟩ := h
  simp (disch := (simp only [List.length_append, DISC_length, List.length_cons, List.length_nil, k2,
      k4, k5, k6, k33, k34, k41, le_length, zeros_length]; try omega)) only [bytes,
      seg_append_left, seg_append_right,
    List.length_append, DISC_length, List.length_cons, List.length_nil, k2, k4, k5, k6, k33, k34,
        k41, le_length, zeros_length, seg_self, Nat.reduceAdd, Nat.reduceSub]

set_option linter.unusedSimpArgs false in
/-- Bytes 400..512 of the bytes of a record that fits are the bytes `tail` of its recovery fields.
    -/
theorem tail_bytes (r : Record) (h : Fits r) : seg (bytes r) 400 112 = tail r := by
  obtain ⟨f0, f1, ⟨k2, -⟩, f3, ⟨k4, -⟩, ⟨k5, -⟩, ⟨k6, -⟩, f7, f8, f9, f10, f11, f12, f13, f14, f15,
      f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, ⟨k33, -⟩,
      ⟨k34, -⟩, f35, f36, f37, f38, f39, f40, ⟨k41, -⟩, f42, f43, f44⟩ := h
  simp (disch := (simp only [List.length_append, DISC_length, List.length_cons, List.length_nil, k2,
      k4, k5, k6, k33, k34, k41, le_length, zeros_length]; try omega)) only
      [bytes, tail, seg_append_right,
    List.length_append, DISC_length, List.length_cons, List.length_nil, k2, k4, k5, k6, k33, k34,
        k41, le_length, zeros_length, seg_self, Nat.reduceAdd, Nat.reduceSub]

set_option linter.unusedSimpArgs false in
/-- `decode` of the bytes of a record that fits its Rust types and passes the checks of `valid`
    returns the record. -/
theorem decode_bytes (r : Record) (hf : Fits r) (hv : valid r = true) :
    decode (bytes r) = .ok r := by
  have hh := header_bytes r hf
  have hfb := fields_bytes r hf
  have hg := gap_bytes r hf
  have ht := tail_bytes r hf
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨hl, hd⟩, h8⟩, hz⟩ := hh
  simp only [valid, Bool.and_eq_true] at hv
  obtain ⟨hr, hrec⟩ := hv
  simp only [decode, hl, hd, h8, hz, hg, hfb, ht, hr, hrec, ne_eq, eq_self_iff_true,
    not_true_eq_false, Bool.true_eq_false, ↓reduceIte]

theorem seg_one (b : List Nat) (off : Nat) (h : off + 1 ≤ b.length) :
    ∃ x, seg b off 1 = [x] := by
  have hl := seg_length b off 1 h
  match hs : seg b off 1, hl with
  | [x], _ => exact ⟨x, rfl⟩

set_option linter.unusedSimpArgs false in
/-- Bytes that pass the checks of `header` with bytes 364..368 zero are the bytes of the fields
    read from them. -/
theorem bytes_fields (b : List Nat) (hb : Bytes b) (hh : header b = true)
    (hg : seg b 364 4 = zeros 4) : bytes (fields b) = b := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨hl, hm⟩, hv⟩, hz⟩ := hh
  have q : ∀ off n, off + n ≤ 512 → le n (leValue (seg b off n)) = seg b off n := by
    intro off n h
    have := le_leValue (seg b off n) (seg_bytes b off n hb)
    rwa [seg_length b off n (by omega)] at this
  have o : ∀ off, off < 512 → [(seg b off 1).headD 0] = seg b off 1 := by
    intro off h
    obtain ⟨x, hx⟩ := seg_one b off (by omega)
    rw [hx]; rfl
  simp only [bytes, fields]
  rw [q 48 8 (by omega), q 152 8 (by omega), q 160 8 (by omega), q 168 8 (by omega),
      q 176 8 (by omega), q 184 16 (by omega), q 200 16 (by omega), q 216 8 (by omega),
      q 224 8 (by omega), q 232 16 (by omega), q 248 16 (by omega), q 264 8 (by omega),
      q 272 8 (by omega), q 280 8 (by omega), q 288 8 (by omega), q 296 8 (by omega),
      q 304 8 (by omega), q 312 8 (by omega), q 320 8 (by omega), q 328 8 (by omega),
      q 336 8 (by omega), q 344 8 (by omega), q 352 8 (by omega), q 432 8 (by omega),
      q 440 8 (by omega), q 448 8 (by omega), q 456 8 (by omega), q 464 8 (by omega),
      q 480 16 (by omega), q 496 8 (by omega), q 504 8 (by omega),
    o 9 (by omega), o 10 (by omega), o 360 (by omega), o 361 (by omega), o 362 (by omega),
        o 363 (by omega), o 472 (by omega), ← hm, ← hv, ← hz, ← hg]
  simp (disch := omega) only [seg_append_seg, seg_append_seg']
  exact seg_all b _ (by rw [hl])

set_option linter.unusedSimpArgs false in
/-- On 512 bytes, the bytes `tail` of the recovery fields read are bytes 400..512. -/
theorem tail_fields (b : List Nat) (hb : Bytes b) (hl : b.length = 512) :
    tail (fields b) = seg b 400 112 := by
  have q : ∀ off n, off + n ≤ 512 → le n (leValue (seg b off n)) = seg b off n := by
    intro off n h
    have := le_leValue (seg b off n) (seg_bytes b off n hb)
    rwa [seg_length b off n (by omega)] at this
  have o : ∀ off, off < 512 → [(seg b off 1).headD 0] = seg b off 1 := by
    intro off h
    obtain ⟨x, hx⟩ := seg_one b off (by omega)
    rw [hx]; rfl
  simp only [tail, fields]
  rw [q 432 8 (by omega), q 440 8 (by omega), q 448 8 (by omega), q 456 8 (by omega),
      q 464 8 (by omega), q 480 16 (by omega), q 496 8 (by omega), q 504 8 (by omega),
    o 472 (by omega)]
  simp (disch := omega) only [seg_append_seg, seg_append_seg', Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
/-- `decode` accepts exactly the bytes that pass the checks of `header`, with bytes 364..368 zero,
    whose fields pass the range checks and the recovery check; it returns these fields. -/
theorem decode_ok_iff (b : List Nat) (r : Record) :
    decode b = .ok r ↔ header b = true ∧ seg b 364 4 = zeros 4 ∧ ranges (fields b) = true ∧
      recovery (fields b) (seg b 400 112 == zeros 112) = true ∧ fields b = r := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · cases h
    rename_i h1
    split at h
    · cases h
    rename_i h2
    split at h
    · cases h
    rename_i h3
    split at h
    · cases h
    rename_i h4
    split at h
    · cases h
    rename_i h5
    split at h
    · cases h
    rename_i h6
    split at h
    · cases h
    rename_i h7
    cases h
    simp only [ne_eq, Decidable.not_not, Bool.not_eq_false] at h1 h2 h3 h4 h5 h6 h7
    refine ⟨?_, h5, h6, h7, rfl⟩
    simp only [header, h1, h2, h3, h4, beq_self_eq_true, Bool.and_self]
  · rintro ⟨hh, hg, hr, hrec, rfl⟩
    simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
    simp only [decode, h1, h2, h3, h4, hg, hr, hrec, ne_eq, eq_self_iff_true, not_true_eq_false,
      Bool.true_eq_false, ↓reduceIte]

/-- Bytes that `decode` accepts (of byte values) are the bytes of the record it returns, and that
    record passes the checks of `valid`. -/
theorem bytes_decode (b : List Nat) (hb : Bytes b) (r : Record) (h : decode b = .ok r) :
    valid r = true ∧ bytes r = b := by
  obtain ⟨hh, hg, hr, hrec, rfl⟩ := (decode_ok_iff b r).1 h
  have hl : b.length = 512 := by
    simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
    exact hh.1.1.1
  refine ⟨?_, bytes_fields b hb hh hg⟩
  simp only [valid, hr, tail_fields b hb hl, hrec, Bool.and_self]

/-- The refusals of `decode`, each with its condition, in the order of its checks. -/
theorem decode_length (b : List Nat) (h : b.length ≠ 512) :
    decode b = .error VNEXT_ACCOUNT_LENGTH := by
  simp only [decode, h, ne_eq, not_false_eq_true, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem decode_discriminator (b : List Nat) (h1 : b.length = 512) (h : seg b 0 8 ≠ DISC) :
    decode b = .error VNEXT_ACCOUNT_DISCRIMINATOR := by
  simp only [decode, h1, h, ne_eq, eq_self_iff_true, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem decode_version (b : List Nat) (h1 : b.length = 512) (h2 : seg b 0 8 = DISC)
    (h : seg b 8 1 ≠ [1]) : decode b = .error VNEXT_ACCOUNT_VERSION := by
  simp only [decode, h1, h2, h, ne_eq, eq_self_iff_true, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem decode_reserved (b : List Nat) (h1 : b.length = 512) (h2 : seg b 0 8 = DISC)
    (h3 : seg b 8 1 = [1]) (h : seg b 11 5 ≠ zeros 5) :
    decode b = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [decode, h1, h2, h3, h, ne_eq, eq_self_iff_true, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem decode_gap (b : List Nat) (hh : header b = true) (h : seg b 364 4 ≠ zeros 4) :
    decode b = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  simp only [decode, h1, h2, h3, h4, h, ne_eq, eq_self_iff_true, not_true_eq_false,
    not_false_eq_true, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem decode_ranges (b : List Nat) (hh : header b = true) (hg : seg b 364 4 = zeros 4)
    (h : ranges (fields b) = false) : decode b = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  simp only [decode, h1, h2, h3, h4, hg, h, ne_eq, eq_self_iff_true, not_true_eq_false, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem decode_recovery (b : List Nat) (hh : header b = true) (hg : seg b 364 4 = zeros 4)
    (hr : ranges (fields b) = true) (h : recovery (fields b) (seg b 400 112 == zeros 112) = false) :
    decode b = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  simp only [decode, h1, h2, h3, h4, hg, hr, h, ne_eq, eq_self_iff_true, not_true_eq_false,
    Bool.true_eq_false, ↓reduceIte]

/-- The range checks in words. -/
theorem ranges_iff (r : Record) :
    ranges r = true ↔ r.execution_guard_level ≤ 6 ∧ r.oracle_status ≤ 4 ∧
      (r.accepted_oracle_source = 0 ∨ r.accepted_oracle_source = 2) ∧
          r.parent_lifecycle_mode ≤ 3 := by
  simp only [ranges, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

/-- A canonical recovery candidate in words. -/
theorem canonical_iff (r : Record) :
    canonical r = true ↔ r.recovery_candidate_joint_observation_hash ≠ zeros 32 ∧
      r.recovery_candidate_snapshot_slot ≠ 0 ∧ r.recovery_candidate_snapshot_price ≠ 0 ∧
      (0 < r.recovery_candidate_publish_time ∧ r.recovery_candidate_publish_time < 2 ^ 63) ∧
      r.recovery_candidate_mimir_twap_revision ≠ 0 ∧
          r.recovery_candidate_mimir_snapshot_revision ≠ 0 ∧
      r.recovery_candidate_oracle_source = 2 ∧ r.recovery_candidate_reserved = zeros 7 ∧
      r.single_source_recovery_notional_used ≠ 0 ∧ r.recovery_entered_slot ≠ 0 ∧
      (0 < r.recovery_entered_unix_ts ∧ r.recovery_entered_unix_ts < 2 ^ 63) := by
  simp only [canonical, pos64, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq,
    and_assoc]

set_option linter.unusedSimpArgs false in
/-- The checks of `valid` in words: the range checks; with oracle status 4 an execution guard
    level 4 and a canonical recovery candidate; with another status the recovery fields written as
    zero bytes. -/
theorem valid_iff (r : Record) :
    valid r = true ↔ ranges r = true ∧
      (if r.oracle_status = 4 then r.execution_guard_level = 4 ∧ canonical r = true
       else tail r = zeros 112) := by
  unfold valid recovery
  by_cases h : r.oracle_status = 4
  · simp only [h, eq_self_iff_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]
  · simp only [h, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]

end Props.RuntimeCodec
