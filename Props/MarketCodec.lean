/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.MarketCodec

/-!
# The round trips of the market record on its specification

The round trips of the market record on its specification (`Spec/MarketCodec.lean`): `decode` of
the bytes of a record that fits its Rust types and that `decode` accepts returns the record; bytes
that `decode` accepts are the bytes of the record it returns; what each refusal means. Plain Lean.

Rust source: `state/matcher.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.MarketCodec` gives it.

Proven on the specification only; `Headline.MarketCodec` states them on the extracted functions.
-/

@[expose] public section

namespace Props.MarketCodec
open Spec.CodecBytes Spec.MarketCodec

theorem DISC_length : DISC.length = 8 := by decide

/-- The lengths of the thirteen keys of a record that fits: 32 bytes each. -/
theorem fits_key_lengths (r : Record) (h : Fits r) :
    r.market.length = 32 ∧ r.runtime.length = 32 ∧ r.view.length = 32 ∧
      r.collateral_descriptor.length = 32 ∧ r.descriptor_hash.length = 32 ∧
      r.quote_mint.length = 32 ∧ r.collateral_price_config.length = 32 ∧
      r.market_oracle_policy.length = 32 ∧ r.market_feed_config.length = 32 ∧
      r.market_feed_id.length = 32 ∧ r.market_policy_hash.length = 32 ∧
      r.market_seed.length = 32 ∧ r.creator.length = 32 := by
  obtain ⟨-, -, -, -, -, -, ⟨k6, -⟩, ⟨k7, -⟩, ⟨k8, -⟩, ⟨k9, -⟩, ⟨k10, -⟩, ⟨k11, -⟩, -, -, -,
      ⟨k15, -⟩, -, -, -, -, -, -, ⟨k22, -⟩, ⟨k23, -⟩, ⟨k24, -⟩, ⟨k25, -⟩, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, ⟨k46, -⟩, ⟨k47, -⟩, -⟩ := h
  exact ⟨k6, k7, k8, k9, k10, k11, k15, k22, k23, k24, k25, k46, k47⟩

theorem bytes_length (r : Record) (h : Fits r) : (bytes r).length = 576 := by
  obtain ⟨k6, k7, k8, k9, k10, k11, k15, k22, k23, k24, k25, k46, k47⟩ := fits_key_lengths r h
  simp only [bytes, List.length_append, DISC_length, List.length_cons, List.length_nil, k6, k7, k8,
      k9, k10, k11, k15, k22, k23, k24, k25, k46, k47, le_length, zeros_length, Nat.reduceAdd]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
/-- The fields read from the bytes of a record that fits are the record's: each field is written
    at the offset `decode` reads it from. -/
theorem fields_bytes (r : Record) (h : Fits r) : fields (bytes r) = r := by
  obtain ⟨f0, f1, f2, f3, f4, f5, ⟨k6, -⟩, ⟨k7, -⟩, ⟨k8, -⟩, ⟨k9, -⟩, ⟨k10, -⟩, ⟨k11, -⟩, f12, f13,
      f14, ⟨k15, -⟩, f16, f17, f18, f19, f20, f21, ⟨k22, -⟩, ⟨k23, -⟩, ⟨k24, -⟩, ⟨k25, -⟩, f26, f27,
      f28, f29, f30, f31, f32, f33, f34, f35, f36, f37, f38, f39, f40, f41, f42, f43, f44, f45,
      ⟨k46, -⟩, ⟨k47, -⟩, f48⟩ := h
  simp (disch := first
      | assumption
      | (simp only [List.length_append, DISC_length, List.length_cons, List.length_nil, k6, k7,
          k8, k9, k10, k11, k15, k22, k23, k24, k25, k46, k47, le_length, zeros_length]; try omega))
      only [fields, bytes, seg_append_left,
    seg_append_right, List.length_append, DISC_length, List.length_cons, List.length_nil, k6, k7,
        k8, k9, k10, k11, k15, k22, k23, k24, k25, k46, k47, le_length, zeros_length, seg_self,
    List.headD_cons, leValue_le, Nat.reduceAdd, Nat.reduceSub]

set_option linter.unusedSimpArgs false in
/-- The bytes of a record that fits pass the checks of `header`. -/
theorem header_bytes (r : Record) (h : Fits r) : header (bytes r) = true := by
  have hlen := bytes_length r h
  obtain ⟨k6, k7, k8, k9, k10, k11, k15, k22, k23, k24, k25, k46, k47⟩ := fits_key_lengths r h
  simp only [header, hlen, beq_self_eq_true, Bool.true_and]
  simp (disch := (simp only [List.length_append, DISC_length, List.length_cons, List.length_nil, k6,
      k7, k8, k9, k10, k11, k15, k22, k23, k24, k25, k46, k47, le_length, zeros_length]; try omega))
      only [bytes, seg_append_left, seg_append_right,
    List.length_append, DISC_length, List.length_cons, List.length_nil, k6, k7, k8, k9, k10, k11,
        k15, k22, k23, k24, k25, k46, k47, le_length, zeros_length, seg_self, beq_self_eq_true,
    Bool.and_self, Bool.and_true, Bool.true_and, Nat.reduceAdd, Nat.reduceSub]

set_option linter.unusedSimpArgs false in
/-- `decode` of the bytes of a record that fits its Rust types and passes the checks of `valid`
    returns the record. -/
theorem decode_bytes (r : Record) (hf : Fits r) (hv : valid r = true) :
    decode (bytes r) = .ok r := by
  have hh := header_bytes r hf
  have hfb := fields_bytes r hf
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨hl, hd⟩, h8⟩, hz⟩ := hh
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hc : ¬ 4 < r.close_phase := by omega
  simp only [decode, hl, hd, h8, hz, hfb, hc, hv.2, ne_eq, eq_self_iff_true, not_true_eq_false,
    Bool.true_eq_false, ↓reduceIte]

theorem seg_one (b : List Nat) (off : Nat) (h : off + 1 ≤ b.length) :
    ∃ x, seg b off 1 = [x] := by
  have hl := seg_length b off 1 h
  match hs : seg b off 1, hl with
  | [x], _ => exact ⟨x, rfl⟩

set_option linter.unusedSimpArgs false in
/-- Bytes that pass the checks of `header` are the bytes of the fields read from them. -/
theorem bytes_fields (b : List Nat) (hb : Bytes b) (hh : header b = true) :
    bytes (fields b) = b := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨hl, hm⟩, hv⟩, hz⟩ := hh
  have q : ∀ off n, off + n ≤ 576 → le n (leValue (seg b off n)) = seg b off n := by
    intro off n h
    have := le_leValue (seg b off n) (seg_bytes b off n hb)
    rwa [seg_length b off n (by omega)] at this
  have o : ∀ off, off < 576 → [(seg b off 1).headD 0] = seg b off 1 := by
    intro off h
    obtain ⟨x, hx⟩ := seg_one b off (by omega)
    rw [hx]; rfl
  simp only [bytes, fields]
  rw [q 16 2 (by omega), q 18 2 (by omega), q 20 8 (by omega), q 221 2 (by omega),
      q 256 8 (by omega), q 264 8 (by omega), q 272 8 (by omega), q 280 4 (by omega),
      q 284 8 (by omega), q 292 8 (by omega), q 428 8 (by omega), q 436 4 (by omega),
      q 440 2 (by omega), q 442 2 (by omega), q 444 2 (by omega), q 446 2 (by omega),
      q 448 2 (by omega), q 450 2 (by omega), q 452 2 (by omega), q 454 2 (by omega),
      q 456 2 (by omega), q 458 2 (by omega), q 464 8 (by omega), q 472 8 (by omega),
      q 480 8 (by omega), q 488 8 (by omega), q 496 8 (by omega), q 568 8 (by omega),
    o 463 (by omega), o 9 (by omega), o 10 (by omega), o 220 (by omega), o 223 (by omega),
        o 460 (by omega), o 461 (by omega), o 462 (by omega), ← hm, ← hv, ← hz]
  simp (disch := omega) only [seg_append_seg, seg_append_seg']
  exact seg_all b _ (by rw [hl])

set_option linter.unusedSimpArgs false in
/-- `decode` accepts exactly the bytes that pass the checks of `header` and whose fields pass the
    checks of `valid`; it returns these fields. -/
theorem decode_ok_iff (b : List Nat) (r : Record) :
    decode b = .ok r ↔ header b = true ∧ valid (fields b) = true ∧ fields b = r := by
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
    cases h
    refine ⟨?_, ?_, rfl⟩
    · simp only [ne_eq, Decidable.not_not] at h1 h2 h3 h4
      simp only [header, h1, h2, h3, h4, beq_self_eq_true, Bool.and_self]
    · simp only [valid, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      cases hc : consts (fields b)
      · exact absurd hc h6
      · rfl
  · rintro ⟨hh, hv, rfl⟩
    simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hc : ¬ 4 < (fields b).close_phase := by omega
    simp only [decode, h1, h2, h3, h4, hc, hv.2, ne_eq, eq_self_iff_true, not_true_eq_false,
      Bool.true_eq_false, ↓reduceIte]

/-- Bytes that `decode` accepts (of byte values) are the bytes of the record it returns, and that
    record passes the checks of `valid`. -/
theorem bytes_decode (b : List Nat) (hb : Bytes b) (r : Record) (h : decode b = .ok r) :
    valid r = true ∧ bytes r = b := by
  obtain ⟨hh, hv, rfl⟩ := (decode_ok_iff b r).1 h
  exact ⟨hv, bytes_fields b hb hh⟩

/-- The refusals of `decode`, each with its condition, in the order of its checks. -/
theorem decode_length (b : List Nat) (h : b.length ≠ 576) :
    decode b = .error VNEXT_ACCOUNT_LENGTH := by
  simp only [decode, h, ne_eq, not_false_eq_true, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem decode_discriminator (b : List Nat) (h1 : b.length = 576) (h : seg b 0 8 ≠ DISC) :
    decode b = .error VNEXT_ACCOUNT_DISCRIMINATOR := by
  simp only [decode, h1, h, ne_eq, eq_self_iff_true, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem decode_version (b : List Nat) (h1 : b.length = 576) (h2 : seg b 0 8 = DISC)
    (h : seg b 8 1 ≠ [1]) : decode b = .error VNEXT_ACCOUNT_VERSION := by
  simp only [decode, h1, h2, h, ne_eq, eq_self_iff_true, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem decode_reserved (b : List Nat) (h1 : b.length = 576) (h2 : seg b 0 8 = DISC)
    (h3 : seg b 8 1 = [1]) (h : seg b 11 5 ≠ zeros 5) :
    decode b = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [decode, h1, h2, h3, h, ne_eq, eq_self_iff_true, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem decode_close_phase (b : List Nat) (hh : header b = true)
    (h : 4 < (seg b 463 1).headD 0) : decode b = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  have h5 : 4 < (fields b).close_phase := h
  simp only [decode, h1, h2, h3, h4, h5, ne_eq, eq_self_iff_true, not_true_eq_false, ↓reduceIte]

set_option linter.unusedSimpArgs false in
theorem decode_consts (b : List Nat) (hh : header b = true) (h5 : (seg b 463 1).headD 0 ≤ 4)
    (h : consts (fields b) = false) : decode b = .error VNEXT_ACCOUNT_VERSION := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  have h5' : ¬ 4 < (fields b).close_phase := by
    show ¬ 4 < (seg b 463 1).headD 0
    omega
  simp only [decode, h1, h2, h3, h4, h5', h, ne_eq, eq_self_iff_true, not_true_eq_false, ↓reduceIte]

/-- The checks of `consts` in words. -/
theorem consts_iff (r : Record) :
    consts r = true ↔ r.template_id = 17229 ∧ r.template_version = 2 ∧ r.quote_decimals = 6 ∧
        r.collateral_factor_bps = 5000 ∧ r.conversion_mode = 0 ∧ r.capabilities = 523839 ∧
        r.model_version = 1 ∧ r.position_lot_decimals = 6 ∧ r.oracle_enabled = 1 ∧
        r.market_class = 1 := by
  simp [consts, and_assoc]

end Props.MarketCodec
