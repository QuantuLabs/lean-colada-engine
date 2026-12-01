/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.EpisodeCodec

/-!
# The round trips of the episode record on its specification

The round trips of the episode record on its specification (`Spec/EpisodeCodec.lean`): `decode`
of the bytes of a record that fits its Rust types and passes the checks of `encode` returns the
record; bytes that `decode` accepts are the bytes of the record it returns, and that record
passes the checks; what each refusal means. Plain Lean.

Rust source: `state/episode.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.EpisodeCodec` gives it.

Proven on the specification only; `Headline.EpisodeCodec` states them on the extracted functions.
-/

@[expose] public section

namespace Props.EpisodeCodec
open Spec.CodecBytes Spec.EpisodeCodec

theorem MAGIC_length : MAGIC.length = 8 := rfl

theorem seg_magic : seg MAGIC 0 8 = MAGIC := rfl

theorem seg_quad_0 (a b c d : Nat) : seg [a, b, c, d] 0 1 = [a] := rfl

theorem seg_quad_1 (a b c d : Nat) : seg [a, b, c, d] 1 1 = [b] := rfl

theorem seg_quad_2 (a b c d : Nat) : seg [a, b, c, d] 2 1 = [c] := rfl

theorem seg_quad_3 (a b c d : Nat) : seg [a, b, c, d] 3 1 = [d] := rfl

theorem bytes_length (r : Record) (h : Fits r) : (bytes r).length = 256 := by
  obtain ⟨-, -, -, ⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩, -⟩ := h
  simp [bytes, MAGIC_length, h1, h2, h3, h4, le_length, zeros_length]

/-- The fields read from the bytes of a record that fits are the record's. -/
theorem fields_bytes (r : Record) (h : Fits r) : fields (bytes r) = r := by
  obtain ⟨-, -, -, ⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10,
    i11⟩ := h
  have e1 : leValue (le 8 r.market_incarnation) = r.market_incarnation := leValue_le 8 _ i1
  have e2 : leValue (le 8 r.position_epoch) = r.position_epoch := leValue_le 8 _ i2
  have e3 : leValue (le 8 r.opened_slot) = r.opened_slot := leValue_le 8 _ i3
  have e4 : leValue (le 8 r.opened_unix_ts) = r.opened_unix_ts := leValue_le 8 _ i4
  have e5 : leValue (le 8 r.sealed_slot) = r.sealed_slot := leValue_le 8 _ i5
  have e6 : leValue (le 8 r.sealed_unix_ts) = r.sealed_unix_ts := leValue_le 8 _ i6
  have e7 : leValue (le 8 r.basis_quote_e6) = r.basis_quote_e6 := leValue_le 8 _ i7
  have e8 : leValue (le 8 r.gross_credit_quote_e6) = r.gross_credit_quote_e6 :=
    leValue_le 8 _ i8
  have e9 : leValue (le 8 r.loss_quote_e6) = r.loss_quote_e6 := leValue_le 8 _ i9
  have e10 : leValue (le 8 r.fee_quote_e6) = r.fee_quote_e6 := leValue_le 8 _ i10
  have e11 : leValue (le 8 r.final_nonce) = r.final_nonce := leValue_le 8 _ i11
  simp (disch := (simp only [List.length_append, MAGIC_length, List.length_cons, List.length_nil,
      h1, h2, h3, h4, le_length, zeros_length]; try omega)) only [fields, bytes, seg_append_left,
    seg_append_right, List.length_append, MAGIC_length, List.length_cons, List.length_nil, h1, h2,
    h3, h4, le_length, zeros_length, seg_self, seg_quad_1, seg_quad_2, seg_quad_3, List.headD_cons,
    e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, Nat.reduceAdd, Nat.reduceSub]
  try rfl

/-- The bytes of a record that fits pass the checks of `decode`. -/
theorem header_bytes (r : Record) (h : Fits r) : header (bytes r) = true := by
  have hlen := bytes_length r h
  obtain ⟨-, -, -, ⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩, -⟩ := h
  simp only [header, hlen, beq_self_eq_true, Bool.true_and]
  simp (disch := (simp only [List.length_append, MAGIC_length, List.length_cons, List.length_nil,
      h1, h2, h3, h4, le_length, zeros_length]; try omega)) only [bytes, seg_append_left,
    seg_append_right, List.length_append, MAGIC_length, List.length_cons, List.length_nil, h1, h2,
    h3, h4, le_length, zeros_length, seg_self, seg_quad_0, seg_magic, beq_self_eq_true,
    Bool.and_self, Bool.and_true, Bool.true_and, Nat.reduceAdd, Nat.reduceSub]

/-- `decode` of the bytes of a record that fits its Rust types and passes the checks of `encode`
    returns the record. -/
theorem decode_bytes (r : Record) (hf : Fits r) (hv : valid r = true) :
    decode (bytes r) = .ok r := by
  simp [decode, header_bytes r hf, fields_bytes r hf, hv]

theorem seg_one (b : List Nat) (off : Nat) (h : off + 1 ≤ b.length) :
    ∃ x, seg b off 1 = [x] := by
  have hl := seg_length b off 1 h
  match hs : seg b off 1, hl with
  | [x], _ => exact ⟨x, rfl⟩

/-- Bytes that pass the checks of `decode` are the bytes of the fields read from them. -/
theorem bytes_fields (b : List Nat) (hb : Bytes b) (hh : header b = true) :
    bytes (fields b) = b := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨⟨hl, hm⟩, hv⟩, hz1⟩, hz2⟩ := hh
  have q : ∀ off n, off + n ≤ 256 → le n (leValue (seg b off n)) = seg b off n := by
    intro off n h
    have := le_leValue (seg b off n) (seg_bytes b off n hb)
    rwa [seg_length b off n (by omega)] at this
  obtain ⟨x9, hx9⟩ := seg_one b 9 (by omega)
  obtain ⟨x10, hx10⟩ := seg_one b 10 (by omega)
  obtain ⟨x11, hx11⟩ := seg_one b 11 (by omega)
  have hquad : [1, (seg b 9 1).headD 0, (seg b 10 1).headD 0, (seg b 11 1).headD 0] =
      seg b 8 4 := by
    rw [← seg_append_seg b 8 1 9 3 rfl, ← seg_append_seg b 9 1 10 2 rfl,
      ← seg_append_seg b 10 1 11 1 rfl, hv, hx9, hx10, hx11]
    rfl
  simp only [bytes, fields]
  rw [q 144 8 (by omega), q 152 8 (by omega), q 160 8 (by omega), q 168 8 (by omega),
    q 176 8 (by omega), q 184 8 (by omega), q 192 8 (by omega), q 200 8 (by omega),
    q 208 8 (by omega), q 216 8 (by omega), q 224 8 (by omega), ← hm, hquad, ← hz1, ← hz2]
  simp (disch := omega) only [seg_append_seg]
  exact seg_all b _ (by rw [hl])

/-- Bytes that `decode` accepts (of byte values) are the bytes of the record it returns, and that
    record passes the checks of `encode`. -/
theorem bytes_decode (b : List Nat) (hb : Bytes b) (r : Record) (h : decode b = .ok r) :
    valid r = true ∧ bytes r = b := by
  unfold decode at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    cases h
    exact ⟨hc.2, bytes_fields b hb hc.1⟩
  · cases h

/-- `decode` refuses only with `InvalidAccountData`, exactly on the bytes that fail its checks or
    whose fields fail the checks of `encode`. -/
theorem decode_error (b : List Nat) (c : Nat) :
    decode b = .error c ↔ (header b && valid (fields b)) = false ∧ c = INVALID_ACCOUNT_DATA := by
  unfold decode
  cases hv : (header b && valid (fields b)) <;> simp [eq_comm]

/-- `encode` refuses only with `InvalidAccountData`, exactly on the records that fail its checks. -/
theorem encode_error (r : Record) (c : Nat) :
    encode r = .error c ↔ valid r = false ∧ c = INVALID_ACCOUNT_DATA := by
  unfold encode
  cases hv : valid r <;> simp [eq_comm]

/-- The checks of `encode` in words: the status is 1, 2 or 3, the flags are below 8, and an armed
    episode (status 1) has a sealed slot, a sealed timestamp and a final nonce of 0. -/
theorem valid_iff (r : Record) :
    valid r = true ↔ (r.status = 1 ∨ r.status = 2 ∨ r.status = 3) ∧ r.flags < 8 ∧
      (r.status = 1 → r.sealed_slot = 0 ∧ r.sealed_unix_ts = 0 ∧ r.final_nonce = 0) := by
  unfold valid
  by_cases h1 : r.status = 1 <;> by_cases h2 : r.status = 2 <;> by_cases h3 : r.status = 3 <;>
    simp_all [and_assoc]

end Props.EpisodeCodec
