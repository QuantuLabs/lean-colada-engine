/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CrossAllocationCodec

/-!
# The round trips of the cross allocation record on its specification

The round trips of the cross allocation record on its specification
(`Spec/CrossAllocationCodec.lean`): `decode` of the bytes of a record that fits its Rust types and
passes the check of `encode` returns the record; bytes that `decode` accepts are the bytes of the
record it returns, and that record passes the check. Plain Lean.

Rust source: `state/cross.rs` and `cross.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.CrossAllocationCodec` gives it.

Proven on the specification only; `Headline.CrossAllocationCodec` states them on the extracted
functions.
-/

@[expose] public section

namespace Props.CrossAllocationCodec
open Spec.CodecBytes Spec.CrossAllocationCodec

theorem MAGIC_length : MAGIC.length = 8 := rfl

theorem seg_magic : seg MAGIC 0 8 = MAGIC := rfl

theorem seg_triple0 (a b c : Nat) : seg [a, b, c] 0 1 = [a] := rfl

theorem seg_triple1 (a b c : Nat) : seg [a, b, c] 1 1 = [b] := rfl

theorem seg_triple2 (a b c : Nat) : seg [a, b, c] 2 1 = [c] := rfl

/-- A one-byte segment inside the bytes is the list of its first element. -/
theorem seg_one (b : List Nat) (i : Nat) (h : i + 1 ≤ b.length) : seg b i 1 =
    [(seg b i 1).headD 0] := by
  have hl := seg_length b i 1 h
  match hs : seg b i 1, hl with
  | [x], _ => rfl

theorem bytes_length (r : Record) (h : Fits r) : (bytes r).length = 320 := by
  obtain ⟨-, -, ⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩, -, ⟨h5, -⟩, ⟨h6, -⟩, -⟩ := h
  simp [bytes, MAGIC_length, h1, h2, h3, h4, h5, h6, le_length, zeros_length]

/-- The fields read from the bytes of a record that fits are the record's. -/
theorem fields_bytes (r : Record) (h : Fits r) : fields (bytes r) = r := by
  obtain ⟨-, -, ⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩, hi, ⟨h5, -⟩, ⟨h6, -⟩, hf, hq, ht, hr⟩ := h
  have e0 : leValue (le 8 r.market_incarnation) = r.market_incarnation :=
    leValue_le 8 _ (by simpa using hi)
  have e1 : leValue (le 8 r.funded_basis_atoms) = r.funded_basis_atoms :=
    leValue_le 8 _ (by simpa using hf)
  have e2 : leValue (le 8 r.required_margin_atoms) = r.required_margin_atoms :=
    leValue_le 8 _ (by simpa using hq)
  have e3 : leValue (le 8 r.returnable_atoms) = r.returnable_atoms :=
    leValue_le 8 _ (by simpa using ht)
  have e4 : leValue (le 8 r.revision) = r.revision := leValue_le 8 _ (by simpa using hr)
  simp (disch := (simp only [List.length_append, MAGIC_length, List.length_cons, List.length_nil,
      h1, h2, h3, h4, h5, h6, le_length, zeros_length]; try omega)) only [fields, bytes,
    seg_append_left, seg_append_right, List.length_append, MAGIC_length, List.length_cons,
    List.length_nil, h1, h2, h3, h4, h5, h6, le_length, zeros_length, seg_self, seg_triple1,
    seg_triple2, List.headD_cons, e0, e1, e2, e3, e4, Nat.reduceAdd, Nat.reduceSub]

/-- The bytes of a record that fits pass the checks of `decode`. -/
theorem header_bytes (r : Record) (h : Fits r) : header (bytes r) = true := by
  have hlen := bytes_length r h
  obtain ⟨hst, -, ⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩, -, ⟨h5, -⟩, ⟨h6, -⟩, -⟩ := h
  simp only [header, hlen, beq_self_eq_true, Bool.true_and]
  simp (disch := (simp only [List.length_append, MAGIC_length, List.length_cons, List.length_nil,
      h1, h2, h3, h4, h5, h6, le_length, zeros_length]; try omega)) only [bytes, seg_append_left,
    seg_append_right, List.length_append, MAGIC_length, List.length_cons, List.length_nil, h1, h2,
    h3, h4, h5, h6, le_length, zeros_length, seg_self, seg_triple0, seg_triple1, seg_magic,
    List.headD_cons, beq_self_eq_true, decide_eq_true hst, Bool.and_self, Bool.and_true,
    Bool.true_and, Nat.reduceAdd, Nat.reduceSub]

/-- `decode` of the bytes of a record that fits its Rust types and passes the check of `encode`
    returns the record. -/
theorem decode_bytes (r : Record) (hf : Fits r) (hv : valid r = true) :
    decode (bytes r) = .ok r := by
  simp [decode, header_bytes r hf, fields_bytes r hf, hv]

/-- Bytes that pass the checks of `decode` are the bytes of the fields read from them. -/
theorem bytes_fields (b : List Nat) (hb : Bytes b) (hh : header b = true) :
    bytes (fields b) = b := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨⟨⟨hl, hm⟩, hv⟩, hz1⟩, hz2⟩, -⟩ := hh
  have q : ∀ off n, off + n ≤ 320 → le n (leValue (seg b off n)) = seg b off n := by
    intro off n h
    have := le_leValue (seg b off n) (seg_bytes b off n hb)
    rwa [seg_length b off n (by omega)] at this
  have htriple : [1, (seg b 9 1).headD 0, (seg b 10 1).headD 0] = seg b 8 3 := by
    rw [← seg_append_seg b 8 1 9 2 rfl, ← seg_append_seg b 9 1 10 1 rfl, hv,
      seg_one b 9 (by omega), seg_one b 10 (by omega)]
    rfl
  simp only [bytes, fields]
  rw [q 144 8 (by omega), q 216 8 (by omega), q 224 8 (by omega), q 232 8 (by omega),
    q 240 8 (by omega), ← hm, htriple, ← hz1, ← hz2]
  simp (disch := omega) only [seg_append_seg]
  exact seg_all b _ (by rw [hl])

/-- Bytes that `decode` accepts (of byte values) are the bytes of the record it returns, and that
    record passes the check of `encode`. -/
theorem bytes_decode (b : List Nat) (hb : Bytes b) (r : Record) (h : decode b = .ok r) :
    valid r = true ∧ bytes r = b := by
  unfold decode at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    cases h
    exact ⟨hc.2, bytes_fields b hb hc.1⟩
  · cases h

/-- `decode` refuses only with `InvalidAccountData`. -/
theorem decode_error (b : List Nat) (c : Nat) (h : decode b = .error c) :
    c = INVALID_ACCOUNT_DATA := by
  unfold decode at h
  split at h
  · cases h
  · cases h; rfl

/-- `encode` refuses only with `InvalidAccountData`, exactly on the records that fail its check. -/
theorem encode_error (r : Record) (c : Nat) :
    encode r = .error c ↔ valid r = false ∧ c = INVALID_ACCOUNT_DATA := by
  unfold encode
  cases hv : valid r <;> simp [eq_comm]

end Props.CrossAllocationCodec
