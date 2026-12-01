/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.RewardCodec

/-!
# The round trips of the close reward record on its specification

The round trips of the close reward record on its specification (`Spec/RewardCodec.lean`):
`decode` of the bytes of a record that fits its Rust types and passes the check of `encode`
returns the record; bytes that `decode` accepts are the bytes of the record it returns, and that
record passes the check. Plain Lean.

Rust source: `state/reward.rs` under `programs/engine/src` at commit d8a4d29f, as `Spec.RewardCodec`
gives it.

Proven on the specification only; `Headline.RewardCodec` states them on the extracted functions.
-/

@[expose] public section

namespace Props.RewardCodec
open Spec.CodecBytes Spec.RewardCodec

theorem MAGIC_length : MAGIC.length = 8 := rfl

theorem seg_magic : seg MAGIC 0 8 = MAGIC := rfl

theorem seg_pair_left (a c : Nat) : seg [a, c] 0 1 = [a] := rfl

theorem seg_pair_right (a c : Nat) : seg [a, c] 1 1 = [c] := rfl

theorem bytes_length (r : Record) (h : Fits r) : (bytes r).length = 192 := by
  obtain ⟨-, ⟨h1, -⟩, ⟨h2, -⟩, -, ⟨h3, -⟩, ⟨h4, -⟩, -⟩ := h
  simp [bytes, MAGIC_length, h1, h2, h3, h4, le_length, zeros_length]

/-- The fields read from the bytes of a record that fits are the record's. -/
theorem fields_bytes (r : Record) (h : Fits r) : fields (bytes r) = r := by
  obtain ⟨hb, ⟨h1, -⟩, ⟨h2, -⟩, hi, ⟨h3, -⟩, ⟨h4, -⟩, hl, hs, hr, hp, he⟩ := h
  have e1 : leValue (le 8 r.market_incarnation) = r.market_incarnation :=
    leValue_le 8 _ (by simpa using hi)
  have e2 : leValue (le 8 r.liquidation_atoms) = r.liquidation_atoms :=
    leValue_le 8 _ (by simpa using hl)
  have e3 : leValue (le 8 r.settlement_atoms) = r.settlement_atoms :=
    leValue_le 8 _ (by simpa using hs)
  have e4 : leValue (le 8 r.reward_revision) = r.reward_revision :=
    leValue_le 8 _ (by simpa using hr)
  have e5 : leValue (le 8 r.paid_nonce) = r.paid_nonce := leValue_le 8 _ (by simpa using hp)
  have e6 : leValue (le 4 r.settlement_epoch) = r.settlement_epoch :=
    leValue_le 4 _ (by simpa using he)
  simp (disch := (simp only [List.length_append, MAGIC_length, List.length_cons, List.length_nil,
      h1, h2, h3, h4, le_length, zeros_length]; try omega)) only [fields, bytes, seg_append_left,
    seg_append_right, List.length_append, MAGIC_length, List.length_cons, List.length_nil, h1, h2,
    h3, h4, le_length, zeros_length, seg_self, seg_pair_right, List.headD_cons, e1, e2, e3, e4, e5,
    e6, Nat.reduceAdd, Nat.reduceSub]
  try rfl

/-- The bytes of a record that fits pass the checks of `decode`. -/
theorem header_bytes (r : Record) (h : Fits r) : header (bytes r) = true := by
  have hlen := bytes_length r h
  obtain ⟨hb, ⟨h1, -⟩, ⟨h2, -⟩, hi, ⟨h3, -⟩, ⟨h4, -⟩, -⟩ := h
  simp only [header, hlen, beq_self_eq_true, Bool.true_and]
  simp (disch := (simp only [List.length_append, MAGIC_length, List.length_cons, List.length_nil,
      h1, h2, h3, h4, le_length, zeros_length]; try omega)) only [bytes, seg_append_left,
    seg_append_right, List.length_append, MAGIC_length, List.length_cons, List.length_nil, h1, h2,
    h3, h4, le_length, zeros_length, seg_self, seg_pair_left, seg_magic, beq_self_eq_true,
    Bool.and_self, Bool.and_true, Bool.true_and, Nat.reduceAdd, Nat.reduceSub]

/-- `decode` of the bytes of a record that fits its Rust types and passes the check of `encode`
    returns the record. -/
theorem decode_bytes (r : Record) (hf : Fits r) (hv : valid r = true) :
    decode (bytes r) = .ok r := by
  simp [decode, header_bytes r hf, fields_bytes r hf, hv]

/-- Bytes that pass the checks of `decode` are the bytes of the fields read from them. -/
theorem bytes_fields (b : List Nat) (hb : Bytes b) (hh : header b = true) :
    bytes (fields b) = b := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨⟨hl, hm⟩, hv⟩, hz1⟩, hz2⟩ := hh
  have q : ∀ off n, off + n ≤ 192 → le n (leValue (seg b off n)) = seg b off n := by
    intro off n h
    have := le_leValue (seg b off n) (seg_bytes b off n hb)
    rwa [seg_length b off n (by omega)] at this
  obtain ⟨x, hx⟩ : ∃ x, seg b 9 1 = [x] := by
    have h9 := seg_length b 9 1 (by omega)
    match hs : seg b 9 1, h9 with
    | [x], _ => exact ⟨x, rfl⟩
  have hpair : [1, (seg b 9 1).headD 0] = seg b 8 2 := by
    rw [← seg_append_seg b 8 1 9 1 rfl, hv, hx]
    rfl
  simp only [bytes, fields]
  rw [q 80 8 (by omega), q 152 8 (by omega), q 160 8 (by omega), q 168 8 (by omega),
    q 176 8 (by omega), q 184 4 (by omega), ← hm, hpair, ← hz1, ← hz2]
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

end Props.RewardCodec
