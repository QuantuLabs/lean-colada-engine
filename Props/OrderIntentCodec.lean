/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OrderIntentCodec

/-!
# The round trips of the order intent record on its specification

The round trips of the order intent record on its specification (`Spec/OrderIntentCodec.lean`):
`decode` of the bytes of a record that fits its Rust types and passes the check of `encode`
returns the record; bytes that `decode` accepts are the bytes of the record it returns, and that
record passes the check. Also: the two readings of an `i64` (its 64 bits, the `i64` of 64 bits)
undo each other. Plain Lean.

Rust source: `state/orders.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.OrderIntentCodec` gives it.

Proven on the specification only; `Headline.OrderIntentCodec` states them on the extracted
functions.
-/

@[expose] public section

namespace Props.OrderIntentCodec
open Spec.CodecBytes Spec.OrderIntentCodec

/-! ## The readings of an `i64` -/

/-- The 64 bits of an `i64` are below `2^64`. -/
theorem i64Bits_lt (v : Int) (h : I64 v) : i64Bits v < 2 ^ 64 := by
  unfold i64Bits
  unfold I64 at h
  split <;> omega

/-- The `i64` of the 64 bits of an `i64` is that `i64`. -/
theorem i64Of_i64Bits (v : Int) (h : I64 v) : i64Of (i64Bits v) = v := by
  unfold i64Of i64Bits
  unfold I64 at h
  by_cases hv : v < 0
  · rw [if_pos hv, if_neg (by omega)]
    omega
  · rw [if_neg hv, if_pos (by omega)]
    omega

/-- The 64 bits of the `i64` of 64 bits are those bits. -/
theorem i64Bits_i64Of (n : Nat) (h : n < 2 ^ 64) : i64Bits (i64Of n) = n := by
  unfold i64Of i64Bits
  by_cases hn : n < 2 ^ 63
  · rw [if_pos hn, if_neg (by omega)]
    omega
  · rw [if_neg hn, if_pos (by omega)]
    omega

/-- The `i64` of 64 bits is in the range of `i64`. -/
theorem i64Of_range (n : Nat) (h : n < 2 ^ 64) : I64 (i64Of n) := by
  unfold i64Of I64
  split <;> omega

/-! ## Segments of the bytes -/

theorem MAGIC_length : MAGIC.length = 8 := rfl

theorem seg_magic : seg MAGIC 0 8 = MAGIC := rfl

theorem hdr0 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : seg [a0, a1, a2, a3, a4, a5, a6, a7] 0 1 = [a0] :=
  rfl

theorem hdr1 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : seg [a0, a1, a2, a3, a4, a5, a6, a7] 1 1 = [a1] :=
  rfl

theorem hdr2 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : seg [a0, a1, a2, a3, a4, a5, a6, a7] 2 1 = [a2] :=
  rfl

theorem hdr3 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : seg [a0, a1, a2, a3, a4, a5, a6, a7] 3 1 = [a3] :=
  rfl

theorem hdr4 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : seg [a0, a1, a2, a3, a4, a5, a6, a7] 4 1 = [a4] :=
  rfl

theorem hdr5 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : seg [a0, a1, a2, a3, a4, a5, a6, a7] 5 1 = [a5] :=
  rfl

theorem hdr6 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : seg [a0, a1, a2, a3, a4, a5, a6, a7] 6 1 = [a6] :=
  rfl

theorem hdr7 (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) : seg [a0, a1, a2, a3, a4, a5, a6, a7] 7 1 = [a7] :=
  rfl

/-- A one-byte segment inside the bytes is the list of its first element. -/
theorem seg_one (b : List Nat) (i : Nat) (h : i + 1 ≤ b.length) :
    seg b i 1 = [(seg b i 1).headD 0] := by
  have hl := seg_length b i 1 h
  match hs : seg b i 1, hl with
  | [x], _ => rfl

theorem le8 (v : Nat) (h : v < 2 ^ 64) : leValue (le 8 v) = v := leValue_le 8 v (by simpa using h)

theorem le2 (v : Nat) (h : v < 2 ^ 16) : leValue (le 2 v) = v := leValue_le 2 v (by simpa using h)

/-! ## The round trips -/

theorem bytes_length (r : Record) (h : Fits r) : (bytes r).length = 640 := by
  unfold bytes
  simp only [List.length_append, List.length_cons, List.length_nil, MAGIC_length, h.market.1,
      h.trader_root.1, h.position.1, h.index.1, h.frontier.1,
    h.trading_session.1, h.authorization_lane.1, h.extension.1, h.prev.1, h.next.1, h.sibling.1,
    h.descriptor_hash.1, h.conversion_feed_id.1, le_length, zeros_length]

/-- The fields read from the bytes of a record that fits are the record's. -/
theorem fields_bytes (r : Record) (h : Fits r) : fields (bytes r) = r := by
  have k1 := h.market.1
  have k2 := h.trader_root.1
  have k3 := h.position.1
  have k4 := h.index.1
  have k5 := h.frontier.1
  have k6 := h.trading_session.1
  have k7 := h.authorization_lane.1
  have k8 := h.extension.1
  have k9 := h.prev.1
  have k10 := h.next.1
  have k11 := h.sibling.1
  have k12 := h.descriptor_hash.1
  have k13 := h.conversion_feed_id.1
  unfold fields bytes
  simp (disch := (simp only [MAGIC_length, List.length_cons, List.length_nil, k1, k2, k3, k4, k5,
      k6, k7, k8, k9, k10, k11, k12, k13, le_length, zeros_length]; try omega)) only [
    List.append_assoc, seg_append_left, seg_append_right, MAGIC_length, List.length_cons,
    List.length_nil, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, le_length,
    zeros_length, seg_self, hdr1, hdr2, hdr3, hdr4, hdr5, hdr6, List.headD_cons,
    le8 _ h.market_incarnation, le8 _ h.nonce, le8 _ h.parent_nonce, le8 _ h.oco_group_id,
    le8 _ h.authority_epoch, le8 _ h.position_epoch, le8 _ h.lane_sequence, le8 _ h.expiry_slot,
    le8 _ (i64Bits_lt _ h.expiry_unix_ts), i64Of_i64Bits _ h.expiry_unix_ts,
    le8 _ h.reserved_atoms, le8 _ h.limit_price, le8 _ h.trigger_price,
    le8 _ h.min_execution_price, le8 _ h.max_execution_price,
    le8 _ (i64Bits_lt _ h.signed_size_quote_e6), i64Of_i64Bits _ h.signed_size_quote_e6,
    le8 _ h.max_close_size_quote_e6, le2 _ h.initial_margin_bps, le2 _ h.lane_id,
    le2 _ h.max_slippage_bps, le8 _ h.revision, le8 _ h.created_slot,
    le8 _ (i64Bits_lt _ h.created_unix_ts), i64Of_i64Bits _ h.created_unix_ts,
    le8 _ h.max_live_risk_quote_e6, le8 _ h.max_pool_fee_quote_e6, Nat.reduceAdd, Nat.reduceSub]

set_option linter.unusedSimpArgs false in
/-- The bytes of a record that fits pass the checks of `decode`. -/
theorem header_bytes (r : Record) (h : Fits r) : header (bytes r) = true := by
  have hlen := bytes_length r h
  have k1 := h.market.1
  have k2 := h.trader_root.1
  have k3 := h.position.1
  have k4 := h.index.1
  have k5 := h.frontier.1
  have k6 := h.trading_session.1
  have k7 := h.authorization_lane.1
  have k8 := h.extension.1
  have k9 := h.prev.1
  have k10 := h.next.1
  have k11 := h.sibling.1
  have k12 := h.descriptor_hash.1
  have k13 := h.conversion_feed_id.1
  unfold header
  rw [hlen]
  simp only [beq_self_eq_true, Bool.true_and]
  unfold bytes
  simp (disch := (simp only [MAGIC_length, List.length_cons, List.length_nil, k1, k2, k3, k4, k5,
      k6, k7, k8, k9, k10, k11, k12, k13, le_length, zeros_length]; try omega)) only [
    List.append_assoc, seg_append_left, seg_append_right, MAGIC_length, List.length_cons,
    List.length_nil, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, le_length,
    zeros_length, seg_self, seg_magic, hdr0, hdr7, beq_self_eq_true, Bool.and_self,
    Bool.and_true, Bool.true_and, Nat.reduceAdd, Nat.reduceSub]

/-- `decode` of the bytes of a record that fits its Rust types and passes the check of `encode`
    returns the record. -/
theorem decode_bytes (r : Record) (hf : Fits r) (hv : valid r = true) :
    decode (bytes r) = .ok r := by
  simp [decode, header_bytes r hf, fields_bytes r hf, hv]

/-- Bytes that pass the checks of `decode` are the bytes of the fields read from them. -/
theorem bytes_fields (b : List Nat) (hb : Bytes b) (hh : header b = true) :
    bytes (fields b) = b := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨⟨⟨hl, hm⟩, hv⟩, h15⟩, hz1⟩, hz2⟩ := hh
  have q : ∀ off n, off + n ≤ 640 → le n (leValue (seg b off n)) = seg b off n := by
    intro off n h
    have := le_leValue (seg b off n) (seg_bytes b off n hb)
    rwa [seg_length b off n (by omega)] at this
  have q64 : ∀ off, off + 8 ≤ 640 →
      le 8 (i64Bits (i64Of (leValue (seg b off 8)))) = seg b off 8 := by
    intro off h
    have hlt : leValue (seg b off 8) < 2 ^ 64 := by
      have := leValue_lt (seg b off 8) (seg_bytes b off 8 hb)
      rw [seg_length b off 8 (by omega)] at this
      simpa using this
    rw [i64Bits_i64Of _ hlt]
    exact q off 8 h
  have h8 : [1, (seg b 9 1).headD 0, (seg b 10 1).headD 0, (seg b 11 1).headD 0,
      (seg b 12 1).headD 0, (seg b 13 1).headD 0, (seg b 14 1).headD 0, 0] = seg b 8 8 := by
    rw [← seg_append_seg b 8 1 9 7 rfl, ← seg_append_seg b 9 1 10 6 rfl,
      ← seg_append_seg b 10 1 11 5 rfl, ← seg_append_seg b 11 1 12 4 rfl,
      ← seg_append_seg b 12 1 13 3 rfl, ← seg_append_seg b 13 1 14 2 rfl,
      ← seg_append_seg b 14 1 15 1 rfl, hv, h15, seg_one b 9 (by omega), seg_one b 10 (by omega),
      seg_one b 11 (by omega), seg_one b 12 (by omega), seg_one b 13 (by omega),
      seg_one b 14 (by omega)]
    rfl
  unfold bytes fields
  dsimp only
  rw [q 48 8 (by omega), q 408 8 (by omega), q 416 8 (by omega), q 424 8 (by omega),
    q 432 8 (by omega), q 440 8 (by omega), q 448 8 (by omega), q 456 8 (by omega),
    q64 464 (by omega), q 472 8 (by omega), q 480 8 (by omega), q 488 8 (by omega),
    q 496 8 (by omega), q 504 8 (by omega), q64 512 (by omega), q 520 8 (by omega),
    q 528 2 (by omega), q 530 2 (by omega), q 532 2 (by omega), q 536 8 (by omega),
    q 544 8 (by omega), q64 552 (by omega), q 592 8 (by omega), q 600 8 (by omega), ← hm, h8,
    ← hz1, ← hz2]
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

end Props.OrderIntentCodec
