/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.PositionCodec
public import Props.ByteLayout

/-!
# Headline theorems on the extracted codec of `PositionVNext`

Headline theorems on the extracted codec of `PositionVNext` (`state/accounts.rs`,
programs/engine at commit d8a4d29f), from `Interface.PositionCodec`: the encoder and the decoder
always return; the encoder returns `Ok` exactly when the fee check and the validation accept, the
bytes of an `Ok` laid out field by field (`Layout`); the decoder refuses exactly the inputs that
are not the bytes of an accepted position; `decode ∘ encode` and `encode ∘ decode` are the
identity; every refusal is `InvalidAccountData`.

The theorems take the `Refines` statements of `Interface.PositionCodec` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.PositionCodec
open Interface.PositionCodec Props.ByteLayout

variable {m : Model}

/-- `validate_locked_fee_bps` accepts a fee exactly when it is 0 or in 100..=5000. -/
theorem fee_ok_iff (h : EncodeRefines m) (v : Std.U16) :
    m.validate_locked_fee_bps v = ok (.Ok ()) ↔ (v.val = 0 ∨ (100 ≤ v.val ∧ v.val ≤ 5000)) := by
  constructor
  · intro hv
    by_contra hn
    obtain ⟨e, he, -⟩ := (h.fee v).2 hn
    rw [hv] at he
    cases Result.ok_injective he
  · exact (h.fee v).1

/-- `PositionVNext::encode` returns on every position (no panic, no divergence): the hypothesis
    "the encoder returns on the position" holds for every position. -/
theorem encode_returns (h : EncodeRefines m) (s : m.S) : ∃ y, m.encode s = ok y := by
  by_cases hc : m.validate_locked_fee_bps (m.fields s).locked_fee_bps = ok (.Ok ()) ∧
      m.validate_intrinsic s = ok (.Ok ())
  · obtain ⟨a, ha, -⟩ := h.encode_ok s hc.1 hc.2
    exact ⟨_, ha⟩
  · obtain ⟨e, he, -⟩ := h.encode_err s hc
    exact ⟨_, he⟩

/-- `PositionVNext::encode` returns `Ok` exactly when the fee is 0 or in 100..=5000 and
    `validate_intrinsic` accepts the position. -/
theorem encode_ok_iff (h : EncodeRefines m) (s : m.S) :
    (∃ a, m.encode s = ok (.Ok a)) ↔
      (((m.fields s).locked_fee_bps.val = 0 ∨
          (100 ≤ (m.fields s).locked_fee_bps.val ∧ (m.fields s).locked_fee_bps.val ≤ 5000)) ∧
        m.validate_intrinsic s = ok (.Ok ())) := by
  rw [← fee_ok_iff h]
  constructor
  · rintro ⟨a, ha⟩
    by_contra hc
    obtain ⟨e, he, -⟩ := h.encode_err s hc
    rw [ha] at he
    cases Result.ok_injective he
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, -⟩ := h.encode_ok s h1 h2
    exact ⟨a, ha⟩

/-- The bytes `PositionVNext::encode` writes are laid out as `Layout` of the position's fields:
    each field at its offset, the flag byte at 413, the zero bytes. -/
theorem encode_layout (h : EncodeRefines m) (s : m.S) (a : Array Std.U8 416#usize)
    (ha : m.encode s = ok (.Ok a)) : Layout a.val (m.fields s) := by
  by_cases hc : m.validate_locked_fee_bps (m.fields s).locked_fee_bps = ok (.Ok ()) ∧
      m.validate_intrinsic s = ok (.Ok ())
  · obtain ⟨a', ha', hl⟩ := h.encode_ok s hc.1 hc.2
    rw [ha] at ha'
    cases Result.ok_injective ha'
    exact hl
  · obtain ⟨e, he, -⟩ := h.encode_err s hc
    rw [ha] at he
    cases Result.ok_injective he

/-- Every refusal of `PositionVNext::encode` is `InvalidAccountData`. -/
theorem encode_err_code (h : EncodeRefines m) (s : m.S) (e : m.E)
    (he : m.encode s = ok (.Err e)) : m.code e = INVALID_ACCOUNT_DATA := by
  by_cases hc : m.validate_locked_fee_bps (m.fields s).locked_fee_bps = ok (.Ok ()) ∧
      m.validate_intrinsic s = ok (.Ok ())
  · obtain ⟨a, ha, -⟩ := h.encode_ok s hc.1 hc.2
    rw [ha] at he
    cases Result.ok_injective he
  · obtain ⟨e', he', hcode⟩ := h.encode_err s hc
    rw [he] at he'
    cases Result.ok_injective he'
    exact hcode

theorem magic_len : MAGIC.length = 8 := rfl

/-- The bytes of a position are fixed by its fields: two byte strings laid out as `Layout` of the
    same fields are equal (every byte is a field byte, a flag byte or a zero byte). -/
theorem layout_bytes (b b' : List Std.U8) (f : Fields) (h : Layout b f) (h' : Layout b' f) :
    b = b' := by
  obtain ⟨hl, h0, h8, h9, h10, hz11, h16, h48, h56, h88, h120, h152, h160, h168, h176, h184, h192,
      h200, h216, h232, h240, h242, h248, hz244, h256, h264, h272, h280, h288, h296, h304, h336,
      h368, h376, h378, h379, h380, h412, h413, hz414⟩ := h
  obtain ⟨gl, g0, g8, g9, g10, gz11, g16, g48, g56, g88, g120, g152, g160, g168, g176, g184, g192,
      g200, g216, g232, g240, g242, g248, gz244, g256, g264, g272, g280, g288, g296, g304, g336,
      g368, g376, g378, g379, g380, g412, g413, gz414⟩ := h'
  have s0 : b.slice 0 8 = b'.slice 0 8 := by
    have := Eq.trans h0 (Eq.symm g0)
    rwa [magic_len] at this
  have s8 : b.slice 8 9 = b'.slice 8 9 := by
    have := Eq.trans h8 (Eq.symm g8)
    rwa [List.length_singleton] at this
  have s9 : b.slice 9 10 = b'.slice 9 10 := by
    have := Eq.trans h9 (Eq.symm g9)
    rwa [List.length_singleton] at this
  have s10 : b.slice 10 11 = b'.slice 10 11 := by
    have := Eq.trans h10 (Eq.symm g10)
    rwa [List.length_singleton] at this
  have s11 : b.slice 11 16 = b'.slice 11 16 := slice_eq_of_zeros (by omega) (by omega) hz11 gz11
  have s16 : b.slice 16 48 = b'.slice 16 48 := by
    have := Eq.trans h16 (Eq.symm g16)
    rwa [len_a32] at this
  have s48 : b.slice 48 56 = b'.slice 48 56 := by
    have := Eq.trans h48 (Eq.symm g48)
    rwa [len_u64] at this
  have s56 : b.slice 56 88 = b'.slice 56 88 := by
    have := Eq.trans h56 (Eq.symm g56)
    rwa [len_a32] at this
  have s88 : b.slice 88 120 = b'.slice 88 120 := by
    have := Eq.trans h88 (Eq.symm g88)
    rwa [len_a32] at this
  have s120 : b.slice 120 152 = b'.slice 120 152 := by
    have := Eq.trans h120 (Eq.symm g120)
    rwa [len_a32] at this
  have s152 : b.slice 152 160 = b'.slice 152 160 := by
    have := Eq.trans h152 (Eq.symm g152)
    rwa [len_u64] at this
  have s160 : b.slice 160 168 = b'.slice 160 168 := by
    have := Eq.trans h160 (Eq.symm g160)
    rwa [len_i64] at this
  have s168 : b.slice 168 176 = b'.slice 168 176 := by
    have := Eq.trans h168 (Eq.symm g168)
    rwa [len_u64] at this
  have s176 : b.slice 176 184 = b'.slice 176 184 := by
    have := Eq.trans h176 (Eq.symm g176)
    rwa [len_u64] at this
  have s184 : b.slice 184 192 = b'.slice 184 192 := by
    have := Eq.trans h184 (Eq.symm g184)
    rwa [len_u64] at this
  have s192 : b.slice 192 200 = b'.slice 192 200 := by
    have := Eq.trans h192 (Eq.symm g192)
    rwa [len_i64] at this
  have s200 : b.slice 200 216 = b'.slice 200 216 := by
    have := Eq.trans h200 (Eq.symm g200)
    rwa [len_i128] at this
  have s216 : b.slice 216 232 = b'.slice 216 232 := by
    have := Eq.trans h216 (Eq.symm g216)
    rwa [len_i128] at this
  have s232 : b.slice 232 240 = b'.slice 232 240 := by
    have := Eq.trans h232 (Eq.symm g232)
    rwa [len_u64] at this
  have s240 : b.slice 240 242 = b'.slice 240 242 := by
    have := Eq.trans h240 (Eq.symm g240)
    rwa [len_u16] at this
  have s242 : b.slice 242 244 = b'.slice 242 244 := by
    have := Eq.trans h242 (Eq.symm g242)
    rwa [len_u16] at this
  have s244 : b.slice 244 248 = b'.slice 244 248 := slice_eq_of_zeros
      (by omega) (by omega) hz244 gz244
  have s248 : b.slice 248 256 = b'.slice 248 256 := by
    have := Eq.trans h248 (Eq.symm g248)
    rwa [len_u64] at this
  have s256 : b.slice 256 264 = b'.slice 256 264 := by
    have := Eq.trans h256 (Eq.symm g256)
    rwa [len_u64] at this
  have s264 : b.slice 264 272 = b'.slice 264 272 := by
    have := Eq.trans h264 (Eq.symm g264)
    rwa [len_u64] at this
  have s272 : b.slice 272 280 = b'.slice 272 280 := by
    have := Eq.trans h272 (Eq.symm g272)
    rwa [len_u64] at this
  have s280 : b.slice 280 288 = b'.slice 280 288 := by
    have := Eq.trans h280 (Eq.symm g280)
    rwa [len_u64] at this
  have s288 : b.slice 288 296 = b'.slice 288 296 := by
    have := Eq.trans h288 (Eq.symm g288)
    rwa [len_u64] at this
  have s296 : b.slice 296 304 = b'.slice 296 304 := by
    have := Eq.trans h296 (Eq.symm g296)
    rwa [len_u64] at this
  have s304 : b.slice 304 336 = b'.slice 304 336 := by
    have := Eq.trans h304 (Eq.symm g304)
    rwa [len_a32] at this
  have s336 : b.slice 336 368 = b'.slice 336 368 := by
    have := Eq.trans h336 (Eq.symm g336)
    rwa [len_a32] at this
  have s368 : b.slice 368 376 = b'.slice 368 376 := by
    have := Eq.trans h368 (Eq.symm g368)
    rwa [len_u64] at this
  have s376 : b.slice 376 378 = b'.slice 376 378 := by
    have := Eq.trans h376 (Eq.symm g376)
    rwa [len_u16] at this
  have s378 : b.slice 378 379 = b'.slice 378 379 := by
    have := Eq.trans h378 (Eq.symm g378)
    rwa [List.length_singleton] at this
  have s379 : b.slice 379 380 = b'.slice 379 380 := by
    have := Eq.trans h379 (Eq.symm g379)
    rwa [List.length_singleton] at this
  have s380 : b.slice 380 412 = b'.slice 380 412 := by
    have := Eq.trans h380 (Eq.symm g380)
    rwa [len_a32] at this
  have s412 : b.slice 412 413 = b'.slice 412 413 := by
    have := Eq.trans h412 (Eq.symm g412)
    rwa [List.length_singleton] at this
  have s413 : b.slice 413 414 = b'.slice 413 414 := by
    have := Eq.trans h413 (Eq.symm g413)
    rwa [List.length_singleton] at this
  have s414 : b.slice 414 416 = b'.slice 414 416 := slice_eq_of_zeros
      (by omega) (by omega) hz414 gz414
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 416
  · by_cases c0 : i < 8
    · exact get_of_slice (by omega) (by omega) s0 (by omega) c0
    by_cases c8 : i < 9
    · exact get_of_slice (by omega) (by omega) s8 (by omega) c8
    by_cases c9 : i < 10
    · exact get_of_slice (by omega) (by omega) s9 (by omega) c9
    by_cases c10 : i < 11
    · exact get_of_slice (by omega) (by omega) s10 (by omega) c10
    by_cases c11 : i < 16
    · exact get_of_slice (by omega) (by omega) s11 (by omega) c11
    by_cases c16 : i < 48
    · exact get_of_slice (by omega) (by omega) s16 (by omega) c16
    by_cases c48 : i < 56
    · exact get_of_slice (by omega) (by omega) s48 (by omega) c48
    by_cases c56 : i < 88
    · exact get_of_slice (by omega) (by omega) s56 (by omega) c56
    by_cases c88 : i < 120
    · exact get_of_slice (by omega) (by omega) s88 (by omega) c88
    by_cases c120 : i < 152
    · exact get_of_slice (by omega) (by omega) s120 (by omega) c120
    by_cases c152 : i < 160
    · exact get_of_slice (by omega) (by omega) s152 (by omega) c152
    by_cases c160 : i < 168
    · exact get_of_slice (by omega) (by omega) s160 (by omega) c160
    by_cases c168 : i < 176
    · exact get_of_slice (by omega) (by omega) s168 (by omega) c168
    by_cases c176 : i < 184
    · exact get_of_slice (by omega) (by omega) s176 (by omega) c176
    by_cases c184 : i < 192
    · exact get_of_slice (by omega) (by omega) s184 (by omega) c184
    by_cases c192 : i < 200
    · exact get_of_slice (by omega) (by omega) s192 (by omega) c192
    by_cases c200 : i < 216
    · exact get_of_slice (by omega) (by omega) s200 (by omega) c200
    by_cases c216 : i < 232
    · exact get_of_slice (by omega) (by omega) s216 (by omega) c216
    by_cases c232 : i < 240
    · exact get_of_slice (by omega) (by omega) s232 (by omega) c232
    by_cases c240 : i < 242
    · exact get_of_slice (by omega) (by omega) s240 (by omega) c240
    by_cases c242 : i < 244
    · exact get_of_slice (by omega) (by omega) s242 (by omega) c242
    by_cases c244 : i < 248
    · exact get_of_slice (by omega) (by omega) s244 (by omega) c244
    by_cases c248 : i < 256
    · exact get_of_slice (by omega) (by omega) s248 (by omega) c248
    by_cases c256 : i < 264
    · exact get_of_slice (by omega) (by omega) s256 (by omega) c256
    by_cases c264 : i < 272
    · exact get_of_slice (by omega) (by omega) s264 (by omega) c264
    by_cases c272 : i < 280
    · exact get_of_slice (by omega) (by omega) s272 (by omega) c272
    by_cases c280 : i < 288
    · exact get_of_slice (by omega) (by omega) s280 (by omega) c280
    by_cases c288 : i < 296
    · exact get_of_slice (by omega) (by omega) s288 (by omega) c288
    by_cases c296 : i < 304
    · exact get_of_slice (by omega) (by omega) s296 (by omega) c296
    by_cases c304 : i < 336
    · exact get_of_slice (by omega) (by omega) s304 (by omega) c304
    by_cases c336 : i < 368
    · exact get_of_slice (by omega) (by omega) s336 (by omega) c336
    by_cases c368 : i < 376
    · exact get_of_slice (by omega) (by omega) s368 (by omega) c368
    by_cases c376 : i < 378
    · exact get_of_slice (by omega) (by omega) s376 (by omega) c376
    by_cases c378 : i < 379
    · exact get_of_slice (by omega) (by omega) s378 (by omega) c378
    by_cases c379 : i < 380
    · exact get_of_slice (by omega) (by omega) s379 (by omega) c379
    by_cases c380 : i < 412
    · exact get_of_slice (by omega) (by omega) s380 (by omega) c380
    by_cases c412 : i < 413
    · exact get_of_slice (by omega) (by omega) s412 (by omega) c412
    by_cases c413 : i < 414
    · exact get_of_slice (by omega) (by omega) s413 (by omega) c413
    exact get_of_slice (by omega) (by omega) s414 (by omega) (by omega)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The two checks of an `Ok` of `PositionVNext::encode`: the fee and the validation accept. -/
theorem encode_checks (h : EncodeRefines m) (s : m.S) (a : Array Std.U8 416#usize)
    (ha : m.encode s = ok (.Ok a)) :
    m.validate_locked_fee_bps (m.fields s).locked_fee_bps = ok (.Ok ()) ∧
      m.validate_intrinsic s = ok (.Ok ()) := by
  by_contra hc
  obtain ⟨e, he, -⟩ := h.encode_err s hc
  rw [ha] at he
  cases Result.ok_injective he

/-- `PositionVNext::decode` returns on every input (no panic, no divergence). -/
theorem decode_returns (hd : DecodeRefines m) (b : Slice Std.U8) : ∃ y, m.decode b = ok y := by
  obtain ⟨y, hy, -⟩ := hd.decode b
  exact ⟨y, hy⟩

/-- Every refusal of `PositionVNext::decode` is `InvalidAccountData`. -/
theorem decode_err_code (hd : DecodeRefines m) (b : Slice Std.U8) (e : m.E)
    (he : m.decode b = ok (.Err e)) : m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨y, hy, hm⟩ := hd.decode b
  rw [he] at hy
  cases Result.ok_injective hy
  exact hm.1

/-- An input `PositionVNext::decode` accepts is laid out as `Layout` of the position decoded,
    whose `pnl_remainder` is zero and which the fee check and the validation accept. -/
theorem decode_ok_layout (hd : DecodeRefines m) (b : Slice Std.U8) (s : m.S)
    (hs : m.decode b = ok (.Ok s)) :
    Layout b.val (m.fields s) ∧ (m.fields s).pnl_remainder = 0#i128 ∧
      m.validate_locked_fee_bps (m.fields s).locked_fee_bps = ok (.Ok ()) ∧
      m.validate_intrinsic s = ok (.Ok ()) := by
  obtain ⟨y, hy, hm⟩ := hd.decode b
  rw [hs] at hy
  cases Result.ok_injective hy
  exact hm

/-- `PositionVNext::decode` refuses exactly the inputs that are not the bytes of a position the
    fee check and the validation accept. -/
theorem decode_refused_iff (hd : DecodeRefines m) (b : Slice Std.U8) :
    (∃ e, m.decode b = ok (.Err e)) ↔
      ¬ ∃ s, Layout b.val (m.fields s) ∧
        m.validate_locked_fee_bps (m.fields s).locked_fee_bps = ok (.Ok ()) ∧
        m.validate_intrinsic s = ok (.Ok ()) := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨y, hy, hm⟩ := hd.decode b
    rw [he] at hy
    cases Result.ok_injective hy
    exact hm.2
  · intro hn
    obtain ⟨y, hy, hm⟩ := hd.decode b
    cases y with
    | Ok s => exact absurd ⟨s, hm.1, hm.2.2⟩ hn
    | Err e => exact ⟨e, hy⟩

/-- `decode ∘ encode = id`: decoding the bytes `PositionVNext::encode` writes gives back the
    position. -/
theorem decode_encode (he : EncodeRefines m) (hd : DecodeRefines m) (s : m.S)
    (a : Array Std.U8 416#usize) (ha : m.encode s = ok (.Ok a)) :
    m.decode (Array.to_slice a) = ok (.Ok s) := by
  have hl := encode_layout he s a ha
  have hc := encode_checks he s a ha
  obtain ⟨y, hy, hm⟩ := hd.decode (Array.to_slice a)
  rw [hy]
  cases y with
  | Ok s' =>
    obtain ⟨hl', hp', -, -⟩ := hm
    rw [Array.val_to_slice] at hl'
    rw [hd.unique _ s' s hl' hl (by rw [hp', hd.pnl_of_valid s hc.2])]
  | Err e =>
    exact absurd ⟨s, by rw [Array.val_to_slice]; exact hl, hc.1, hc.2⟩ hm.2

/-- `encode ∘ decode = id`: on an input `PositionVNext::decode` accepts, encoding the position
    decoded gives back the input, byte for byte (no byte is ignored). -/
theorem encode_decode (he : EncodeRefines m) (hd : DecodeRefines m) (b : Slice Std.U8)
    (s : m.S) (hb : m.decode b = ok (.Ok s)) :
    ∃ a, m.encode s = ok (.Ok a) ∧ a.val = b.val := by
  obtain ⟨hl, -, hf, hv⟩ := decode_ok_layout hd b s hb
  obtain ⟨a, ha, hla⟩ := he.encode_ok s hf hv
  exact ⟨a, ha, layout_bytes _ _ _ hla hl⟩

end Headline.PositionCodec
