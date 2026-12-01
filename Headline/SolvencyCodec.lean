/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.SolvencyCodec
public import Props.ByteLayout

/-!
# Headline theorems on the codecs of `MarketSolvencyVNext` and `JointObservationVNext`

Headline theorems on the codecs of `MarketSolvencyVNext` and `JointObservationVNext`
(`state/accounts.rs`, programs/engine at commit d8a4d29f), from `Interface.SolvencyCodec`: they
always return, the encoders return `Ok` exactly when the validations accept, the bytes of an `Ok`
are laid out field by field (`Layout`, `JoLayout`), every refusal is `InvalidAccountData`, the
decoders refuse exactly the inputs that are not the bytes of an accepted value, and decoding the
bytes an encoder writes gives back the value and encoding what a decoder returns gives back its
input; `is_zero` of a joint observation tests that every field is zero, and `validate_common`
accepts exactly the observations that are all zero or pass its checks (`JoFail`).

The theorems take the `Refines` statements of `Interface.SolvencyCodec` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.SolvencyCodec
open Interface.SolvencyCodec Props.ByteLayout

variable {m : Model}

/-- `JointObservationVNext::encode` returns on every observation (no panic, no divergence). -/
theorem jo_encode_returns (h : EncodeRefines m) (j : m.J) : ∃ y, m.jo_encode j = ok y := by
  by_cases hc : m.validate_common j = ok (.Ok ())
  · obtain ⟨a, ha, -⟩ := h.jo_encode_ok j hc
    exact ⟨_, ha⟩
  · obtain ⟨e, he, -⟩ := h.jo_encode_err j hc
    exact ⟨_, he⟩

/-- `JointObservationVNext::encode` returns `Ok` exactly when `validate_common` accepts. -/
theorem jo_encode_ok_iff (h : EncodeRefines m) (j : m.J) :
    (∃ a, m.jo_encode j = ok (.Ok a)) ↔ m.validate_common j = ok (.Ok ()) := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra hc
    obtain ⟨e, he, -⟩ := h.jo_encode_err j hc
    rw [ha] at he
    cases Result.ok_injective he
  · intro hc
    obtain ⟨a, ha, -⟩ := h.jo_encode_ok j hc
    exact ⟨a, ha⟩

/-- The bytes `JointObservationVNext::encode` writes are laid out as `JoLayout` of the
    observation's fields. -/
theorem jo_encode_layout (h : EncodeRefines m) (j : m.J) (a : Array Std.U8 256#usize)
    (ha : m.jo_encode j = ok (.Ok a)) : JoLayout a.val (m.jfields j) := by
  have hc := (jo_encode_ok_iff h j).1 ⟨a, ha⟩
  obtain ⟨a', ha', hl⟩ := h.jo_encode_ok j hc
  rw [ha] at ha'
  cases Result.ok_injective ha'
  exact hl

/-- Every refusal of `JointObservationVNext::encode` is `InvalidAccountData`. -/
theorem jo_encode_err_code (h : EncodeRefines m) (j : m.J) (e : m.E)
    (he : m.jo_encode j = ok (.Err e)) : m.code e = INVALID_ACCOUNT_DATA := by
  by_cases hc : m.validate_common j = ok (.Ok ())
  · obtain ⟨a, ha, -⟩ := h.jo_encode_ok j hc
    rw [ha] at he
    cases Result.ok_injective he
  · obtain ⟨e', he', hcode⟩ := h.jo_encode_err j hc
    rw [he] at he'
    cases Result.ok_injective he'
    exact hcode

/-- `MarketSolvencyVNext::encode` returns on every account (no panic, no divergence): the
    hypothesis "the encoder returns on the account" holds for every account. -/
theorem encode_returns (h : EncodeRefines m) (s : m.S) : ∃ y, m.encode s = ok y := by
  by_cases hc : m.validate_intrinsic s = ok (.Ok ()) ∧ m.validate_common (m.jo s) = ok (.Ok ())
  · obtain ⟨a, ha, -⟩ := h.encode_ok s hc.1 hc.2
    exact ⟨_, ha⟩
  · obtain ⟨e, he, -⟩ := h.encode_err s hc
    exact ⟨_, he⟩

/-- `MarketSolvencyVNext::encode` returns `Ok` exactly when `validate_intrinsic` accepts the
    account and `validate_common` its joint observation. -/
theorem encode_ok_iff (h : EncodeRefines m) (s : m.S) :
    (∃ a, m.encode s = ok (.Ok a)) ↔
      (m.validate_intrinsic s = ok (.Ok ()) ∧ m.validate_common (m.jo s) = ok (.Ok ())) := by
  constructor
  · rintro ⟨a, ha⟩
    by_contra hc
    obtain ⟨e, he, -⟩ := h.encode_err s hc
    rw [ha] at he
    cases Result.ok_injective he
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, -⟩ := h.encode_ok s h1 h2
    exact ⟨a, ha⟩

/-- The bytes `MarketSolvencyVNext::encode` writes are laid out as `Layout` of the account's
    fields: each field at its offset, the markers of the optional parts, the zero bytes. -/
theorem encode_layout (h : EncodeRefines m) (s : m.S) (a : Array Std.U8 768#usize)
    (ha : m.encode s = ok (.Ok a)) : Layout a.val (m.fields s) := by
  have hc := (encode_ok_iff h s).1 ⟨a, ha⟩
  obtain ⟨a', ha', hl⟩ := h.encode_ok s hc.1 hc.2
  rw [ha] at ha'
  cases Result.ok_injective ha'
  exact hl

/-- Every refusal of `MarketSolvencyVNext::encode` is `InvalidAccountData`. -/
theorem encode_err_code (h : EncodeRefines m) (s : m.S) (e : m.E)
    (he : m.encode s = ok (.Err e)) : m.code e = INVALID_ACCOUNT_DATA := by
  by_cases hc : m.validate_intrinsic s = ok (.Ok ()) ∧ m.validate_common (m.jo s) = ok (.Ok ())
  · obtain ⟨a, ha, -⟩ := h.encode_ok s hc.1 hc.2
    rw [ha] at he
    cases Result.ok_injective he
  · obtain ⟨e', he', hcode⟩ := h.encode_err s hc
    rw [he] at he'
    cases Result.ok_injective he'
    exact hcode

/-- The bytes of a joint observation are fixed by its fields: two byte strings laid out as
    `JoLayout` of the same fields are equal (every byte is a field byte or a zero byte). -/
theorem jo_layout_bytes (b b' : List Std.U8) (f : JoFields)
    (h : JoLayout b f) (h' : JoLayout b' f) :
    b = b' := by
  obtain ⟨hl, h0, h32, h40, h48, h56, h64, h72, h80, h88, h96, h104, h112, h120, h128, h136, h152,
      h168, h176, h184, h192, h200, h208, hz216, h224⟩ := h
  obtain ⟨gl, g0, g32, g40, g48, g56, g64, g72, g80, g88, g96, g104, g112, g120, g128, g136, g152,
      g168, g176, g184, g192, g200, g208, gz216, g224⟩ := h'
  have s0 : b.slice 0 32 = b'.slice 0 32 := by
    have := Eq.trans h0 (Eq.symm g0)
    rwa [len_a32] at this
  have s32 : b.slice 32 40 = b'.slice 32 40 := by
    have := Eq.trans h32 (Eq.symm g32)
    rwa [len_u64] at this
  have s40 : b.slice 40 48 = b'.slice 40 48 := by
    have := Eq.trans h40 (Eq.symm g40)
    rwa [len_u64] at this
  have s48 : b.slice 48 56 = b'.slice 48 56 := by
    have := Eq.trans h48 (Eq.symm g48)
    rwa [len_u64] at this
  have s56 : b.slice 56 64 = b'.slice 56 64 := by
    have := Eq.trans h56 (Eq.symm g56)
    rwa [len_u64] at this
  have s64 : b.slice 64 72 = b'.slice 64 72 := by
    have := Eq.trans h64 (Eq.symm g64)
    rwa [len_u64] at this
  have s72 : b.slice 72 80 = b'.slice 72 80 := by
    have := Eq.trans h72 (Eq.symm g72)
    rwa [len_i64] at this
  have s80 : b.slice 80 88 = b'.slice 80 88 := by
    have := Eq.trans h80 (Eq.symm g80)
    rwa [len_u64] at this
  have s88 : b.slice 88 96 = b'.slice 88 96 := by
    have := Eq.trans h88 (Eq.symm g88)
    rwa [len_u64] at this
  have s96 : b.slice 96 104 = b'.slice 96 104 := by
    have := Eq.trans h96 (Eq.symm g96)
    rwa [len_u64] at this
  have s104 : b.slice 104 112 = b'.slice 104 112 := by
    have := Eq.trans h104 (Eq.symm g104)
    rwa [len_u64] at this
  have s112 : b.slice 112 120 = b'.slice 112 120 := by
    have := Eq.trans h112 (Eq.symm g112)
    rwa [len_u64] at this
  have s120 : b.slice 120 128 = b'.slice 120 128 := by
    have := Eq.trans h120 (Eq.symm g120)
    rwa [len_u64] at this
  have s128 : b.slice 128 136 = b'.slice 128 136 := by
    have := Eq.trans h128 (Eq.symm g128)
    rwa [len_u64] at this
  have s136 : b.slice 136 152 = b'.slice 136 152 := by
    have := Eq.trans h136 (Eq.symm g136)
    rwa [len_u128] at this
  have s152 : b.slice 152 168 = b'.slice 152 168 := by
    have := Eq.trans h152 (Eq.symm g152)
    rwa [len_u128] at this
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
    rwa [len_u64] at this
  have s200 : b.slice 200 208 = b'.slice 200 208 := by
    have := Eq.trans h200 (Eq.symm g200)
    rwa [len_u64] at this
  have s208 : b.slice 208 216 = b'.slice 208 216 := by
    have := Eq.trans h208 (Eq.symm g208)
    rwa [len_u64] at this
  have s216 : b.slice 216 224 = b'.slice 216 224 := slice_eq_of_zeros
      (by omega) (by omega) hz216 gz216
  have s224 : b.slice 224 256 = b'.slice 224 256 := by
    have := Eq.trans h224 (Eq.symm g224)
    rwa [len_a32] at this
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 256
  · by_cases c0 : i < 32
    · exact get_of_slice (by omega) (by omega) s0 (by omega) c0
    by_cases c32 : i < 40
    · exact get_of_slice (by omega) (by omega) s32 (by omega) c32
    by_cases c40 : i < 48
    · exact get_of_slice (by omega) (by omega) s40 (by omega) c40
    by_cases c48 : i < 56
    · exact get_of_slice (by omega) (by omega) s48 (by omega) c48
    by_cases c56 : i < 64
    · exact get_of_slice (by omega) (by omega) s56 (by omega) c56
    by_cases c64 : i < 72
    · exact get_of_slice (by omega) (by omega) s64 (by omega) c64
    by_cases c72 : i < 80
    · exact get_of_slice (by omega) (by omega) s72 (by omega) c72
    by_cases c80 : i < 88
    · exact get_of_slice (by omega) (by omega) s80 (by omega) c80
    by_cases c88 : i < 96
    · exact get_of_slice (by omega) (by omega) s88 (by omega) c88
    by_cases c96 : i < 104
    · exact get_of_slice (by omega) (by omega) s96 (by omega) c96
    by_cases c104 : i < 112
    · exact get_of_slice (by omega) (by omega) s104 (by omega) c104
    by_cases c112 : i < 120
    · exact get_of_slice (by omega) (by omega) s112 (by omega) c112
    by_cases c120 : i < 128
    · exact get_of_slice (by omega) (by omega) s120 (by omega) c120
    by_cases c128 : i < 136
    · exact get_of_slice (by omega) (by omega) s128 (by omega) c128
    by_cases c136 : i < 152
    · exact get_of_slice (by omega) (by omega) s136 (by omega) c136
    by_cases c152 : i < 168
    · exact get_of_slice (by omega) (by omega) s152 (by omega) c152
    by_cases c168 : i < 176
    · exact get_of_slice (by omega) (by omega) s168 (by omega) c168
    by_cases c176 : i < 184
    · exact get_of_slice (by omega) (by omega) s176 (by omega) c176
    by_cases c184 : i < 192
    · exact get_of_slice (by omega) (by omega) s184 (by omega) c184
    by_cases c192 : i < 200
    · exact get_of_slice (by omega) (by omega) s192 (by omega) c192
    by_cases c200 : i < 208
    · exact get_of_slice (by omega) (by omega) s200 (by omega) c200
    by_cases c208 : i < 216
    · exact get_of_slice (by omega) (by omega) s208 (by omega) c208
    by_cases c216 : i < 224
    · exact get_of_slice (by omega) (by omega) s216 (by omega) c216
    exact get_of_slice (by omega) (by omega) s224 (by omega) (by omega)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- `JointObservationVNext::decode` returns on every input (no panic, no divergence). -/
theorem jo_decode_returns (hd : JoDecodeRefines m) (b : Slice Std.U8) :
    ∃ y, m.jo_decode b = ok y := by
  obtain ⟨y, hy, -⟩ := hd.jo_decode b
  exact ⟨y, hy⟩

/-- Every refusal of `JointObservationVNext::decode` is `InvalidAccountData`. -/
theorem jo_decode_err_code (hd : JoDecodeRefines m) (b : Slice Std.U8) (e : m.E)
    (he : m.jo_decode b = ok (.Err e)) : m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨y, hy, hm⟩ := hd.jo_decode b
  rw [he] at hy
  cases Result.ok_injective hy
  exact hm.1

/-- `JointObservationVNext::decode` refuses exactly the inputs that are not the bytes of an
    observation `validate_common` accepts. -/
theorem jo_decode_refused_iff (hd : JoDecodeRefines m) (b : Slice Std.U8) :
    (∃ e, m.jo_decode b = ok (.Err e)) ↔
      ¬ ∃ j, JoLayout b.val (m.jfields j) ∧ m.validate_common j = ok (.Ok ()) := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨y, hy, hm⟩ := hd.jo_decode b
    rw [he] at hy
    cases Result.ok_injective hy
    exact hm.2
  · intro hn
    obtain ⟨y, hy, hm⟩ := hd.jo_decode b
    cases y with
    | Ok j => exact absurd ⟨j, hm⟩ hn
    | Err e => exact ⟨e, hy⟩

/-- `decode ∘ encode = id`: decoding the bytes `JointObservationVNext::encode` writes gives back the
    observation. -/
theorem jo_decode_encode (he : EncodeRefines m) (hd : JoDecodeRefines m) (j : m.J)
    (a : Array Std.U8 256#usize) (ha : m.jo_encode j = ok (.Ok a)) :
    m.jo_decode (Array.to_slice a) = ok (.Ok j) := by
  have hl := jo_encode_layout he j a ha
  have hc := (jo_encode_ok_iff he j).1 ⟨a, ha⟩
  obtain ⟨y, hy, hm⟩ := hd.jo_decode (Array.to_slice a)
  rw [hy]
  cases y with
  | Ok j' =>
    obtain ⟨hl', -⟩ := hm
    rw [Array.val_to_slice] at hl'
    rw [hd.jo_unique _ j' j hl' hl]
  | Err e =>
    exact absurd ⟨j, by rw [Array.val_to_slice]; exact hl, hc⟩ hm.2

/-- `encode ∘ decode = id`: on an input `JointObservationVNext::decode` accepts, encoding the
    observation decoded gives back the input, byte for byte (no byte is ignored). -/
theorem jo_encode_decode (he : EncodeRefines m) (hd : JoDecodeRefines m) (b : Slice Std.U8)
    (j : m.J) (hb : m.jo_decode b = ok (.Ok j)) :
    ∃ a, m.jo_encode j = ok (.Ok a) ∧ a.val = b.val := by
  obtain ⟨y, hy, hm⟩ := hd.jo_decode b
  rw [hb] at hy
  cases Result.ok_injective hy
  obtain ⟨hl, hc⟩ := hm
  obtain ⟨a, ha, hla⟩ := he.jo_encode_ok j hc
  exact ⟨a, ha, jo_layout_bytes _ _ _ hla hl⟩

/-- `MarketSolvencyVNext::decode` returns on every input (no panic, no divergence). -/
theorem decode_returns (hd : DecodeRefines m) (b : Slice Std.U8) : ∃ y, m.decode b = ok y := by
  obtain ⟨y, hy, -⟩ := hd.decode b
  exact ⟨y, hy⟩

/-- Every refusal of `MarketSolvencyVNext::decode` is `InvalidAccountData`. -/
theorem decode_err_code (hd : DecodeRefines m) (b : Slice Std.U8) (e : m.E)
    (he : m.decode b = ok (.Err e)) : m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨y, hy, hm⟩ := hd.decode b
  rw [he] at hy
  cases Result.ok_injective hy
  exact hm

/-- An account `MarketSolvencyVNext::decode` returns is laid out as the input, and
    `validate_intrinsic` accepts it and `validate_common` its joint observation. -/
theorem decode_ok_layout (hd : DecodeRefines m) (b : Slice Std.U8) (s : m.S)
    (hs : m.decode b = ok (.Ok s)) :
    Layout b.val (m.fields s) ∧ m.validate_intrinsic s = ok (.Ok ()) ∧
      m.validate_common (m.jo s) = ok (.Ok ()) := by
  obtain ⟨y, hy, hm⟩ := hd.decode b
  rw [hs] at hy
  cases Result.ok_injective hy
  exact hm

/-- Two accounts the validations accept, laid out as the same input, are equal. -/
theorem decode_unique (hd : DecodeRefines m) (b : Slice Std.U8) (s s' : m.S)
    (h : Layout b.val (m.fields s)) (hi : m.validate_intrinsic s = ok (.Ok ()))
    (hc : m.validate_common (m.jo s) = ok (.Ok ()))
    (h' : Layout b.val (m.fields s')) (hi' : m.validate_intrinsic s' = ok (.Ok ()))
    (hc' : m.validate_common (m.jo s') = ok (.Ok ())) : s = s' := by
  have e := hd.decode_ok b s h hi hc
  rw [hd.decode_ok b s' h' hi' hc'] at e
  cases Result.ok_injective e
  rfl

/-- `MarketSolvencyVNext::decode` refuses exactly the inputs that are not the bytes of an account
    `validate_intrinsic` accepts with a joint observation `validate_common` accepts. -/
theorem decode_refused_iff (hd : DecodeRefines m) (b : Slice Std.U8) :
    (∃ e, m.decode b = ok (.Err e)) ↔
      ¬ ∃ s, Layout b.val (m.fields s) ∧ m.validate_intrinsic s = ok (.Ok ()) ∧
        m.validate_common (m.jo s) = ok (.Ok ()) := by
  constructor
  · rintro ⟨e, he⟩ ⟨s, hl, hi, hc⟩
    rw [hd.decode_ok b s hl hi hc] at he
    cases Result.ok_injective he
  · intro hn
    obtain ⟨y, hy, hm⟩ := hd.decode b
    cases y with
    | Ok s => exact absurd ⟨s, hm⟩ hn
    | Err e => exact ⟨e, hy⟩

/-- `decode ∘ encode = id`: decoding the bytes `MarketSolvencyVNext::encode` writes gives back the
    account. -/
theorem decode_encode (he : EncodeRefines m) (hd : DecodeRefines m) (s : m.S)
    (a : Array Std.U8 768#usize) (ha : m.encode s = ok (.Ok a)) :
    m.decode (Array.to_slice a) = ok (.Ok s) := by
  have hl := encode_layout he s a ha
  obtain ⟨hi, hc⟩ := (encode_ok_iff he s).1 ⟨a, ha⟩
  exact hd.decode_ok _ s (by rw [Array.val_to_slice]; exact hl) hi hc

/-- The bytes of a solvency account are fixed by its fields: two byte strings laid out as `Layout`
    of the same fields are equal (every byte is a field byte, a marker byte or a zero byte). -/
theorem layout_bytes (b b' : List Std.U8) (f : Fields) (h : Layout b f) (h' : Layout b' f) :
    b = b' := by
  obtain ⟨hl, h0, h8, h9, h10, hz11, h16, h48, h56, h88, h120, h152, h160, h168, h176, h192, h208,
      h224, h228, hz229, h232, h240, hj, h504, h512, h528, h536, h544, h552, h568, hz538, h576,
      h584, h592, hside, hsec, hcap, hz760⟩ := h
  obtain ⟨gl, g0, g8, g9, g10, gz11, g16, g48, g56, g88, g120, g152, g160, g168, g176, g192, g208,
      g224, g228, gz229, g232, g240, gj, g504, g512, g528, g536, g544, g552, g568, gz538, g576,
      g584, g592, gside, gsec, gcap, gz760⟩ := h'
  have s0 : b.slice 0 8 = b'.slice 0 8 := by
    have := Eq.trans h0 (Eq.symm g0)
    rwa [show MAGIC.length = 8 from rfl] at this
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
    rwa [len_u64] at this
  have s168 : b.slice 168 176 = b'.slice 168 176 := by
    have := Eq.trans h168 (Eq.symm g168)
    rwa [len_u64] at this
  have s176 : b.slice 176 192 = b'.slice 176 192 := by
    have := Eq.trans h176 (Eq.symm g176)
    rwa [len_u128] at this
  have s192 : b.slice 192 208 = b'.slice 192 208 := by
    have := Eq.trans h192 (Eq.symm g192)
    rwa [len_u128] at this
  have s208 : b.slice 208 224 = b'.slice 208 224 := by
    have := Eq.trans h208 (Eq.symm g208)
    rwa [len_u128] at this
  have s224 : b.slice 224 228 = b'.slice 224 228 := by
    have := Eq.trans h224 (Eq.symm g224)
    rwa [len_u32] at this
  have s228 : b.slice 228 229 = b'.slice 228 229 := by
    have := Eq.trans h228 (Eq.symm g228)
    rwa [List.length_singleton] at this
  have s229 : b.slice 229 232 = b'.slice 229 232 := slice_eq_of_zeros
      (by omega) (by omega) hz229 gz229
  have s232 : b.slice 232 240 = b'.slice 232 240 := by
    have := Eq.trans h232 (Eq.symm g232)
    rwa [len_u64] at this
  have s240 : b.slice 240 248 = b'.slice 240 248 := by
    have := Eq.trans h240 (Eq.symm g240)
    rwa [len_u64] at this
  have s248 : b.slice 248 504 = b'.slice 248 504 := jo_layout_bytes _ _ _ hj gj
  have s504 : b.slice 504 512 = b'.slice 504 512 := by
    have := Eq.trans h504 (Eq.symm g504)
    rwa [len_u64] at this
  have s512 : b.slice 512 528 = b'.slice 512 528 := by
    have := Eq.trans h512 (Eq.symm g512)
    rwa [len_i128] at this
  have s528 : b.slice 528 536 = b'.slice 528 536 := by
    have := Eq.trans h528 (Eq.symm g528)
    rwa [len_u64] at this
  have s536 : b.slice 536 538 = b'.slice 536 538 := by
    have := Eq.trans h536 (Eq.symm g536)
    rwa [len_i16] at this
  have s538 : b.slice 538 544 = b'.slice 538 544 := slice_eq_of_zeros
      (by omega) (by omega) hz538 gz538
  have s544 : b.slice 544 552 = b'.slice 544 552 := by
    have := Eq.trans h544 (Eq.symm g544)
    rwa [len_u64] at this
  have s552 : b.slice 552 568 = b'.slice 552 568 := by
    have := Eq.trans h552 (Eq.symm g552)
    rwa [len_u128] at this
  have s568 : b.slice 568 576 = b'.slice 568 576 := by
    have := Eq.trans h568 (Eq.symm g568)
    rwa [len_u64] at this
  have s576 : b.slice 576 584 = b'.slice 576 584 := by
    have := Eq.trans h576 (Eq.symm g576)
    rwa [len_u64] at this
  have s584 : b.slice 584 592 = b'.slice 584 592 := by
    have := Eq.trans h584 (Eq.symm g584)
    rwa [len_u64] at this
  have s592 : b.slice 592 600 = b'.slice 592 600 := by
    have := Eq.trans h592 (Eq.symm g592)
    rwa [len_u64] at this
  have s760 : b.slice 760 768 = b'.slice 760 768 := slice_eq_of_zeros
      (by omega) (by omega) hz760 gz760
  have p600 : ∀ i, 600 ≤ i → i < 632 → b[i]? = b'[i]? := by
    intro i hi1 hi2
    revert hside gside
    cases f.side_aggregates with
    | some d =>
      intro hside gside
      try dsimp only at hside gside
      obtain ⟨a0, a1, a2, -⟩ := hside
      obtain ⟨c0, c1, c2, -⟩ := gside
      have t0 : b.slice 600 608 = b'.slice 600 608 := Eq.trans a0 (Eq.symm c0)
      have t1 : b.slice 608 624 = b'.slice 608 624 := by
        have := Eq.trans a1 (Eq.symm c1)
        rwa [len_u128] at this
      have t2 : b.slice 624 632 = b'.slice 624 632 := by
        have := Eq.trans a2 (Eq.symm c2)
        rwa [len_u64] at this
      by_cases k608 : i < 608
      · exact get_of_slice (by omega) (by omega) t0 (by omega) k608
      by_cases k624 : i < 624
      · exact get_of_slice (by omega) (by omega) t1 (by omega) k624
      exact get_of_slice (by omega) (by omega) t2 (by omega) (by omega)
    | none =>
      cases f.funded_loss with
      | some l =>
        intro hside gside
        try dsimp only at hside gside
        obtain ⟨a0, a1, a2, -⟩ := hside
        obtain ⟨c0, c1, c2, -⟩ := gside
        have t0 : b.slice 600 608 = b'.slice 600 608 := Eq.trans a0 (Eq.symm c0)
        have t1 : b.slice 608 616 = b'.slice 608 616 := by
          have := Eq.trans a1 (Eq.symm c1)
          rwa [len_u64] at this
        have t2 : b.slice 616 632 = b'.slice 616 632 := by
          have := Eq.trans a2 (Eq.symm c2)
          rwa [len_u128] at this
        by_cases k608 : i < 608
        · exact get_of_slice (by omega) (by omega) t0 (by omega) k608
        by_cases k616 : i < 616
        · exact get_of_slice (by omega) (by omega) t1 (by omega) k616
        exact get_of_slice (by omega) (by omega) t2 (by omega) (by omega)
      | none =>
        intro hside gside
        try dsimp only at hside gside
        obtain ⟨a0, -⟩ := hside
        obtain ⟨c0, -⟩ := gside
        have t0 : b.slice 600 632 = b'.slice 600 632 := slice_eq_of_zeros
            (by omega) (by omega) a0 c0
        exact get_of_slice (by omega) (by omega) t0 (by omega) (by omega)
  have p752 : ∀ i, 752 ≤ i → i < 760 → b[i]? = b'[i]? := by
    intro i hi1 hi2
    revert hside gside
    cases f.side_aggregates with
    | some d =>
      intro hside gside
      try dsimp only at hside gside
      obtain ⟨-, -, -, a3⟩ := hside
      obtain ⟨-, -, -, c3⟩ := gside
      have t3 : b.slice 752 760 = b'.slice 752 760 := by
        have := Eq.trans a3 (Eq.symm c3)
        rwa [len_u64] at this
      exact get_of_slice (by omega) (by omega) t3 (by omega) (by omega)
    | none =>
      cases f.funded_loss with
      | some l =>
        intro hside gside
        try dsimp only at hside gside
        obtain ⟨-, -, -, a3⟩ := hside
        obtain ⟨-, -, -, c3⟩ := gside
        have t3 : b.slice 752 760 = b'.slice 752 760 := slice_eq_of_zeros
            (by omega) (by omega) a3 c3
        exact get_of_slice (by omega) (by omega) t3 (by omega) (by omega)
      | none =>
        intro hside gside
        try dsimp only at hside gside
        obtain ⟨-, a3⟩ := hside
        obtain ⟨-, c3⟩ := gside
        have t3 : b.slice 752 760 = b'.slice 752 760 := slice_eq_of_zeros
            (by omega) (by omega) a3 c3
        exact get_of_slice (by omega) (by omega) t3 (by omega) (by omega)
  have p632 : ∀ i, 632 ≤ i → i < 672 → b[i]? = b'[i]? := by
    intro i hi1 hi2
    revert hsec gsec
    cases f.secure_reference with
    | some r =>
      intro hsec gsec
      try dsimp only at hsec gsec
      obtain ⟨a0, a1, a2, a3⟩ := hsec
      obtain ⟨c0, c1, c2, c3⟩ := gsec
      have hm : (if r.lifted then LIFTED_MARKER else INTERIM_MARKER).length = 8 := by
        split <;> rfl
      have t0 : b.slice 632 640 = b'.slice 632 640 := by
        have := Eq.trans a0 (Eq.symm c0)
        rwa [hm] at this
      have t1 : b.slice 640 656 = b'.slice 640 656 := by
        have := Eq.trans a1 (Eq.symm c1)
        rwa [len_u128] at this
      have t2 : b.slice 656 664 = b'.slice 656 664 := by
        have := Eq.trans a2 (Eq.symm c2)
        rwa [len_u64] at this
      have t3 : b.slice 664 672 = b'.slice 664 672 := by
        have := Eq.trans a3 (Eq.symm c3)
        rwa [len_i64] at this
      by_cases k640 : i < 640
      · exact get_of_slice (by omega) (by omega) t0 (by omega) k640
      by_cases k656 : i < 656
      · exact get_of_slice (by omega) (by omega) t1 (by omega) k656
      by_cases k664 : i < 664
      · exact get_of_slice (by omega) (by omega) t2 (by omega) k664
      exact get_of_slice (by omega) (by omega) t3 (by omega) (by omega)
    | none =>
      intro hsec gsec
      try dsimp only at hsec gsec
      have t0 : b.slice 632 672 = b'.slice 632 672 := slice_eq_of_zeros
          (by omega) (by omega) hsec gsec
      exact get_of_slice (by omega) (by omega) t0 (by omega) (by omega)
  have p672 : ∀ i, 672 ≤ i → i < 752 → b[i]? = b'[i]? := by
    intro i hi1 hi2
    revert hcap gcap
    cases f.closeout_capacity with
    | some c =>
      intro hcap gcap
      try dsimp only at hcap gcap
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hcap
      obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := gcap
      have t0 : b.slice 672 680 = b'.slice 672 680 := Eq.trans a0 (Eq.symm c0)
      have t1 : b.slice 680 681 = b'.slice 680 681 := by
        have := Eq.trans a1 (Eq.symm c1)
        rwa [List.length_singleton] at this
      have t2 : b.slice 681 688 = b'.slice 681 688 := slice_eq_of_zeros (by omega) (by omega) a2 c2
      have t3 : b.slice 688 696 = b'.slice 688 696 := by
        have := Eq.trans a3 (Eq.symm c3)
        rwa [len_u64] at this
      have t4 : b.slice 696 704 = b'.slice 696 704 := by
        have := Eq.trans a4 (Eq.symm c4)
        rwa [len_u64] at this
      have t5 : b.slice 704 712 = b'.slice 704 712 := by
        have := Eq.trans a5 (Eq.symm c5)
        rwa [len_u64] at this
      have t6 : b.slice 712 744 = b'.slice 712 744 := by
        have := Eq.trans a6 (Eq.symm c6)
        rwa [len_a32] at this
      have t7 : b.slice 744 752 = b'.slice 744 752 := by
        have := Eq.trans a7 (Eq.symm c7)
        rwa [len_u64] at this
      by_cases k680 : i < 680
      · exact get_of_slice (by omega) (by omega) t0 (by omega) k680
      by_cases k681 : i < 681
      · exact get_of_slice (by omega) (by omega) t1 (by omega) k681
      by_cases k688 : i < 688
      · exact get_of_slice (by omega) (by omega) t2 (by omega) k688
      by_cases k696 : i < 696
      · exact get_of_slice (by omega) (by omega) t3 (by omega) k696
      by_cases k704 : i < 704
      · exact get_of_slice (by omega) (by omega) t4 (by omega) k704
      by_cases k712 : i < 712
      · exact get_of_slice (by omega) (by omega) t5 (by omega) k712
      by_cases k744 : i < 744
      · exact get_of_slice (by omega) (by omega) t6 (by omega) k744
      exact get_of_slice (by omega) (by omega) t7 (by omega) (by omega)
    | none =>
      intro hcap gcap
      try dsimp only at hcap gcap
      have t0 : b.slice 672 752 = b'.slice 672 752 := slice_eq_of_zeros
          (by omega) (by omega) hcap gcap
      exact get_of_slice (by omega) (by omega) t0 (by omega) (by omega)
  apply List.ext_getElem?
  intro i
  by_cases hi : i < 768
  · by_cases c8 : i < 8
    · exact get_of_slice (by omega) (by omega) s0 (by omega) c8
    by_cases c9 : i < 9
    · exact get_of_slice (by omega) (by omega) s8 (by omega) c9
    by_cases c10 : i < 10
    · exact get_of_slice (by omega) (by omega) s9 (by omega) c10
    by_cases c11 : i < 11
    · exact get_of_slice (by omega) (by omega) s10 (by omega) c11
    by_cases c16 : i < 16
    · exact get_of_slice (by omega) (by omega) s11 (by omega) c16
    by_cases c48 : i < 48
    · exact get_of_slice (by omega) (by omega) s16 (by omega) c48
    by_cases c56 : i < 56
    · exact get_of_slice (by omega) (by omega) s48 (by omega) c56
    by_cases c88 : i < 88
    · exact get_of_slice (by omega) (by omega) s56 (by omega) c88
    by_cases c120 : i < 120
    · exact get_of_slice (by omega) (by omega) s88 (by omega) c120
    by_cases c152 : i < 152
    · exact get_of_slice (by omega) (by omega) s120 (by omega) c152
    by_cases c160 : i < 160
    · exact get_of_slice (by omega) (by omega) s152 (by omega) c160
    by_cases c168 : i < 168
    · exact get_of_slice (by omega) (by omega) s160 (by omega) c168
    by_cases c176 : i < 176
    · exact get_of_slice (by omega) (by omega) s168 (by omega) c176
    by_cases c192 : i < 192
    · exact get_of_slice (by omega) (by omega) s176 (by omega) c192
    by_cases c208 : i < 208
    · exact get_of_slice (by omega) (by omega) s192 (by omega) c208
    by_cases c224 : i < 224
    · exact get_of_slice (by omega) (by omega) s208 (by omega) c224
    by_cases c228 : i < 228
    · exact get_of_slice (by omega) (by omega) s224 (by omega) c228
    by_cases c229 : i < 229
    · exact get_of_slice (by omega) (by omega) s228 (by omega) c229
    by_cases c232 : i < 232
    · exact get_of_slice (by omega) (by omega) s229 (by omega) c232
    by_cases c240 : i < 240
    · exact get_of_slice (by omega) (by omega) s232 (by omega) c240
    by_cases c248 : i < 248
    · exact get_of_slice (by omega) (by omega) s240 (by omega) c248
    by_cases c504 : i < 504
    · exact get_of_slice (by omega) (by omega) s248 (by omega) c504
    by_cases c512 : i < 512
    · exact get_of_slice (by omega) (by omega) s504 (by omega) c512
    by_cases c528 : i < 528
    · exact get_of_slice (by omega) (by omega) s512 (by omega) c528
    by_cases c536 : i < 536
    · exact get_of_slice (by omega) (by omega) s528 (by omega) c536
    by_cases c538 : i < 538
    · exact get_of_slice (by omega) (by omega) s536 (by omega) c538
    by_cases c544 : i < 544
    · exact get_of_slice (by omega) (by omega) s538 (by omega) c544
    by_cases c552 : i < 552
    · exact get_of_slice (by omega) (by omega) s544 (by omega) c552
    by_cases c568 : i < 568
    · exact get_of_slice (by omega) (by omega) s552 (by omega) c568
    by_cases c576 : i < 576
    · exact get_of_slice (by omega) (by omega) s568 (by omega) c576
    by_cases c584 : i < 584
    · exact get_of_slice (by omega) (by omega) s576 (by omega) c584
    by_cases c592 : i < 592
    · exact get_of_slice (by omega) (by omega) s584 (by omega) c592
    by_cases c600 : i < 600
    · exact get_of_slice (by omega) (by omega) s592 (by omega) c600
    by_cases c632 : i < 632
    · exact p600 i (by omega) c632
    by_cases c672 : i < 672
    · exact p632 i (by omega) c672
    by_cases c752 : i < 752
    · exact p672 i (by omega) c752
    by_cases c760 : i < 760
    · exact p752 i (by omega) c760
    exact get_of_slice (by omega) (by omega) s760 (by omega) (by omega)
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- `encode ∘ decode = id`: on an input `MarketSolvencyVNext::decode` accepts, encoding the account
    it returns gives back the input, byte for byte. -/
theorem encode_decode (he : EncodeRefines m) (hd : DecodeRefines m) (b : Slice Std.U8) (s : m.S)
    (hb : m.decode b = ok (.Ok s)) : ∃ a, m.encode s = ok (.Ok a) ∧ a.val = b.val := by
  obtain ⟨hl, hi, hc⟩ := decode_ok_layout hd b s hb
  obtain ⟨a, ha, hla⟩ := he.encode_ok s hi hc
  exact ⟨a, ha, layout_bytes _ _ _ hla hl⟩

/-- `JointObservationVNext::is_zero` returns on every observation, `true` exactly when every field
    is zero. -/
theorem jo_is_zero_iff (hc : JoChecksRefines m) (j : m.J) :
    ∃ z, m.jo_is_zero j = ok z ∧ (z = true ↔ JoZero (m.jfields j)) :=
  hc.is_zero j

/-- `JointObservationVNext::validate_common` accepts exactly the observations whose fields are all
    zero and those to which none of its refusals (`JoFail`) applies. -/
theorem validate_common_ok_iff (hc : JoChecksRefines m) (j : m.J) :
    m.validate_common j = ok (.Ok ()) ↔ (JoZero (m.jfields j) ∨ ¬ JoFail (m.jfields j)) := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨e, he, -⟩ := (hc.validate_common j).2 hn
    rw [h] at he
    cases Result.ok_injective he
  · exact (hc.validate_common j).1

/-- `validate_common` refuses an observation that is not all zero and to which a refusal of
    `JoFail` applies, with `InvalidAccountData`. -/
theorem validate_common_refuses (hc : JoChecksRefines m) (j : m.J) (hz : ¬ JoZero (m.jfields j))
    (hf : JoFail (m.jfields j)) :
    ∃ e, m.validate_common j = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA :=
  (hc.validate_common j).2 (fun h => h.elim hz (fun h' => h' hf))

/-- The joint observation of an account that `MarketSolvencyVNext::encode` writes is all zero or
    passes every check of `validate_common`. -/
theorem encode_jo_valid (he : EncodeRefines m) (hc : JoChecksRefines m) (s : m.S)
    (a : Array Std.U8 768#usize) (ha : m.encode s = ok (.Ok a)) :
    JoZero (m.jfields (m.jo s)) ∨ ¬ JoFail (m.jfields (m.jo s)) :=
  (validate_common_ok_iff hc _).1 ((encode_ok_iff he s).1 ⟨a, ha⟩).2

end Headline.SolvencyCodec
