/-
  Headline theorems on the codecs of `MarketSolvencyVNext` and `JointObservationVNext`
  (`state/accounts.rs`, programs/engine at commit d8a4d29f), from `Interface.SolvencyCodec`: they
  always return, the encoders return `Ok` exactly when the validations accept, the bytes of an `Ok`
  are laid out field by field (`Layout`, `JoLayout`), every refusal is `InvalidAccountData`, the
  decoders refuse exactly the inputs that are not the bytes of an accepted value, and decoding the
  bytes an encoder writes gives back the value; `is_zero` of a joint observation tests that every
  field is zero, and `validate_common` accepts exactly the observations that are all zero or pass
  its checks (`JoFail`).
-/
module
public import Interface.SolvencyCodec
public import Props.ByteLayout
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
theorem jo_layout_bytes (b b' : List Std.U8) (f : JoFields) (h : JoLayout b f) (h' : JoLayout b' f) :
    b = b' := by
  obtain ⟨hl, h0, h32, h40, h48, h56, h64, h72, h80, h88, h96, h104, h112, h120, h128, h136, h152, h168, h176, h184, h192, h200, h208, hz216, h224⟩ := h
  obtain ⟨gl, g0, g32, g40, g48, g56, g64, g72, g80, g88, g96, g104, g112, g120, g128, g136, g152, g168, g176, g184, g192, g200, g208, gz216, g224⟩ := h'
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
  have s216 : b.slice 216 224 = b'.slice 216 224 := slice_eq_of_zeros (by omega) (by omega) hz216 gz216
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
