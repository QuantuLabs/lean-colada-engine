/-
  Headline theorems on the extracted encoder of `PositionVNext` (`state/accounts.rs`,
  programs/engine at commit d8a4d29f), from `Interface.PositionCodec`: it always returns, it
  returns `Ok` exactly when the fee check and the validation accept, the bytes of an `Ok` are laid
  out field by field (`Layout`), and every refusal is `InvalidAccountData`.
-/
module
public import Interface.PositionCodec
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.PositionCodec
open Interface.PositionCodec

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

end Headline.PositionCodec
