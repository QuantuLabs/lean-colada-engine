/-
  Headline theorems on the extracted encoders of `MarketSolvencyVNext` and `JointObservationVNext`
  (`state/accounts.rs`, programs/engine at commit d8a4d29f), from `Interface.SolvencyCodec`: they
  always return, they return `Ok` exactly when the validations accept, the bytes of an `Ok` are
  laid out field by field (`Layout`, `JoLayout`), and every refusal is `InvalidAccountData`.
-/
module
public import Interface.SolvencyCodec
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.SolvencyCodec
open Interface.SolvencyCodec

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

end Headline.SolvencyCodec
