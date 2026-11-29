/-
  Headline theorems on the extracted `validate_position_shape` and `u192_mul_u64_u128` of
  `Interface.PositionShape`, from the specification of `Spec/PositionShape.lean`.
-/
module
public import Interface.PositionShape
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.PositionShape
open Interface.PositionShape RealSpec.PositionShape

variable {m : Model}

/-- A position passes the check exactly when it is `Open`, with a size that is neither 0 nor
    `i64::MIN`, an entry price, an entry notional equal to the absolute value of the size, no pnl
    remainder, a funding checkpoint other than `i128::MIN`, a funding remainder at least 0 and
    below the absolute value of the size, no terminal gross credit and a locked fee rate from 100
    to 5,000 bps. -/
theorem shape_iff (h : Refines m) (p : m.P) :
    m.validate_position_shape p = ok (.Ok ()) ↔ (m.pos p).wellShaped := by
  have hr := h.shape p
  constructor
  · intro hx; exact shape_ok (hr.ok_spec hx)
  · intro hw
    obtain ⟨v, hv, -⟩ := hr.spec_ok (shape_of (h.size_bound p) hw)
    cases v; exact hv

/-- Every refusal of the check is `InvalidAccountData`. -/
theorem refused_code (h : Refines m) {p : m.P} {e : m.E}
    (hx : m.validate_position_shape p = ok (.Err e)) : m.code e = INVALID_DATA :=
  shape_error ((h.shape p).err_spec hx)

/-- The check never fails to return: it accepts or refuses every position. -/
theorem returns (h : Refines m) (p : m.P) :
    m.validate_position_shape p = ok (.Ok ()) ∨
      ∃ e, m.validate_position_shape p = ok (.Err e) ∧ m.code e = INVALID_DATA := by
  obtain ⟨r, hr, -⟩ := h.shape p
  cases r with
  | Ok u => cases u; exact Or.inl hr
  | Err e => exact Or.inr ⟨e, hr, refused_code h hr⟩

/-- `u192_mul_u64_u128` returns, on every input, the 192-bit number `lhs · rhs`: the product
    never wraps. -/
theorem mul_exact (h : Refines m) (a : Std.U64) (b : Std.U128) :
    ∃ w, m.u192_mul_u64_u128 a b = ok w ∧ m.value w = a.val * b.val :=
  h.mul a b

end Headline.PositionShape
