/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.PositionShape

/-!
# Headline theorems on the extracted `validate_position_shape`

Headline theorems on the extracted `validate_position_shape`, `u192_mul_u64_u128`,
`u192_checked_add`, `u192_checked_sub` and `position_contribution` of `Interface.PositionShape`,
from the specification of `Spec/PositionShape.lean`.

Rust source: `accounting/solvency.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.PositionShape` gives it.

The theorems take the `Refines` statements of `Interface.PositionShape` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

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

/-- `u192_checked_add` returns the sum of two 192-bit numbers when it is below `2^192`. -/
theorem add_exact (h : Refines m) {a b : m.W} (hlt : m.value a + m.value b < 2 ^ 192) :
    ∃ w, m.u192_checked_add a b = ok (.Ok w) ∧ m.value w = m.value a + m.value b := by
  have hs : add192 (m.value a) (m.value b) = .ok (m.value a + m.value b) := by
    unfold add192; rw [if_pos hlt]
  exact (h.add a b).spec_ok hs

/-- `u192_checked_add` refuses with `Overflow` a sum that reaches `2^192`. -/
theorem add_overflow (h : Refines m) {a b : m.W} (hge : 2 ^ 192 ≤ m.value a + m.value b) :
    ∃ e, m.u192_checked_add a b = ok (.Err e) ∧ m.code e = OVERFLOW := by
  have hs : add192 (m.value a) (m.value b) = .error OVERFLOW := by
    unfold add192; rw [if_neg (by omega)]
  exact (h.add a b).spec_err hs

/-- `u192_checked_sub` returns the difference of two 192-bit numbers when the first is at least
    the second. -/
theorem sub_exact (h : Refines m) {a b : m.W} (hle : m.value b ≤ m.value a) :
    ∃ w, m.u192_checked_sub a b = ok (.Ok w) ∧ m.value w = m.value a - m.value b := by
  have hs : sub192 (m.value a) (m.value b) = .ok (m.value a - m.value b) := by
    unfold sub192; rw [if_pos hle]
  exact (h.sub a b).spec_ok hs

/-- `u192_checked_sub` refuses with `Underflow` when the second number is above the first. -/
theorem sub_underflow (h : Refines m) {a b : m.W} (hlt : m.value a < m.value b) :
    ∃ e, m.u192_checked_sub a b = ok (.Err e) ∧ m.code e = UNDERFLOW := by
  have hs : sub192 (m.value a) (m.value b) = .error UNDERFLOW := by
    unfold sub192; rw [if_neg (by omega)]
  exact (h.sub a b).spec_err hs

/-- On a position the check accepts, `position_contribution` returns the floor base
    `⌊|size| · 2^64 / entry price⌋`, the notional `|size|` and the funding product
    `|size| · |funding checkpoint| + funding remainder`: it never overflows. -/
theorem contribution_values (h : Refines m) {p : m.P}
    (hx : m.validate_position_shape p = ok (.Ok ())) :
    ∃ base entry w, m.position_contribution p = ok (.Ok (base, entry, w)) ∧
      base.val = (m.pos p).size.natAbs * 2 ^ 64 / (m.pos p).entryPrice ∧
      entry.val = (m.pos p).size.natAbs ∧
      m.value w = (m.pos p).size.natAbs * (m.pos p).fundingCheckpoint.natAbs +
        (m.pos p).fundingRemainder.toNat := by
  have hw := (shape_iff h p).1 hx
  have hs := contribution_of (h.size_bound p) (h.checkpoint_bound p) hw
  obtain ⟨⟨base, entry, w⟩, hr, hv⟩ := (h.contribution p).spec_ok hs
  simp only [Prod.mk.injEq] at hv
  exact ⟨base, entry, w, hr, hv.1, hv.2.1, hv.2.2⟩

/-- A position the check refuses is refused by `position_contribution` with
    `InvalidAccountData`. -/
theorem contribution_refused (h : Refines m) {p : m.P} {e : m.E}
    (hx : m.validate_position_shape p = ok (.Err e)) :
    ∃ e', m.position_contribution p = ok (.Err e') ∧ m.code e' = INVALID_DATA := by
  have hse := (h.shape p).err_spec hx
  obtain ⟨e', hr, hc⟩ := (h.contribution p).spec_err (contribution_error hse)
  exact ⟨e', hr, hc.trans (shape_error hse)⟩

end Headline.PositionShape
