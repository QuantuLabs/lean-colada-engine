/-
  Headline theorems on the extracted checks of `Interface.SolvencyCheck`, from the specification
  of `Spec/SolvencyCheck.lean`.
-/
module
public import Interface.SolvencyCheck
@[expose] public section
open Aeneas Aeneas.Std Result

set_option linter.deprecated false

namespace Headline.SolvencyCheck
open Interface.SolvencyCheck RealSpec.SolvencyCheck

variable {m : Model}

/-- An observation passes `observation_is_identity_shape` only if it has the identity shape (no
    collateral input, observation or materialization slot, a zero ordered input hash, the
    collateral revision and valid-until slot equal to the ordinary snapshot's, and a collateral
    price that is one point, not 0); otherwise it is refused with `InvalidAccountData`. -/
theorem identity_iff (h : Refines m) (o : m.O) :
    (m.observation_is_identity_shape o = ok (.Ok ()) ↔ (m.obs o).identity) ∧
      ((¬ (m.obs o).identity) → ∃ e, m.observation_is_identity_shape o = ok (.Err e) ∧
        m.code e = INVALID_DATA) := by
  have hr := h.identity o
  refine ⟨⟨fun hx => ?_, fun hi => ?_⟩, fun hn => hr.spec_err (by
    unfold identityShape; rw [if_neg hn])⟩
  · have hs := hr.ok_spec hx
    unfold identityShape at hs
    by_cases hi : (m.obs o).identity
    · exact hi
    · rw [if_neg hi] at hs; cases hs
  · obtain ⟨v, hv, -⟩ := hr.spec_ok (by unfold identityShape; rw [if_pos hi])
    cases v; exact hv

/-- A live liability candidate passes the check only with an entry notional of at most `2^44`,
    an obligation count that is 0 exactly when the notional is and at most the notional, a floor
    base of at most the notional times `2^64`, a funding product of 0 or below the notional times
    `2^127`, and an open positive liability upper bound that is 0 exactly when the count is. -/
theorem liability_ok (h : Refines m) {l : m.L}
    (hx : m.validate_live_liability_candidate l = ok (.Ok ())) :
    (m.entry l).val ≤ MAX_ENTRY ∧ ((m.count l).val = 0 ↔ (m.entry l).val = 0) ∧
      (m.count l).val ≤ (m.entry l).val ∧ (m.base l).val ≤ (m.entry l).val * 2 ^ 64 ∧
      (m.value (m.funding l) = 0 ∨ m.value (m.funding l) < (m.entry l).val * 2 ^ 127) ∧
      ((m.count l).val = 0 ↔ (m.upper l).val = 0) := by
  have hs := (h.liability l).ok_spec hx
  unfold Model.liabSpec liabilityShape at hs
  split at hs
  · cases hs
  next ha =>
  split at hs
  · cases hs
  next hu =>
  obtain ⟨a1, a2, a3, a4, a5⟩ := aggregateShape_ok ha
  exact ⟨a1, a2, a3, a4, a5, ⟨fun _ => by omega, fun _ => by omega⟩⟩

/-- An aggregate passes `validate_aggregate_shape` only with an entry notional of at most `2^44`,
    a count that is 0 exactly when the notional is and at most the notional, a floor base of at
    most the notional times `2^64`, and a funding product of 0 or below the notional times
    `2^127`. -/
theorem aggregate_ok (h : Refines m) {base : Std.U128} {entry : Std.U64} {w : m.W}
    {count : Std.U32} (hx : m.validate_aggregate_shape base entry w count = ok (.Ok ())) :
    entry.val ≤ MAX_ENTRY ∧ (count.val = 0 ↔ entry.val = 0) ∧ count.val ≤ entry.val ∧
      base.val ≤ entry.val * 2 ^ 64 ∧ (m.value w = 0 ∨ m.value w < entry.val * 2 ^ 127) :=
  aggregateShape_ok ((h.aggregate base entry w count).ok_spec hx)

/-- `u192_lt` is the order of the two 192-bit numbers. -/
theorem lt_order (h : Refines m) (a b : m.W) :
    m.u192_lt a b = ok (decide (m.value a < m.value b)) :=
  h.lt a b

end Headline.SolvencyCheck
