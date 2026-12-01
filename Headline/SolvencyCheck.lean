/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.SolvencyCheck

/-!
# Headline theorems on the extracted checks of `Interface.SolvencyCheck`

Headline theorems on the extracted checks of `Interface.SolvencyCheck`, from the specification
of `Spec/SolvencyCheck.lean`.

Rust source: `accounting/solvency.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.SolvencyCheck` gives it.

The theorems take the `Refines` statements of `Interface.SolvencyCheck` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.SolvencyCheck
open Interface.SolvencyCheck RealSpec.SolvencyCheck

variable {m : Model}

set_option linter.deprecated false in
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

/-- A full close passes the live solvency check only on a `Live` account in the `Inactive`
    terminal phase, with no terminal funding freeze and its market, collateral descriptor,
    descriptor hash and market margin set; with its last joint observation and the given
    observation of the identity shape; with the plan's live liability passing its check; with the
    funding candidate at the account's funding revision (plus one when it changed), accrued at the
    observation's acceptance slot, not before the account's, unchanged in index, slot and
    remainder when it did not change and at a new slot when it did, with a remainder within
    ±8999, and represented by the observation; and with the plan's next solvency revision the
    account's plus one. -/
theorem close_ok (h : Refines m) {s : m.S} {o : m.O} {f : m.F} {p : m.P}
    (hx : m.validate_live_close_full_solvency_plan s o f p = ok (.Ok ())) :
    (m.solv s).live = true ∧ (m.solv s).inactive = true ∧ (m.solv s).frozenAt = 0 ∧
      (m.solv s).keysSet = true ∧ (m.obs (m.last s)).identity ∧ (m.obs o).identity ∧
      m.liabSpec (m.planLive p) = .ok () ∧
      (m.fund f).revision = (if (m.fund f).changed = true then (m.solv s).fundingRevision + 1
        else (m.solv s).fundingRevision) ∧
      (m.fund f).accrualSlot = (m.acceptance o).val ∧
      (m.solv s).accrualSlot ≤ (m.fund f).accrualSlot ∧
      ((m.fund f).changed = false → (m.fund f).index = (m.solv s).index ∧
        (m.fund f).accrualSlot = (m.solv s).accrualSlot ∧
        (m.fund f).remainder = (m.solv s).remainder) ∧
      ((m.fund f).changed = true → (m.fund f).accrualSlot ≠ (m.solv s).accrualSlot) ∧
      -8999 ≤ (m.fund f).remainder ∧ (m.fund f).remainder ≤ 8999 ∧
      (m.represented o).val = (m.fund f).revision ∧
      (m.planRevision p).val = (m.solv s).revision + 1 := by
  have hs := (h.close_live s o f p).ok_spec hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := closeAt_ok hs
  exact ⟨h1, h2, h3, h4, h5, h7, h6, h8, h15.symm, h9, h10, h11, h12, h13, h14, h16⟩

/-- A plan whose next solvency revision is not the account's plus one is refused by the live
    solvency check. -/
theorem close_revision_refused (h : Refines m) {s : m.S} {o : m.O} {f : m.F} {p : m.P}
    (hr : (m.planRevision p).val ≠ (m.solv s).revision + 1) :
    ∃ e, m.validate_live_close_full_solvency_plan s o f p = ok (.Err e) := by
  obtain ⟨r, hx, hrs⟩ := h.close_live s o f p
  cases r with
  | Ok u => exact absurd hrs.symm (closeAt_revision hr)
  | Err e => exact ⟨e, hx⟩

set_option linter.deprecated false in
/-- A solvency account that is not `Live` is refused by the live solvency check with
    `InvalidAccountData`. -/
theorem close_not_live_refused (h : Refines m) {s : m.S} {o : m.O} {f : m.F} {p : m.P}
    (hl : (m.solv s).live = false) :
    ∃ e, m.validate_live_close_full_solvency_plan s o f p = ok (.Err e) ∧
      m.code e = INVALID_DATA :=
  (h.close_live s o f p).spec_err (by unfold Model.closeSpec closeAt; rw [if_pos (Or.inl hl)])

set_option linter.deprecated false in
/-- The degraded check of a full close refuses with `StateVersionMismatch` an observation that
    does not agree with the account's last joint observation (equal on every field but the joint
    observation hash, the represented funding revision and the accepted feed OI revision). -/
theorem degraded_disagree_refused (h : Refines m) {s : m.S} {o : m.O} {f : m.F} {p : m.P}
    {slot : Std.U64} (ha : m.agrees o (m.last s) = false) :
    ∃ e, m.validate_degraded_close_full_solvency_plan s o f p slot = ok (.Err e) ∧
      m.code e = STATE_VERSION :=
  (h.close_degraded s o f p slot).spec_err (by
    unfold Model.degradedSpec; rw [ha, if_neg Bool.false_ne_true])

set_option linter.deprecated false in
/-- A full close passes the degraded check only with an observation that agrees with the
    account's last joint observation, and with every test of the live check passing at the issue
    slot in place of the observation's acceptance slot. -/
theorem degraded_ok (h : Refines m) {s : m.S} {o : m.O} {f : m.F} {p : m.P} {slot : Std.U64}
    (hx : m.validate_degraded_close_full_solvency_plan s o f p slot = ok (.Ok ())) :
    m.agrees o (m.last s) = true ∧
      (m.solv s).live = true ∧ (m.solv s).inactive = true ∧ (m.solv s).frozenAt = 0 ∧
      (m.solv s).keysSet = true ∧ (m.obs (m.last s)).identity ∧ (m.obs o).identity ∧
      m.liabSpec (m.planLive p) = .ok () ∧
      (m.fund f).revision = (if (m.fund f).changed = true then (m.solv s).fundingRevision + 1
        else (m.solv s).fundingRevision) ∧
      (m.fund f).accrualSlot = slot.val ∧
      (m.solv s).accrualSlot ≤ (m.fund f).accrualSlot ∧
      ((m.fund f).changed = false → (m.fund f).index = (m.solv s).index ∧
        (m.fund f).accrualSlot = (m.solv s).accrualSlot ∧
        (m.fund f).remainder = (m.solv s).remainder) ∧
      ((m.fund f).changed = true → (m.fund f).accrualSlot ≠ (m.solv s).accrualSlot) ∧
      -8999 ≤ (m.fund f).remainder ∧ (m.fund f).remainder ≤ 8999 ∧
      (m.represented o).val = (m.fund f).revision ∧
      (m.planRevision p).val = (m.solv s).revision + 1 := by
  have hs := (h.close_degraded s o f p slot).ok_spec hx
  unfold Model.degradedSpec at hs
  cases ha : m.agrees o (m.last s)
  · rw [ha] at hs; cases hs
  rw [ha, if_pos rfl] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ :=
    closeAt_ok hs
  exact ⟨rfl, h1, h2, h3, h4, h5, h7, h6, h8, h15.symm, h9, h10, h11, h12, h13, h14, h16⟩

/-- `u192_lt` is the order of the two 192-bit numbers. -/
theorem lt_order (h : Refines m) (a b : m.W) :
    m.u192_lt a b = ok (decide (m.value a < m.value b)) :=
  h.lt a b

end Headline.SolvencyCheck
