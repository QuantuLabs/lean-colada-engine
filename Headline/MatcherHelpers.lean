/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.MatcherHelpers

/-!
# Headline theorems on the lifecycle helpers of `PositionAuthorizationLocatorVNext::decode`

From `Interface.MatcherHelpers`: the eight helpers (`programs/engine/src/state/matcher.rs:581-624`,
program commit 5b65de6c) return on every input. `pending_invalid` answers `Ok(false)` without a
pending close and `Ok(true)` for a pending close with a status outside 2 to 5; for a pending close
with a status from 2 to 5 it raises the error of code 40 (`MatcherError::VNextAccountLength`) on
an account shorter than 280 bytes, and on a longer account it answers the expression of the Rust:
the zero test of the `u64` at byte 272 or one of the six other checks. Concrete inputs show each
specification passing and refusing.

The statements hold of any model that satisfies `Interface.MatcherHelpers.Refines`; this file
does not establish that the extraction does.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.MatcherHelpers
open Interface.MatcherHelpers Spec.MatcherHelpers Spec.CodecBytes
open Spec.MatcherPositionCodec (u64)

variable {m : Model}

/-- None of the eight helpers panics: each returns on every input. -/
theorem helpers_return (h : Refines m) (d : Slice Std.U8) (p st : Std.U8) (cs : Std.U64)
    (ct : Std.I64) (tn fn : Std.U64) :
    (∃ b, m.closed_without_pending p cs ct = ok b) ∧
      (∃ r, m.pending_invalid d p st cs ct tn fn = ok r) ∧
      (∃ b, m.status2_invalid st tn fn = ok b) ∧ (∃ b, m.status3_invalid st cs tn fn = ok b) ∧
      (∃ b, m.status45_invalid st cs tn fn = ok b) ∧
      (∃ b, m.open_closed_invalid st cs ct = ok b) ∧ (∃ b, m.ts_without_slot cs ct = ok b) ∧
      (∃ b, m.slot_without_terminal cs tn = ok b) := by
  obtain ⟨r, hr, -⟩ := h.pending_invalid d p st cs ct tn fn
  exact ⟨⟨_, h.closed_without_pending p cs ct⟩, ⟨r, hr⟩, ⟨_, h.status2_invalid st tn fn⟩,
    ⟨_, h.status3_invalid st cs tn fn⟩, ⟨_, h.status45_invalid st cs tn fn⟩,
    ⟨_, h.open_closed_invalid st cs ct⟩, ⟨_, h.ts_without_slot cs ct⟩,
    ⟨_, h.slot_without_terminal cs tn⟩⟩

/-- Without a pending close, `pending_invalid` answers `Ok(false)`, whatever the account. -/
theorem pending_invalid_no_pending (h : Refines m) (d : Slice Std.U8) (p st : Std.U8)
    (cs : Std.U64) (ct : Std.I64) (tn fn : Std.U64) (hp : p.val = 0) :
    m.pending_invalid d p st cs ct tn fn = ok (.Ok false) := by
  have hs : pendingInvalid (d.val.map (·.val)) p.val st.val cs.val ct.bv.toNat tn.val fn.val =
      .ok false := by
    unfold pendingInvalid
    rw [hp]
    rfl
  obtain ⟨v, hv, he⟩ := (h.pending_invalid d p st cs ct tn fn).spec_ok hs
  rw [hv, show v = false from he]

/-- For a pending close with a status outside 2 to 5, `pending_invalid` answers `Ok(true)`,
    whatever the account. -/
theorem pending_invalid_other_status (h : Refines m) (d : Slice Std.U8) (p st : Std.U8)
    (cs : Std.U64) (ct : Std.I64) (tn fn : Std.U64) (hp : p.val ≠ 0)
    (hst : ¬(st.val = 2 ∨ st.val = 3 ∨ st.val = 4 ∨ st.val = 5)) :
    m.pending_invalid d p st cs ct tn fn = ok (.Ok true) := by
  have hs : pendingInvalid (d.val.map (·.val)) p.val st.val cs.val ct.bv.toNat tn.val fn.val =
      .ok true := by
    unfold pendingInvalid
    have h1 : (p.val == 0) = false := beq_eq_false_iff_ne.mpr hp
    have h2 : (st.val == 2 || st.val == 3 || st.val == 4 || st.val == 5) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      omega
    simp only [h1, h2]
    rfl
  obtain ⟨v, hv, he⟩ := (h.pending_invalid d p st cs ct tn fn).spec_ok hs
  rw [hv, show v = true from he]

/-- For a pending close with a status from 2 to 5, on an account shorter than 280 bytes,
    `pending_invalid` raises the error of code 40, `MatcherError::VNextAccountLength`. -/
theorem pending_invalid_short (h : Refines m) (d : Slice Std.U8) (p st : Std.U8)
    (cs : Std.U64) (ct : Std.I64) (tn fn : Std.U64) (hp : p.val ≠ 0)
    (hst : st.val = 2 ∨ st.val = 3 ∨ st.val = 4 ∨ st.val = 5) (hl : d.val.length < 280) :
    ∃ e, m.pending_invalid d p st cs ct tn fn = ok (.Err e) ∧ m.code e = 40 := by
  have hs : pendingInvalid (d.val.map (·.val)) p.val st.val cs.val ct.bv.toNat tn.val fn.val =
      .error 40 := by
    unfold pendingInvalid
    have h1 : (p.val == 0) = false := beq_eq_false_iff_ne.mpr hp
    have h2 : (st.val == 2 || st.val == 3 || st.val == 4 || st.val == 5) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq]
      omega
    rw [h1, h2, ite_eq_right Bool.false_ne_true, ite_eq_right (by decide),
      ite_eq_left (by rw [List.length_map]; exact hl)]
    rfl
  exact (h.pending_invalid d p st cs ct tn fn).spec_err hs

/-- For a pending close with a status from 2 to 5, on an account of at least 280 bytes,
    `pending_invalid` answers `Ok` of the Rust expression: the `u64` at byte 272 is zero, or one of
    `status2_invalid`, `status3_invalid`, `status45_invalid`, `open_closed_invalid`,
    `ts_without_slot`, `slot_without_terminal` holds. -/
theorem pending_invalid_long (h : Refines m) (d : Slice Std.U8) (p st : Std.U8)
    (cs : Std.U64) (ct : Std.I64) (tn fn : Std.U64) (hp : p.val ≠ 0)
    (hst : st.val = 2 ∨ st.val = 3 ∨ st.val = 4 ∨ st.val = 5) (hl : 280 ≤ d.val.length) :
    m.pending_invalid d p st cs ct tn fn = ok (.Ok (u64 (d.val.map (·.val)) 272 == 0 ||
      status2Invalid st.val tn.val fn.val || status3Invalid st.val cs.val tn.val fn.val ||
      status45Invalid st.val cs.val tn.val fn.val ||
      openClosedInvalid st.val cs.val ct.bv.toNat || tsWithoutSlot cs.val ct.bv.toNat ||
      slotWithoutTerminal cs.val tn.val)) := by
  have hs := h.pending_invalid d p st cs ct tn fn
  unfold pendingInvalid at hs
  have h1 : (p.val == 0) = false := beq_eq_false_iff_ne.mpr hp
  have h2 : (st.val == 2 || st.val == 3 || st.val == 4 || st.val == 5) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]
    omega
  rw [h1, h2, ite_eq_right Bool.false_ne_true, ite_eq_right (by decide),
    ite_eq_right (by rw [List.length_map]; omega)] at hs
  obtain ⟨v, hv, he⟩ := hs.spec_ok rfl
  rw [hv, show v = _ from he]

/-! ## Witnesses -/

/-- The hypotheses of `pending_invalid_short` hold on the empty account with a pending close and
    status 2: the answer is the error of code 40. -/
theorem pending_invalid_short_witness (h : Refines m) :
    ∃ e, m.pending_invalid (Slice.new Std.U8) 1#u8 2#u8 0#u64 0#i64 0#u64 0#u64 =
      ok (.Err e) ∧ m.code e = 40 :=
  pending_invalid_short h _ _ _ _ _ _ _ (by decide) (by decide) (by decide)

/-- The hypothesis of `pending_invalid_no_pending` holds on the empty account with no pending
    close: the answer is `Ok(false)`. -/
theorem pending_invalid_no_pending_witness (h : Refines m) :
    m.pending_invalid (Slice.new Std.U8) 0#u8 2#u8 0#u64 0#i64 0#u64 0#u64 = ok (.Ok false) :=
  pending_invalid_no_pending h _ _ _ _ _ _ _ (by decide)

/-- The hypotheses of `pending_invalid_other_status` hold on the empty account with a pending
    close and status 1: the answer is `Ok(true)`. -/
theorem pending_invalid_other_status_witness (h : Refines m) :
    m.pending_invalid (Slice.new Std.U8) 1#u8 1#u8 0#u64 0#i64 0#u64 0#u64 = ok (.Ok true) :=
  pending_invalid_other_status h _ _ _ _ _ _ _ (by decide) (by decide)

/-! ## Concrete inputs: each specification passing and refusing -/

/-- A closed slot without a pending close is refused; with a pending close it is not. -/
theorem closedWithoutPending_flags :
    closedWithoutPending 0 1 0 = true ∧ closedWithoutPending 1 1 0 = false := by
  decide

/-- Status 2 with nonces zero passes; with a final nonce of 1 it is refused. -/
theorem status2Invalid_flags : status2Invalid 2 0 0 = false ∧ status2Invalid 2 0 1 = true := by
  decide

/-- Status 3 with a closed slot, terminal nonce 1 and final nonce 0 passes; with a zero terminal
    nonce it is refused. -/
theorem status3Invalid_flags :
    status3Invalid 3 5 1 0 = false ∧ status3Invalid 3 5 0 0 = true := by
  decide

/-- Status 4 with a closed slot and both nonces 1 passes; with a zero closed slot it is
    refused. -/
theorem status45Invalid_flags :
    status45Invalid 4 5 1 1 = false ∧ status45Invalid 4 0 1 1 = true := by
  decide

/-- Status 2 with no closed slot or time passes; with a closed slot it is refused. -/
theorem openClosedInvalid_flags :
    openClosedInvalid 2 0 0 = false ∧ openClosedInvalid 2 1 0 = true := by
  decide

/-- A closed time with a closed slot passes; without one it is refused. -/
theorem tsWithoutSlot_flags : tsWithoutSlot 1 1 = false ∧ tsWithoutSlot 0 1 = true := by
  decide

/-- A closed slot with a terminal nonce passes; without one it is refused. -/
theorem slotWithoutTerminal_flags :
    slotWithoutTerminal 1 1 = false ∧ slotWithoutTerminal 1 0 = true := by
  decide

set_option maxRecDepth 20000 in
/-- A pending close in status 3 with the `u64` 1 at byte 272, closed slot 5, closed time 6,
    terminal nonce 1 and final nonce 0 passes. -/
theorem pendingInvalid_passes : pendingInvalid (zeros 272 ++ le 8 1) 1 3 5 6 1 0 = .ok false := by
  rfl

set_option maxRecDepth 20000 in
/-- The same account with a zero `u64` at byte 272 is refused. -/
theorem pendingInvalid_rejects_zero_nonce : pendingInvalid (zeros 280) 1 3 5 6 1 0 = .ok true := by
  rfl

set_option maxRecDepth 20000 in
/-- The same account on 279 bytes raises the error of code 40. -/
theorem pendingInvalid_rejects_short : pendingInvalid (zeros 279) 1 3 5 6 1 0 = .error 40 := by
  rfl

end Headline.MatcherHelpers
