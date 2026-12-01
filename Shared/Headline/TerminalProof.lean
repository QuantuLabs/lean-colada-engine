/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Shared.Interface.TerminalProof

/-!
# Headline theorems on the extracted `validate_lifecycle`

Headline theorems on the extracted `validate_lifecycle` (terminal_proof.rs:130), from
`Shared.Interface.TerminalProof` and the specification of `Shared/Spec/TerminalProof.lean`.

The theorems take the `Refines` statements of `Shared.Interface.TerminalProof` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Shared.Headline.TerminalProof
open Shared.Interface.TerminalProof Shared.Spec.TerminalProof Shared.Interface

variable {m : Model}

/-- On any data, an `Ok` from `validate_lifecycle` means: the market's byte 9 is 4; the runtime's
    byte 9 is 2, its bytes 360 to 363 are 6, 3, 0 or 2, and 3; the view's byte 9 is 4 and its byte
    226 is 3; the obligations are zero. -/
theorem ok_bytes (h : Refines m) {market runtime view : Slice Std.U8} {oz : Bool} {a : m.Abi}
    (hx : m.validate_lifecycle market runtime view oz a = ok (.Ok ())) :
    (vals market.val)[9]? = some 4 ∧ (vals runtime.val)[9]? = some 2 ∧
      (vals runtime.val)[360]? = some 6 ∧ (vals runtime.val)[361]? = some 3 ∧
      ((vals runtime.val)[362]? = some 0 ∨ (vals runtime.val)[362]? = some 2) ∧
      (vals runtime.val)[363]? = some 3 ∧ (vals view.val)[9]? = some 4 ∧
      (vals view.val)[226]? = some 3 ∧ oz = true := by
  have hd := h.lifecycle_ok market runtime view oz a hx
  simp only [lifecycleDone, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hd
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- With at least 10 market bytes, 364 runtime bytes and 227 view bytes, `validate_lifecycle`
    returns `Ok` exactly when the test passes. -/
theorem ok_iff (h : Refines m) {market runtime view : Slice Std.U8} {oz : Bool} {a : m.Abi}
    (hm : 10 ≤ market.val.length) (hr : 364 ≤ runtime.val.length) (hv : 227 ≤ view.val.length) :
    m.validate_lifecycle market runtime view oz a = ok (.Ok ()) ↔
      lifecycleDone (vals market.val) (vals runtime.val) (vals view.val) oz = true := by
  refine ⟨h.lifecycle_ok market runtime view oz a, fun hd => ?_⟩
  have hs : validateLifecycle (vals market.val) (vals runtime.val) (vals view.val) oz (m.abi a) =
      .ok () := by
    simp [validateLifecycle, hd]
  obtain ⟨v, hx, -⟩ :=
    _root_.Interface.Refines.spec_ok (h.validate_lifecycle market runtime view oz a hm hr hv) hs
  exact hx

/-- With at least 10 market bytes, 364 runtime bytes and 227 view bytes, every error of
    `validate_lifecycle` is the incomplete-lifecycle code of its ABI: 75 for the wrapper, 60 for
    the matcher. -/
theorem err_code (h : Refines m) {market runtime view : Slice Std.U8} {oz : Bool} {a : m.Abi}
    (hm : 10 ≤ market.val.length) (hr : 364 ≤ runtime.val.length) (hv : 227 ≤ view.val.length)
    {e : m.E} (hx : m.validate_lifecycle market runtime view oz a = ok (.Err e)) :
    m.code e = incompleteLifecycle (m.abi a) := by
  have hs :=
    _root_.Interface.Refines.err_spec (h.validate_lifecycle market runtime view oz a hm hr hv) hx
  unfold validateLifecycle at hs
  split at hs
  · cases hs
  · exact (Except.error.inj hs).symm

end Shared.Headline.TerminalProof
