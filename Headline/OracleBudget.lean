/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleBudget

/-!
# Headline theorems on the extracted FeedOI budget and quality marker

Headline theorems on the extracted FeedOI budget and quality marker, from
`Interface.OracleBudget` and the properties in `Spec/OracleBudget.lean`.

Rust source: `oracle/admission.rs` under `programs/engine/src` at commit 8f7606dd, as
`Interface.OracleBudget` gives it.

The theorems take the `Refines` statements of `Interface.OracleBudget` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleBudget
open Interface.OracleBudget RealSpec.OracleBudget

variable {m : Model}

/-- An accepted budget is at most the FeedOI cap of 5 · 10^10 (quote e6). -/
theorem budget_le_cap' (h : Refines m) {depth mult r : Std.U128}
    (hr : m.depth_budget depth mult = ok (.Ok r)) : r.val ≤ feedOiCap := by
  have hs := (h.depth_budget depth mult).ok_spec hr
  revert hs
  cases hb : budget depth.val mult.val with
  | none => intro hs; cases hs
  | some b => intro hs; rw [← Except.ok.inj hs]; exact budget_le_cap hb

/-- More depth never gives a smaller budget, at the same multiple. -/
theorem budget_mono' (h : Refines m) {d d' mult r r' : Std.U128} (hd : d.val ≤ d'.val)
    (hr : m.depth_budget d mult = ok (.Ok r)) (hr' : m.depth_budget d' mult = ok (.Ok r')) :
    r.val ≤ r'.val := by
  have hs := (h.depth_budget d mult).ok_spec hr
  have hs' := (h.depth_budget d' mult).ok_spec hr'
  revert hs hs'
  cases hb : budget d.val mult.val with
  | none => intro hs; cases hs
  | some b =>
    cases hb' : budget d'.val mult.val with
    | none => intro _ hs'; cases hs'
    | some b' =>
      intro hs hs'
      rw [← Except.ok.inj hs, ← Except.ok.inj hs']
      exact budget_mono hd hb hb'

/-- A hash built by `quality_policy_hash` is recognised by `is_quality`, whatever the binding. -/
theorem quality_round_trip (h : Refines m) (binding : Array Std.U8 32#usize) :
    ∃ out, m.quality_policy_hash binding = ok out ∧ m.is_quality out.to_slice = ok true := by
  obtain ⟨out, ho, hv⟩ := h.quality_policy_hash binding
  refine ⟨out, ho, ?_⟩
  rw [h.is_quality]
  have : out.to_slice.val = out.val := by simp [Array.to_slice, Slice.from_val]
  rw [this, hv, isQuality_qualityHash]

end Headline.OracleBudget
