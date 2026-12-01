/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Shared.Interface.RetirementProof
public import Shared.Props.RetirementProof

/-!
# Headline theorems on the extracted `retirement_proof::flat`

Headline theorems on the extracted `retirement_proof::flat` (retirement_proof.rs:10) and `zero`
(retirement_proof.rs:4), from `Shared.Interface.RetirementProof`, the specification of
`Shared/Spec/RetirementProof.lean` and its properties (`Shared/Props/RetirementProof.lean`).

The theorems take the `Refines` statements of `Shared.Interface.RetirementProof` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Shared.Headline.RetirementProof
open Shared.Interface.RetirementProof Shared.Spec.RetirementProof Shared.Props.RetirementProof
  Shared.Interface

variable {m : Model}

/-- On any data, `flat` returns a value: it does not panic. -/
theorem flat_total (h : Refines m)
    (margin solvency pool share wind creator protocol : Slice Std.U8) :
    ∃ b, m.flat margin solvency pool share wind creator protocol = ok b :=
  ⟨_, h.flat margin solvency pool share wind creator protocol⟩

/-- `flat` returns `true` exactly when the specification holds on the bytes; `flat_true_iff`
    lists its 30 tests. -/
theorem flat_iff (h : Refines m)
    {margin solvency pool share wind creator protocol : Slice Std.U8} :
    m.flat margin solvency pool share wind creator protocol = ok true ↔
      flat (vals margin.val) (vals solvency.val) (vals pool.val) (vals share.val)
        (vals wind.val) (vals creator.val) (vals protocol.val) = true := by
  rw [h.flat, Result.ok.injEq]

/-- When `flat` returns `true`, the accounts have 256, 768, 656, 240, 176, 96 and 96 bytes. -/
theorem flat_lengths (h : Refines m)
    {margin solvency pool share wind creator protocol : Slice Std.U8}
    (hx : m.flat margin solvency pool share wind creator protocol = ok true) :
    margin.val.length = 256 ∧ solvency.val.length = 768 ∧ pool.val.length = 656 ∧
      share.val.length = 240 ∧ wind.val.length = 176 ∧ creator.val.length = 96 ∧
      protocol.val.length = 96 := by
  have hf := (flat_true_iff _ _ _ _ _ _ _).1 ((flat_iff h).1 hx)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hf
  simp only [vals_length] at h1 h2 h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- When `flat` returns `true`, the pool bytes at every index of `[392 + 24 k, 392 + 24 k + 8)`,
    `k < 8`, are 0 (the loop `(392..584).step_by(24)`). -/
theorem flat_pool_slots (h : Refines m)
    {margin solvency pool share wind creator protocol : Slice Std.U8}
    (hx : m.flat margin solvency pool share wind creator protocol = ok true) :
    ∀ k, k < 8 → ∀ i, 392 + 24 * k ≤ i → i < 392 + 24 * k + 8 →
      (vals pool.val)[i]? = some 0 := by
  have hf := (flat_true_iff _ _ _ _ _ _ _).1 ((flat_iff h).1 hx)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hp, -⟩ := hf
  intro k hk i hi1 hi2
  exact ((zeroRange_iff _ _ _).1 ((poolSlotsZero_iff _).1 hp k hk)).2.2 i hi1 hi2

/-- When `flat` returns `true` and the solvency bytes 600 to 607 are `b"D2Q6S001"`, the solvency
    bytes 608 to 631 are 0. -/
theorem flat_marker (h : Refines m)
    {margin solvency pool share wind creator protocol : Slice Std.U8}
    (hx : m.flat margin solvency pool share wind creator protocol = ok true)
    (hd : ((vals solvency.val).drop 600).take 8 = d2q6s001) :
    ∀ i, 608 ≤ i → i < 632 → (vals solvency.val)[i]? = some 0 := by
  have hf := (flat_true_iff _ _ _ _ _ _ _).1 ((flat_iff h).1 hx)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmk, -⟩ := hf
  have hz : zeroRange (vals solvency.val) 608 632 = true := hmk.resolve_left (fun hne => hne hd)
  exact ((zeroRange_iff _ _ _).1 hz).2.2

/-- `zero(data, start, end)` returns `true` exactly when `start ≤ end ≤ data.len()` and the bytes
    `data[start..end]` are 0. -/
theorem zero_iff (h : Refines m) {data : Slice Std.U8} {start stop : Std.Usize} :
    m.zero data start stop = ok true ↔
      start.val ≤ stop.val ∧ stop.val ≤ data.val.length ∧
        ∀ i, start.val ≤ i → i < stop.val → (vals data.val)[i]? = some 0 := by
  rw [h.zero, Result.ok.injEq, zeroRange_iff, vals_length]

end Shared.Headline.RetirementProof
