/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Cross

/-!
# Headline theorems on the extracted cross-collateral moves

Headline theorems on the extracted cross-collateral moves, from `Interface.Cross`.

Rust source: `cross.rs` under `programs/engine/src` at commit d8a4d29f, as `Interface.Cross` gives
it.

The theorems take the `Refines` statements of `Interface.Cross` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Cross
open Interface.Cross

variable {m : Model} {b nb : m.Bucket} {a na : m.Alloc} {eb ea f q : Std.U64}

/-- Funding keeps the bucket's collateral: free plus deployed atoms are unchanged. -/
theorem fund_conserves (h : Refines m) {inc : Bool}
    (hx : m.fund b a eb ea f q inc = ok (.Ok (nb, na))) :
    (m.free nb).val + (m.deployed nb).val = (m.free b).val + (m.deployed b).val := by
  obtain ⟨-, -, -, -, -, h6, h7, -⟩ := h.fund b a eb ea f q inc nb na hx
  omega

/-- Reserving an order keeps the bucket's collateral. -/
theorem reserve_conserves (h : Refines m) (hx : m.reserve b a eb ea f q = ok (.Ok (nb, na))) :
    (m.free nb).val + (m.deployed nb).val = (m.free b).val + (m.deployed b).val := by
  obtain ⟨-, -, -, -, -, h6, h7, -⟩ := h.reserve b a eb ea f q nb na hx
  omega

/-- Cancelling an order keeps the bucket's collateral. -/
theorem cancel_conserves (h : Refines m) (hx : m.cancel b a eb ea = ok (.Ok (nb, na))) :
    (m.free nb).val + (m.deployed nb).val = (m.free b).val + (m.deployed b).val := by
  obtain ⟨-, -, h3, h4, -⟩ := h.cancel b a eb ea nb na hx
  omega

/-- Consuming a reservation keeps the bucket's collateral. -/
theorem consume_conserves (h : Refines m) (hx : m.consume b a eb ea f q = ok (.Ok (nb, na))) :
    (m.free nb).val + (m.deployed nb).val = (m.free b).val + (m.deployed b).val := by
  obtain ⟨-, -, -, -, -, -, he, hne, -⟩ := h.consume b a eb ea f q nb na hx
  by_cases hf : f = m.funded a
  · rw [he hf]
  · obtain ⟨h1, h2, -⟩ := hne hf
    omega

/-- A sweep either changes nothing, or takes the allocation's funded atoms out of the deployed
    atoms and adds its returnable atoms to the free atoms. -/
theorem sweep_moves (h : Refines m) (hx : m.sweep b a eb ea = ok (.Ok (nb, na))) :
    (nb = b ∧ na = a) ∨
      (m.free nb).val + (m.deployed nb).val + (m.funded a).val =
        (m.free b).val + (m.deployed b).val + (m.returnable a).val := by
  rcases h.sweep b a eb ea nb na hx with h0 | ⟨-, -, h3, h4, -⟩
  · exact .inl h0
  · exact .inr (by omega)

/-- A move whose expected bucket or allocation revision is not the stored one is refused: fund,
    reserve, cancel and consume never return accounts for it. -/
theorem moves_check_revisions (h : Refines m) (hs : m.bucketRev b ≠ eb ∨ m.allocRev a ≠ ea)
    (nb : m.Bucket) (na : m.Alloc) :
    (∀ f q inc, m.fund b a eb ea f q inc ≠ ok (.Ok (nb, na))) ∧
      (∀ f q, m.reserve b a eb ea f q ≠ ok (.Ok (nb, na))) ∧
      m.cancel b a eb ea ≠ ok (.Ok (nb, na)) ∧
      ∀ f q, m.consume b a eb ea f q ≠ ok (.Ok (nb, na)) := by
  refine ⟨fun f q inc hx => ?_, fun f q hx => ?_, fun hx => ?_, fun f q hx => ?_⟩
  · obtain ⟨h1, h2, -⟩ := h.fund b a eb ea f q inc nb na hx
    rcases hs with hs | hs <;> contradiction
  · obtain ⟨h1, h2, -⟩ := h.reserve b a eb ea f q nb na hx
    rcases hs with hs | hs <;> contradiction
  · obtain ⟨h1, h2, -⟩ := h.cancel b a eb ea nb na hx
    rcases hs with hs | hs <;> contradiction
  · obtain ⟨h1, h2, -⟩ := h.consume b a eb ea f q nb na hx
    rcases hs with hs | hs <;> contradiction

end Headline.Cross
