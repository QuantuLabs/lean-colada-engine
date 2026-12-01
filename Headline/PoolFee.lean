/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.PoolFee

/-!
# Headline theorems on the extracted candidate Open fee

Headline theorems on the extracted candidate Open fee, from `Interface.PoolFee`.

Rust source: `accounting/position.rs` under `programs/engine/src` at commit c28dc4d3, as
`Interface.PoolFee` gives it.

The theorems take the `Refines` statements of `Interface.PoolFee` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.PoolFee
open Interface.PoolFee

variable {m : Model} {a : m.Alloc} {n c : Std.U64} {tf ps : Std.U16} {plo phi : Std.U128}
  {dec : Std.U8} {r : m.Out}

/-- No atom is created or lost: the trader's free atoms, the pool backing and the fee claims sum
    to the same total before and after the Open fee. -/
theorem pool_fee_conserves (h : Refines m) (hx : m.pool_fee a n c tf ps plo phi dec = ok (.Ok r)) :
    (m.freeOut r).val + (m.backingOut r).val + (m.claimsOut r).val =
      (m.freeIn a).val + (m.backingIn a).val + (m.claimsIn a).val := by
  obtain ⟨h1, -, h3, h4, -⟩ := h.pool_fee a n c tf ps plo phi dec r hx
  omega

/-- With a trader fee rate of 0, the charge is the pool cost, nothing goes to the protocol or the
    creator, and every debited atom goes to the pool backing. -/
theorem zero_rate_all_to_pool (h : Refines m)
    (hx : m.pool_fee a n c 0#u16 ps plo phi dec = ok (.Ok r)) :
    (m.feeQuote r).val = c.val ∧ (m.protocol r).val = 0 ∧ (m.creator r).val = 0 ∧
      (m.backingOut r).val = (m.backingIn a).val + (m.debit r).val ∧
      (m.claimsOut r).val = (m.claimsIn a).val := by
  obtain ⟨-, -, h3, h4, h5, h6, h7⟩ := h.pool_fee a n c 0#u16 ps plo phi dec r hx
  have h0 : (0#u16 : Std.U16).val = 0 := rfl
  rw [h0] at h5 h6 h7
  have hp : (m.protocol r).val = 0 := by
    rcases h6 with h6 | h6
    · exact h6
    · simp at h6
  have hc : (m.creator r).val = 0 := by
    rcases h7 with h7 | h7
    · exact h7
    · simp at h7
  refine ⟨by simpa using h5, hp, hc, by omega, by omega⟩

end Headline.PoolFee
