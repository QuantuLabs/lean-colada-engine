/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.PoolFeeCallers
public import Headline.PoolFee

/-!
# Headline theorems on the two extracted callers of the candidate Open fee

Headline theorems on the two extracted callers of the candidate Open fee, from
`Interface.PoolFeeCallers` and `Headline.PoolFee`.

Rust source: `accounting/position.rs` under `programs/engine/src` at commit c28dc4d3, as
`Interface.PoolFeeCallers` gives it.

The theorems take the `Refines` statements of `Interface.PoolFeeCallers` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.PoolFeeCallers
open Interface.PoolFeeCallers

variable {m : Model}

/-- A successful Open with its fee neither creates nor loses an atom against the allocation
    candidate it charges: the free atoms, the pool backing and the fee claims after it add up to
    those of that candidate. -/
theorem open_with_fee_conserves (h0 : Interface.PoolFee.Refines m.toModel) (h : Refines m)
    {g : m.G} {t : m.T} {vault alloc n c : Std.U64} {tf ps : Std.U16} {plo phi : Std.U128}
    {dec : Std.U8} {r : m.Out}
    (hx : m.open_with_fee g t vault alloc n c tf ps plo phi dec = ok (.Ok r)) :
    ∃ a, m.open_allocation g t vault alloc = ok (.Ok a) ∧
      (m.freeOut r).val + (m.backingOut r).val + (m.claimsOut r).val =
        (m.freeIn a).val + (m.backingIn a).val + (m.claimsIn a).val := by
  obtain ⟨a, ha, hf⟩ := h.open_with_fee g t vault alloc n c tf ps plo phi dec r hx
  exact ⟨a, ha, Headline.PoolFee.pool_fee_conserves h0 hf⟩

/-- A successful Increase with its fee neither creates nor loses an atom against the allocation
    candidate it charges. -/
theorem increase_with_fee_conserves (h0 : Interface.PoolFee.Refines m.toModel) (h : Refines m)
    {g : m.G} {t : m.T} {p : m.P} {vault alloc n c : Std.U64} {tf ps : Std.U16}
    {plo phi : Std.U128} {dec : Std.U8} {r : m.Out}
    (hx : m.increase_with_fee g t p vault alloc n c tf ps plo phi dec = ok (.Ok r)) :
    ∃ a, (m.freeOut r).val + (m.backingOut r).val + (m.claimsOut r).val =
        (m.freeIn a).val + (m.backingIn a).val + (m.claimsIn a).val ∧
      (m.feeQuote r).val = n.val * tf.val / 1000000 + c.val := by
  obtain ⟨a, hf⟩ := h.increase_with_fee g t p vault alloc n c tf ps plo phi dec r hx
  obtain ⟨-, -, -, -, h5, -⟩ := h0.pool_fee a n c tf ps plo phi dec r hf
  exact ⟨a, Headline.PoolFee.pool_fee_conserves h0 hf, h5⟩

end Headline.PoolFeeCallers
