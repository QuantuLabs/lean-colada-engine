/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Shared.Interface.Hashes

/-!
# A conditional statement on the extracted `feed_policy_hash`, for an injective abstract digest

The statements on the extracted `feed_policy_hash` (hashes.rs:4) that hold for the program's digest
are in `Shared.Headline.HashesPreimage`: equal preimages come from equal inputs
(`inputs_eq_of_preimage_eq`), and equal results come from equal inputs or from a collision of the
digest (`inputs_eq_or_collision`). This file keeps `binds`, a statement about a model whose digest
`hashv` is injective (the hypothesis `hinj`), from `Shared.Interface.Hashes`, where `hashv` is
opaque. That hypothesis is false for a 32-byte digest that returns on every input, as SHA-256 does
(`Shared.Headline.HashesPreimage.not_injective_of_total`): `binds` states nothing about the
program's digest.

The theorems take the `Refines` statements of `Shared.Interface.Hashes` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Shared.Headline.Hashes
open Shared.Interface.Hashes Shared.Spec.Hashes Shared.Interface

variable {m : Model}

/-- A statement about a model whose digest is injective: if two digests with the same bytes (after
    `to_bytes`) always come from parts with the same concatenated bytes (`hinj`), then two equal
    results of `feed_policy_hash`, computed with generations of the same length, come from the
    same five inputs.

    The hypothesis `hinj` cannot hold for a 32-byte digest that returns on every input, as the
    Rust `solana_sha256_hasher::hashv` (SHA-256) does: there are more preimages than arrays of 32
    bytes (`Shared.Headline.HashesPreimage.not_injective_of_total`). For the program's digest the
    hypothesis is false and the theorem states nothing; it is not counted among the theorems that
    hold without a hypothesis. The statements with no hypothesis on the digest are
    `Shared.Headline.HashesPreimage.inputs_eq_of_preimage_eq` (equal preimages, equal inputs) and
    `Shared.Headline.HashesPreimage.inputs_eq_or_collision` (equal results, equal inputs or a
    collision of the digest). -/
theorem binds (h : Refines m)
    (hinj : ∀ s t b, m.hashv s >>= m.to_bytes = ok b → m.hashv t >>= m.to_bytes = ok b →
      (parts s).flatten = (parts t).flatten)
    {mi r f mi' r' f' : Array Std.U8 32#usize} {g c g' c' : Slice Std.U8}
    {b : Array Std.U8 32#usize} (hg : g.val.length = g'.val.length)
    (hx : m.feed_policy_hash mi r f g c = ok b) (hy : m.feed_policy_hash mi' r' f' g' c' = ok b) :
    mi = mi' ∧ r = r' ∧ f = f' ∧ g = g' ∧ c = c' := by
  obtain ⟨s, hs, hfs⟩ := h.feed_policy_hash mi r f g c
  obtain ⟨t, ht, hft⟩ := h.feed_policy_hash mi' r' f' g' c'
  rw [hfs] at hx
  rw [hft] at hy
  have hc := hinj s t b hx hy
  rw [hs, ht] at hc
  simp only [feedPolicyParts, List.flatten_cons, List.flatten_nil, List.append_nil] at hc
  have l32 : ∀ x y : Array Std.U8 32#usize, (vals x.val).length = (vals y.val).length := by
    intro x y
    simp [vals_length]
  obtain ⟨e1, hc2⟩ := List.append_inj (List.append_cancel_left hc) (l32 mi mi')
  obtain ⟨e2, hc3⟩ := List.append_inj hc2 (l32 r r')
  obtain ⟨e3, hc4⟩ := List.append_inj hc3 (l32 f f')
  obtain ⟨e4, e5⟩ := List.append_inj hc4 (by simp [vals_length, hg])
  exact ⟨Aeneas.Std.Array.ext _ _ (vals_inj e1), Aeneas.Std.Array.ext _ _ (vals_inj e2),
    Aeneas.Std.Array.ext _ _ (vals_inj e3), Aeneas.Std.Slice.ext _ _ (vals_inj e4),
    Aeneas.Std.Slice.ext _ _ (vals_inj e5)⟩

end Shared.Headline.Hashes
