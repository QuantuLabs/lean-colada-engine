/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Shared.Interface.Hashes
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.List.OfFn

/-! # Feed policy hash: equal preimages, and the injectivity hypothesis

Statements on `hashes::feed_policy_hash` (`programs/shared/src/hashes.rs:4`, colada-shared at the
program candidate edba36ea; the file is the same at the release commit 5b65de6c) with no hypothesis
on the digest. `hashv` and `to_bytes` are opaque in the extraction: they are fields of the model.

* `inputs_eq_of_preimage_eq`: two input tuples whose preimages are equal (the concatenated bytes
  of the six parts), with generations of the same length, are equal.
* `preimage_eq_of_generation_split`: with generations of different lengths, two different input
  tuples have the same preimage, so the length hypothesis is needed.
* `inputs_eq_or_collision`: two equal results of the function, computed with generations of the
  same length, come from the same five inputs, or the digest gives the same 32 bytes for the two
  calls' preimages, which then differ.
* `not_injective_of_total`: for a model whose `hashv` then `to_bytes` returns on every input, as
  SHA-256 does, the hypothesis `hinj` of `Shared.Headline.Hashes.binds` is false: the single-part
  inputs of 33 bytes have 256^33 different preimages and at most 256^32 results.

Not established here: any value of the digest. That two different preimages do not have the same
SHA-256 digest is a computational assumption, not a theorem; `inputs_eq_or_collision` names the
collision it would exclude. The callers of the function, in the wrapper and matcher programs, are
not stated.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Shared.Headline.HashesPreimage
open Shared.Interface.Hashes Shared.Spec.Hashes Shared.Interface

/-! ## The preimage determines the inputs -/

/-- Two input tuples whose six parts have the same concatenated bytes, with generations of the
    same length, are equal: the preimage determines the five inputs. -/
theorem inputs_eq_of_preimage_eq {mi r f mi' r' f' : Array Std.U8 32#usize}
    {g c g' c' : Slice Std.U8} (hg : g.val.length = g'.val.length)
    (hp : (feedPolicyParts (vals mi.val) (vals r.val) (vals f.val) (vals g.val)
        (vals c.val)).flatten =
      (feedPolicyParts (vals mi'.val) (vals r'.val) (vals f'.val) (vals g'.val)
        (vals c'.val)).flatten) :
    mi = mi' ∧ r = r' ∧ f = f' ∧ g = g' ∧ c = c' := by
  simp only [feedPolicyParts, List.flatten_cons, List.flatten_nil, List.append_nil] at hp
  have l32 : ∀ x y : Array Std.U8 32#usize, (vals x.val).length = (vals y.val).length := by
    intro x y
    simp [vals_length]
  obtain ⟨e1, hc2⟩ := List.append_inj (List.append_cancel_left hp) (l32 mi mi')
  obtain ⟨e2, hc3⟩ := List.append_inj hc2 (l32 r r')
  obtain ⟨e3, hc4⟩ := List.append_inj hc3 (l32 f f')
  obtain ⟨e4, e5⟩ := List.append_inj hc4 (by simp [vals_length, hg])
  exact ⟨Aeneas.Std.Array.ext _ _ (vals_inj e1), Aeneas.Std.Array.ext _ _ (vals_inj e2),
    Aeneas.Std.Array.ext _ _ (vals_inj e3), Aeneas.Std.Slice.ext _ _ (vals_inj e4),
    Aeneas.Std.Slice.ext _ _ (vals_inj e5)⟩

/-- A list of at most `2^32 - 1` elements fits in a slice on every platform. -/
theorem length_le_usize_max {α : Type} {l : List α} (h : l.length ≤ 4294967295) :
    l.length ≤ Usize.max := by
  rcases Usize.bounds_eq with hm | hm <;> rw [hm]
  · rw [U32.max_eq]
    exact h
  · rw [U64.max_eq]
    omega

/-- Thirty-two zero bytes. -/
def zeros32 : Array Std.U8 32#usize := Array.repeat 32#usize 0#u8

/-- The one-byte slice `[1]`. -/
def byteOne : Slice Std.U8 := Slice.from [1#u8] (length_le_usize_max (by decide))

/-- The empty slice. -/
def bytesEmpty : Slice Std.U8 := Slice.from [] (length_le_usize_max (by decide))

/-- The hypotheses of `inputs_eq_of_preimage_eq` hold for a concrete input: the same tuple twice,
    with the generation `[1]` and the empty configuration. -/
theorem inputs_eq_of_preimage_eq_witness :
    byteOne.val.length = byteOne.val.length ∧
      (feedPolicyParts (vals zeros32.val) (vals zeros32.val) (vals zeros32.val)
          (vals byteOne.val) (vals bytesEmpty.val)).flatten =
        (feedPolicyParts (vals zeros32.val) (vals zeros32.val) (vals zeros32.val)
          (vals byteOne.val) (vals bytesEmpty.val)).flatten :=
  ⟨rfl, rfl⟩

/-- The length hypothesis of `inputs_eq_of_preimage_eq` is needed: the generation `[1]` with the
    empty configuration and the empty generation with the configuration `[1]` are different inputs
    with the same preimage. -/
theorem preimage_eq_of_generation_split :
    (feedPolicyParts (vals zeros32.val) (vals zeros32.val) (vals zeros32.val)
        (vals byteOne.val) (vals bytesEmpty.val)).flatten =
      (feedPolicyParts (vals zeros32.val) (vals zeros32.val) (vals zeros32.val)
        (vals bytesEmpty.val) (vals byteOne.val)).flatten ∧ byteOne ≠ bytesEmpty := by
  refine ⟨?_, ?_⟩
  · simp only [feedPolicyParts, byteOne, bytesEmpty, Slice.from_val, vals, List.map_cons,
      List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append]
  · intro h
    have hv := congrArg Slice.val h
    simp only [byteOne, bytesEmpty, Slice.from_val] at hv
    exact List.cons_ne_nil _ _ hv

/-! ## Equal results: equal inputs or a collision of the digest -/

variable {m : Model}

/-- On every model of the function: two equal results of `feed_policy_hash`, computed with
    generations of the same length, come from the same five inputs, or `hashv` then `to_bytes`
    gives the same 32 bytes `b` for two lists of parts whose concatenated bytes differ: the two
    calls' parts, whose bytes are `feedPolicyParts` of each call's inputs. No hypothesis on the
    digest. -/
theorem inputs_eq_or_collision (h : Refines m) {mi r f mi' r' f' : Array Std.U8 32#usize}
    {g c g' c' : Slice Std.U8} {b : Array Std.U8 32#usize} (hg : g.val.length = g'.val.length)
    (hx : m.feed_policy_hash mi r f g c = ok b) (hy : m.feed_policy_hash mi' r' f' g' c' = ok b) :
    (mi = mi' ∧ r = r' ∧ f = f' ∧ g = g' ∧ c = c') ∨
      ∃ s t, parts s = feedPolicyParts (vals mi.val) (vals r.val) (vals f.val) (vals g.val)
          (vals c.val) ∧
        parts t = feedPolicyParts (vals mi'.val) (vals r'.val) (vals f'.val) (vals g'.val)
          (vals c'.val) ∧
        (parts s).flatten ≠ (parts t).flatten ∧
        m.hashv s >>= m.to_bytes = ok b ∧ m.hashv t >>= m.to_bytes = ok b := by
  obtain ⟨s, hs, hfs⟩ := h.feed_policy_hash mi r f g c
  obtain ⟨t, ht, hft⟩ := h.feed_policy_hash mi' r' f' g' c'
  rw [hfs] at hx
  rw [hft] at hy
  by_cases hc : (parts s).flatten = (parts t).flatten
  · rw [hs, ht] at hc
    exact Or.inl (inputs_eq_of_preimage_eq hg hc)
  · exact Or.inr ⟨s, t, hs, ht, hc, hx, hy⟩

/-- The 27 bytes of `b"COLADA_MIMIR_V1_FEED_POLICY"`, as a slice. -/
def tagSlice : Slice Std.U8 :=
  Slice.from [67#u8, 79#u8, 76#u8, 65#u8, 68#u8, 65#u8, 95#u8, 77#u8, 73#u8, 77#u8, 73#u8, 82#u8,
    95#u8, 86#u8, 49#u8, 95#u8, 70#u8, 69#u8, 69#u8, 68#u8, 95#u8, 80#u8, 79#u8, 76#u8, 73#u8,
    67#u8, 89#u8] (length_le_usize_max (by decide))

/-- A model of the three functions, used as a witness, in which `hashv` and `to_bytes` return 32
    zero bytes on every input and `feed_policy_hash` returns them too. It is not a model of
    SHA-256. -/
def zeroModel : Model where
  Hash := Unit
  hashv _ := ok ()
  to_bytes _ := ok zeros32
  feed_policy_hash _ _ _ _ _ := ok zeros32

/-- `zeroModel` satisfies the statement of `Shared.Interface.Hashes`. -/
theorem zeroModel_refines : Refines zeroModel where
  feed_policy_hash mimir registry feed generation config := by
    refine ⟨Slice.from [tagSlice, Array.to_slice mimir, Array.to_slice registry,
      Array.to_slice feed, generation, config] (length_le_usize_max (by simp)), ?_, ?_⟩
    · simp only [parts, tagSlice, Array.to_slice, Slice.from_val, List.map_cons, List.map_nil,
        feedPolicyParts]
      rfl
    · simp only [zeroModel, bind_tc_ok]

/-- The hypotheses of `inputs_eq_or_collision` hold for a concrete model and input: `zeroModel`,
    two calls with the same generation `[1]` and the configurations `[]` and `[1]`. Both calls
    return 32 zero bytes, so the theorem gives the collision of its second case. -/
theorem inputs_eq_or_collision_witness :
    Refines zeroModel ∧ byteOne.val.length = byteOne.val.length ∧
      zeroModel.feed_policy_hash zeros32 zeros32 zeros32 byteOne bytesEmpty = ok zeros32 ∧
      zeroModel.feed_policy_hash zeros32 zeros32 zeros32 byteOne byteOne = ok zeros32 :=
  ⟨zeroModel_refines, rfl, rfl, rfl⟩

/-- Without a hypothesis on the digest, two equal results do not determine the inputs: in
    `zeroModel` the configurations `[]` and `[1]`, with the same generation, give the same result.
    The conclusion of `Shared.Headline.Hashes.binds` does not hold there without its hypothesis. -/
theorem zeroModel_equal_results_different_inputs :
    zeroModel.feed_policy_hash zeros32 zeros32 zeros32 byteOne bytesEmpty =
      zeroModel.feed_policy_hash zeros32 zeros32 zeros32 byteOne byteOne ∧
      bytesEmpty ≠ byteOne :=
  ⟨rfl, fun h => (preimage_eq_of_generation_split.2) h.symm⟩

/-! ## The injectivity hypothesis is false for a total digest -/

/-- The byte of value `k`. -/
def byteOf (k : Fin 256) : Std.U8 :=
  UScalar.ofNatCore k.val (by
    rw [UScalarTy.U8_numBits_eq]
    exact Nat.lt_of_lt_of_le k.isLt (by decide))

/-- The single-part input whose part is the 33 bytes of values `v`. -/
def single33 (v : Fin 33 → Fin 256) : Slice (Slice Std.U8) :=
  Slice.from [Slice.from (List.ofFn fun i => byteOf (v i))
    (length_le_usize_max (by rw [List.length_ofFn]; decide))]
    (length_le_usize_max (by simp))

/-- The preimage of `single33 v` is the 33 values of `v`. -/
theorem flatten_parts_single33 (v : Fin 33 → Fin 256) :
    (parts (single33 v)).flatten = List.ofFn fun i => (v i).val := by
  simp only [parts, single33, Slice.from_val, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, vals, List.map_ofFn]
  rfl

/-- The 32 bytes of an array, as values below 256. -/
def digestBytes (a : Array Std.U8 32#usize) : Fin 32 → Fin 256 := fun i =>
  ⟨(a.val[i.val]'(by rw [Array.property]; exact i.isLt)).val,
    Nat.lt_of_lt_of_le (UScalar.hBounds _) (by decide)⟩

/-- An array is determined by its 32 byte values. -/
theorem digestBytes_injective : Function.Injective digestBytes := by
  intro a a' h
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by rw [Array.property, Array.property])
  intro n h1 h2
  have hn : n < 32 := by
    rw [Array.property] at h1
    exact h1
  have he := congrArg (fun d => (d ⟨n, hn⟩).val) h
  exact UScalar.val_eq_imp _ _ he

/-- For a model whose `hashv` then `to_bytes` returns on every input, as SHA-256 does, the
    hypothesis `hinj` of `Shared.Headline.Hashes.binds` is false: the inputs `single33 v` have
    `256^33` different preimages, and their results are among the `256^32` arrays of 32 bytes. -/
theorem not_injective_of_total (htot : ∀ s, ∃ b, m.hashv s >>= m.to_bytes = ok b) :
    ¬ ∀ s t b, m.hashv s >>= m.to_bytes = ok b → m.hashv t >>= m.to_bytes = ok b →
      (parts s).flatten = (parts t).flatten := by
  intro hinj
  have hinjf : Function.Injective
      (fun v : Fin 33 → Fin 256 => digestBytes (Classical.choose (htot (single33 v)))) := by
    intro v w hvw
    have hd := digestBytes_injective hvw
    have hv := Classical.choose_spec (htot (single33 v))
    have hw := Classical.choose_spec (htot (single33 w))
    rw [← hd] at hw
    have hf := hinj _ _ _ hv hw
    rw [flatten_parts_single33, flatten_parts_single33] at hf
    funext i
    exact Fin.ext (congrFun (List.ofFn_inj.mp hf) i)
  have hc := Fintype.card_le_of_injective _ hinjf
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hc
  exact absurd hc (by decide)

/-- The hypothesis of `not_injective_of_total` holds for a concrete model: in `zeroModel`,
    `hashv` then `to_bytes` returns on every input. -/
theorem zeroModel_total : ∀ s, ∃ b, zeroModel.hashv s >>= zeroModel.to_bytes = ok b :=
  fun _ => ⟨zeros32, by simp only [zeroModel, bind_tc_ok]⟩

end Shared.Headline.HashesPreimage
