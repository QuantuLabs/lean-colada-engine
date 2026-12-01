/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.BucketCodecM
public import Props.ByteLayoutM

/-!
# Properties of the hand specification of the owner bucket codec

Properties of the hand specification of the owner bucket codec (`Spec/BucketCodecM.lean`,
program candidate edba36ea), without extracted code: the bytes of a ring and the values read
back from them, the fields read back from the layout, both round trips, what `decode` accepts and
refuses, what `encode` returns, and the bytes of the revision and of the free and allocated atoms
written in place.

Rust source: `state/accounts.rs` under `programs/engine/src` at commit edba36ea, as
`Spec.BucketCodecM` gives it.

The tactic macros `bk_tac` (28 uses) and `bk_write_tac` (3 uses) hold the `simp` sets that split the
layout into its pieces, for reads and for writes in place, each with the explicit list of lemmas
that discharges its side conditions on lengths and offsets; written out at every use, each set
would hide the statement it serves.

Proven on the specification only; `Headline.BucketCodec` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.BucketCodecM
open Spec.ByteLayoutM Props.ByteLayoutM

/-! ## Rings -/

theorem ring_length (r : List Nat) : (ring r).length = 8 * r.length := by
  induction r with
  | nil => rfl
  | cons x r ih => simp only [ring, List.length_append, le_length, ih, List.length_cons]; omega

theorem ring_bytes (r : List Nat) : Bytes (ring r) := by
  induction r with
  | nil => exact Bytes_nil
  | cons x r ih => exact Bytes_append (le_bytes 8 x) ih

/-- The values read back from the bytes of a ring are the ring. -/
theorem chunks_ring (r : List Nat) (h : ∀ x ∈ r, x < 2 ^ 64) : chunks r.length (ring r) = r := by
  induction r with
  | nil => rfl
  | cons x r ih =>
    have hx : x < 256 ^ 8 := by rw [← p64]; exact h x (List.mem_cons_self ..)
    simp only [List.length_cons, chunks, ring]
    rw [List.take_left' (le_length 8 x), List.drop_left' (le_length 8 x), leValue_le 8 x hx,
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- `8 n` byte values are the bytes of the ring of the `n` values read from them. -/
theorem ring_chunks : ∀ (n : Nat) (b : List Nat), b.length = 8 * n → Bytes b → ring (chunks n b) = b
  | 0, b, hl, _ => by rw [List.eq_nil_of_length_eq_zero (by omega : b.length = 0)]; rfl
  | n + 1, b, hl, hb => by
    simp only [chunks, ring]
    have ht : (b.take 8).length = 8 := by rw [List.length_take]; omega
    have hbt : Bytes (b.take 8) := fun x hx => hb x (List.mem_of_mem_take hx)
    have hbd : Bytes (b.drop 8) := fun x hx => hb x (List.mem_of_mem_drop hx)
    have e1 : le 8 (leValue (b.take 8)) = b.take 8 := by
      have := le_leValue (b.take 8) hbt; rw [ht] at this; exact this
    rw [e1, ring_chunks n (b.drop 8) (by rw [List.length_drop]; omega) hbd, List.take_append_drop]

theorem chunks_length : ∀ (n : Nat) (b : List Nat), (chunks n b).length = n
  | 0, _ => rfl
  | n + 1, b => by simp only [chunks, List.length_cons, chunks_length n]

theorem chunks_lt : ∀ (n : Nat) (b : List Nat), Bytes b → ∀ x ∈ chunks n b, x < 2 ^ 64
  | 0, _, _, x, hx => by cases hx
  | n + 1, b, hb, x, hx => by
    simp only [chunks] at hx
    rcases List.mem_cons.mp hx with h | h
    · subst h
      have hbt : Bytes (b.take 8) := fun y hy => hb y (List.mem_of_mem_take hy)
      have h1 := leValue_lt (b.take 8) hbt
      have hl : (b.take 8).length ≤ 8 := by rw [List.length_take]; omega
      have h2 : 256 ^ (b.take 8).length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) hl
      rw [p64]; omega
    · exact chunks_lt n (b.drop 8) (fun y hy => hb y (List.mem_of_mem_drop hy)) x h

/-! ## Magic of a role -/

theorem magicOf_some {role : Nat} {mg : List Nat} (h : magicOf role = some mg) :
    mg.length = 8 ∧ Bytes mg ∧ (role = 1 ∨ role = 2) := by
  unfold magicOf at h
  split at h
  · cases h; exact ⟨rfl, by unfold Bytes TRADER_MAGIC; decide, Or.inl rfl⟩
  · cases h; exact ⟨rfl, by unfold Bytes CROSS_MAGIC; decide, Or.inr rfl⟩
  · cases h

/-! ## The layout, read with `bytes` and `byte` -/

/-- The lengths the layout relies on: an 8-byte magic, six 32-byte keys and two rings of 50. -/
def Lens (mg : List Nat) (s : Bucket) : Prop :=
  mg.length = 8 ∧ s.market.length = 32 ∧ s.descriptor.length = 32 ∧
  s.descriptorHash.length = 32 ∧ s.traderRoot.length = 32 ∧ s.feeIdentity.length = 32 ∧
  s.ownerRing.length = 50 ∧ s.feeRing.length = 50 ∧ s.lookupTable.length = 32

theorem shaped_lens {s : Bucket} {mg : List Nat} (hs : Shaped s) (hg : mg.length = 8) :
    Lens mg s := by
  obtain ⟨-, ⟨a1, -⟩, -, ⟨a2, -⟩, ⟨a3, -⟩, ⟨a4, -⟩, ⟨a5, -⟩, -, -, -, -, -, ⟨a6, -⟩, ⟨a7, -⟩, -, -,
    -, -, -, -, -, ⟨a8, -⟩⟩ := hs
  exact ⟨hg, a1, a2, a3, a4, a5, a6, a7, a8⟩

/-- The pieces of the layout, read with `bytes` and `byte`. -/
macro "bk_tac" : tactic => `(tactic| (
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := ‹Lens _ _›
  unfold layout
  simp (disch := simp only [List.cons_append, List.length_append, List.length_cons,
      List.length_nil, List.nil_append, List.reduceReplicate, Nat.lt_irrefl, Nat.reduceAdd,
      Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceLeDiff, Nat.reduceMul, Nat.zero_add,
      Nat.zero_lt_succ, Std.le_refl, le_length, ring_length, *])
    only [List.append_assoc, bytes_append_left,
    bytes_append_right, byte_append_left, byte_append_right, List.length_append, List.length_cons,
    List.length_nil, le_length, ring_length, List.length_replicate, bytes_self, Nat.reduceAdd,
    Nat.reduceSub, Nat.reduceMul, Nat.zero_add, *]))

section
variable (mg : List Nat) (role : Nat) (s : Bucket) (hL : Lens mg s)
include hL

/-- A layout has 1,136 bytes. -/
theorem layout_length : (layout mg role s).length = 1136 := by
  obtain ⟨hg, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hL
  unfold layout
  simp only [List.length_append, List.length_cons, List.length_nil, le_length, ring_length,
    List.length_replicate, hg, h1, h2, h3, h4, h5, h6, h7, h8]

theorem bk_magic : bytes (layout mg role s) 0 8 = mg := by
  unfold layout; simp only [List.append_assoc]; exact bytes_prefix _ _ _ hL.1
theorem bk_8 : byte (layout mg role s) 8 = 1 := by bk_tac; rfl
theorem bk_9 : byte (layout mg role s) 9 = role := by bk_tac; rfl
theorem bk_10 : byte (layout mg role s) 10 = s.bump := by bk_tac; rfl
theorem bk_z1 : bytes (layout mg role s) 11 16 = [0, 0, 0, 0, 0] := by bk_tac; rfl
theorem bk_market : bytes (layout mg role s) 16 48 = s.market := by bk_tac
theorem bk_inc : bytes (layout mg role s) 48 56 = le 8 s.incarnation := by bk_tac
theorem bk_desc : bytes (layout mg role s) 56 88 = s.descriptor := by bk_tac
theorem bk_hash : bytes (layout mg role s) 88 120 = s.descriptorHash := by bk_tac
theorem bk_root : bytes (layout mg role s) 120 152 = s.traderRoot := by bk_tac
theorem bk_feeid : bytes (layout mg role s) 152 184 = s.feeIdentity := by bk_tac
theorem bk_free : bytes (layout mg role s) 184 192 = le 8 s.free := by bk_tac
theorem bk_alloc : bytes (layout mg role s) 192 200 = le 8 s.allocated := by bk_tac
theorem bk_200 : byte (layout mg role s) 200 = s.openUnsettled := by bk_tac; rfl
theorem bk_z2 : bytes (layout mg role s) 201 208 = [0, 0, 0, 0, 0, 0, 0] := by bk_tac; rfl
theorem bk_omat : bytes (layout mg role s) 208 216 = le 8 s.ownerMature := by bk_tac
theorem bk_fmat : bytes (layout mg role s) 216 224 = le 8 s.feeMature := by bk_tac
theorem bk_oring : bytes (layout mg role s) 224 624 = ring s.ownerRing := by bk_tac
theorem bk_fring : bytes (layout mg role s) 624 1024 = ring s.feeRing := by bk_tac
theorem bk_1024 : byte (layout mg role s) 1024 = s.ownerCursor := by bk_tac; rfl
theorem bk_1025 : byte (layout mg role s) 1025 = s.feeCursor := by bk_tac; rfl
theorem bk_z3 : bytes (layout mg role s) 1026 1032 = [0, 0, 0, 0, 0, 0] := by bk_tac; rfl
theorem bk_opaid : bytes (layout mg role s) 1032 1040 = le 8 s.ownerPaidNonce := by bk_tac
theorem bk_fpaid : bytes (layout mg role s) 1040 1048 = le 8 s.feePaidNonce := by bk_tac
theorem bk_rev : bytes (layout mg role s) 1048 1056 = le 8 s.revision := by bk_tac
theorem bk_oslot : bytes (layout mg role s) 1056 1064 = le 8 s.ownerMaturitySlot := by bk_tac
theorem bk_fslot : bytes (layout mg role s) 1064 1072 = le 8 s.feeMaturitySlot := by bk_tac
theorem bk_lut : bytes (layout mg role s) 1072 1104 = s.lookupTable := by bk_tac
theorem bk_z4 : bytes (layout mg role s) 1104 1136 = List.replicate 32 0 := by bk_tac

end

/-- The fields read back from the layout of a bucket are the bucket. -/
theorem fields_layout (mg : List Nat) (role : Nat) (s : Bucket) (hs : Shaped s)
    (hg : mg.length = 8) : fields (layout mg role s) = s := by
  have hL := shaped_lens hs hg
  have k6 : s.ownerRing.length = 50 := hL.2.2.2.2.2.2.1
  have k7 : s.feeRing.length = 50 := hL.2.2.2.2.2.2.2.1
  obtain ⟨-, -, hinc, -, -, -, -, hfree, halloc, -, homat, hfmat, ⟨-, hr1⟩, ⟨-, hr2⟩, -, -, hop,
    hfp, hrev, hos, hfs, -⟩ := hs
  rw [p64] at hinc hfree halloc homat hfmat hop hfp hrev hos hfs
  have c1 := chunks_ring s.ownerRing hr1
  have c2 := chunks_ring s.feeRing hr2
  rw [k6] at c1
  rw [k7] at c2
  unfold fields
  rw [bk_10 mg role s hL, bk_market mg role s hL, bk_inc mg role s hL, bk_desc mg role s hL,
    bk_hash mg role s hL, bk_root mg role s hL, bk_feeid mg role s hL, bk_free mg role s hL,
    bk_alloc mg role s hL, bk_200 mg role s hL, bk_omat mg role s hL, bk_fmat mg role s hL,
    bk_oring mg role s hL, bk_fring mg role s hL, bk_1024 mg role s hL, bk_1025 mg role s hL,
    bk_opaid mg role s hL, bk_fpaid mg role s hL, bk_rev mg role s hL, bk_oslot mg role s hL,
    bk_fslot mg role s hL, bk_lut mg role s hL, c1, c2, leValue_le _ _ hinc, leValue_le _ _ hfree,
    leValue_le _ _ halloc, leValue_le _ _ homat, leValue_le _ _ hfmat, leValue_le _ _ hop,
    leValue_le _ _ hfp, leValue_le _ _ hrev, leValue_le _ _ hos, leValue_le _ _ hfs]

/-- The layout of a bucket that passes `Valid` passes the checks of `decode`. -/
theorem layoutOk_layout (mg : List Nat) (role : Nat) (s : Bucket) (hs : Shaped s) (hv : Valid s)
    (hg : mg.length = 8) : LayoutOk mg role (layout mg role s) := by
  have hL := shaped_lens hs hg
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hos, hfs, -⟩ := hs
  rw [p64] at hos hfs
  obtain ⟨hv1, hv2, hv3, hv4, hv5⟩ := hv
  refine ⟨layout_length mg role s hL, bk_magic mg role s hL, bk_8 mg role s hL,
    bk_9 mg role s hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [bk_z1 mg role s hL]; decide
  · rw [bk_z2 mg role s hL]; decide
  · rw [bk_z3 mg role s hL]; decide
  · rw [bk_z4 mg role s hL]; exact fun x hx => List.eq_of_mem_replicate hx
  · rw [bk_200 mg role s hL]; exact hv1
  · rw [bk_1024 mg role s hL]; exact hv2
  · rw [bk_1025 mg role s hL]; exact hv3
  · rw [bk_1024 mg role s hL, bk_oslot mg role s hL, leValue_le _ _ hos]; exact hv4
  · rw [bk_1025 mg role s hL, bk_fslot mg role s hL, leValue_le _ _ hfs]; exact hv5

theorem Bytes_append_iff (A B : List Nat) : Bytes (A ++ B) ↔ Bytes A ∧ Bytes B :=
  ⟨fun h => ⟨fun x hx => h x (List.mem_append_left _ hx),
      fun x hx => h x (List.mem_append_right _ hx)⟩,
    fun h => Bytes_append h.1 h.2⟩

/-- The bytes of a layout are byte values. -/
theorem layout_bytes (mg : List Nat) (role : Nat) (s : Bucket) (hs : Shaped s) (hgB : Bytes mg)
    (hr : role < 256) : Bytes (layout mg role s) := by
  obtain ⟨hb, ⟨-, k1⟩, -, ⟨-, k2⟩, ⟨-, k3⟩, ⟨-, k4⟩, ⟨-, k5⟩, -, -, ho, -, -,
      -, -, hc1, hc2, -, -, -,
    -, -, ⟨-, k6⟩⟩ := hs
  have hdr : Bytes [1, role, s.bump, 0, 0, 0, 0, 0] := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hopen : Bytes [s.openUnsettled, 0, 0, 0, 0, 0, 0, 0] := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hcur : Bytes [s.ownerCursor, s.feeCursor, 0, 0, 0, 0, 0, 0] := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hz : Bytes (List.replicate 32 0) := fun x hx => by rw [List.eq_of_mem_replicate hx]; decide
  unfold layout
  simp only [Bytes_append_iff]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgB, hdr⟩, k1⟩, le_bytes _ _⟩, k2⟩, k3⟩, k4⟩, k5⟩, le_bytes _ _⟩,
    le_bytes _ _⟩, hopen⟩, le_bytes _ _⟩, le_bytes _ _⟩, ring_bytes _⟩, ring_bytes _⟩, hcur⟩,
    le_bytes _ _⟩, le_bytes _ _⟩, le_bytes _ _⟩, le_bytes _ _⟩, le_bytes _ _⟩, k6⟩, hz⟩

/-- Bytes that pass the checks of `decode` are the layout of the fields read from them. -/
theorem layout_fields (mg : List Nat) (role : Nat) (b : List Nat) (hL : LayoutOk mg role b)
    (hb : Bytes b) : layout mg role (fields b) = b := by
  obtain ⟨hl, hmag, h8, h9, hz1, hz2, hz3, hz4, h200, -, -, -, -⟩ := hL
  have e : b = bytes b 0 1136 := by rw [← hl, bytes_all]
  have h816 : bytes b 8 16 = [1, role, byte b 10, 0, 0, 0, 0, 0] := by
    have s8 : bytes b 8 9 = [byte b 8] := bytes_single b 8 (by omega)
    have s9 : bytes b 9 10 = [byte b 9] := bytes_single b 9 (by omega)
    have s10 : bytes b 10 11 = [byte b 10] := bytes_single b 10 (by omega)
    have z5 : (bytes b 11 16).length = 5 := by have := bytes_length b 11 16 (by omega); omega
    rw [← bytes_append_bytes b 8 9 16 (by decide) (by decide),
      ← bytes_append_bytes b 9 10 16 (by decide) (by decide),
      ← bytes_append_bytes b 10 11 16 (by decide) (by decide), s8, s9, s10, h8, h9,
      eq_zeros (bytes b 11 16) 5 z5 hz1]
    all_goals rfl
  have h200208 : bytes b 200 208 = [byte b 200, 0, 0, 0, 0, 0, 0, 0] := by
    have s200 : bytes b 200 201 = [byte b 200] := bytes_single b 200 (by omega)
    have z7 : (bytes b 201 208).length = 7 := by have := bytes_length b 201 208 (by omega); omega
    rw [← bytes_append_bytes b 200 201 208 (by decide) (by decide), s200,
      eq_zeros (bytes b 201 208) 7 z7 hz2]
    rfl
  have hcur : bytes b 1024 1032 = [byte b 1024, byte b 1025, 0, 0, 0, 0, 0, 0] := by
    have s1 : bytes b 1024 1025 = [byte b 1024] := bytes_single b 1024 (by omega)
    have s2 : bytes b 1025 1026 = [byte b 1025] := bytes_single b 1025 (by omega)
    have z6 : (bytes b 1026 1032).length = 6 :=
        by have := bytes_length b 1026 1032 (by omega); omega
    rw [← bytes_append_bytes b 1024 1025 1032 (by decide) (by decide),
      ← bytes_append_bytes b 1025 1026 1032 (by decide) (by decide), s1, s2,
      eq_zeros (bytes b 1026 1032) 6 z6 hz3]
    rfl
  have htail : bytes b 1104 1136 = List.replicate 32 0 :=
    eq_zeros _ 32 (by have := bytes_length b 1104 1136 (by omega); omega) hz4
  have r1 : ring (chunks 50 (bytes b 224 624)) = bytes b 224 624 :=
    ring_chunks 50 _ (by rw [bytes_length b 224 624 (by omega)]) (bytes_bytes b 224 624 hb)
  have r2 : ring (chunks 50 (bytes b 624 1024)) = bytes b 624 1024 :=
    ring_chunks 50 _ (by rw [bytes_length b 624 1024 (by omega)]) (bytes_bytes b 624 1024 hb)
  refine Eq.trans ?_ e.symm
  rw [← bytes_append_bytes b 0 8 1136 (by decide) (by decide),
      ← bytes_append_bytes b 8 16 1136 (by decide) (by decide),
      ← bytes_append_bytes b 16 48 1136 (by decide) (by decide),
      ← bytes_append_bytes b 48 56 1136 (by decide) (by decide),
      ← bytes_append_bytes b 56 88 1136 (by decide) (by decide),
      ← bytes_append_bytes b 88 120 1136 (by decide) (by decide),
      ← bytes_append_bytes b 120 152 1136 (by decide) (by decide),
      ← bytes_append_bytes b 152 184 1136 (by decide) (by decide),
      ← bytes_append_bytes b 184 192 1136 (by decide) (by decide),
      ← bytes_append_bytes b 192 200 1136 (by decide) (by decide),
      ← bytes_append_bytes b 200 208 1136 (by decide) (by decide),
      ← bytes_append_bytes b 208 216 1136 (by decide) (by decide),
      ← bytes_append_bytes b 216 224 1136 (by decide) (by decide),
      ← bytes_append_bytes b 224 624 1136 (by decide) (by decide),
      ← bytes_append_bytes b 624 1024 1136 (by decide) (by decide),
      ← bytes_append_bytes b 1024 1032 1136 (by decide) (by decide),
      ← bytes_append_bytes b 1032 1040 1136 (by decide) (by decide),
      ← bytes_append_bytes b 1040 1048 1136 (by decide) (by decide),
      ← bytes_append_bytes b 1048 1056 1136 (by decide) (by decide),
      ← bytes_append_bytes b 1056 1064 1136 (by decide) (by decide),
      ← bytes_append_bytes b 1064 1072 1136 (by decide) (by decide),
      ← bytes_append_bytes b 1072 1104 1136 (by decide) (by decide)]
  rw [hmag, h816, h200208, hcur, htail]
  unfold layout fields
  simp only [r1, r2, le_leValue_bytes b 48 56 8 (by omega) rfl hb,
      le_leValue_bytes b 184 192 8 (by omega) rfl hb,
      le_leValue_bytes b 192 200 8 (by omega) rfl hb,
      le_leValue_bytes b 208 216 8 (by omega) rfl hb,
      le_leValue_bytes b 216 224 8 (by omega) rfl hb,
      le_leValue_bytes b 1032 1040 8 (by omega) rfl hb,
      le_leValue_bytes b 1040 1048 8 (by omega) rfl hb,
      le_leValue_bytes b 1048 1056 8 (by omega) rfl hb,
      le_leValue_bytes b 1056 1064 8 (by omega) rfl hb,
      le_leValue_bytes b 1064 1072 8 (by omega) rfl hb, List.append_assoc]
  all_goals rfl

/-- The fields read from bytes that pass the checks of `decode` are a bucket that passes
    `Valid`. -/
theorem fields_valid (mg : List Nat) (role : Nat) (b : List Nat) (hL : LayoutOk mg role b) :
    Valid (fields b) := by
  obtain ⟨-, -, -, -, -, -, -, -, h200, h1, h2, h3, h4⟩ := hL
  exact ⟨h200, h1, h2, h3, h4⟩

/-- The fields read from bytes that pass the checks of `decode` are a bucket. -/
theorem fields_shaped (mg : List Nat) (role : Nat) (b : List Nat) (hL : LayoutOk mg role b)
    (hb : Bytes b) : Shaped (fields b) := by
  obtain ⟨hl, -⟩ := hL
  have kb : ∀ i j, j ≤ 1136 → j - i = 32 → Key (bytes b i j) := fun i j h1 h2 =>
    ⟨by rw [bytes_length b i j (by omega)]; omega, bytes_bytes b i j hb⟩
  have vb : ∀ i j, j ≤ 1136 → j - i = 8 → leValue (bytes b i j) < 2 ^ 64 := fun i j h1 h2 => by
    rw [p64]; exact leValue_bytes_lt b i j 8 (by omega) h2 hb
  have rb : ∀ i j, Ring (chunks 50 (bytes b i j)) := fun i j =>
    ⟨chunks_length 50 _, chunks_lt 50 _ (bytes_bytes b i j hb)⟩
  exact ⟨byte_lt b 10 hb, kb 16 48 (by omega) rfl, vb 48 56 (by omega) rfl, kb 56 88 (by omega) rfl,
    kb 88 120 (by omega) rfl, kb 120 152 (by omega) rfl, kb 152 184 (by omega) rfl,
    vb 184 192 (by omega) rfl, vb 192 200 (by omega) rfl, byte_lt b 200 hb,
    vb 208 216 (by omega) rfl, vb 216 224 (by omega) rfl, rb 224 624, rb 624 1024,
    byte_lt b 1024 hb, byte_lt b 1025 hb, vb 1032 1040 (by omega) rfl, vb 1040 1048 (by omega) rfl,
    vb 1048 1056 (by omega) rfl, vb 1056 1064 (by omega) rfl, vb 1064 1072 (by omega) rfl,
    kb 1072 1104 (by omega) rfl⟩

/-! ## What `decode` and `encode` return -/

/-- What `decode` returns: on a role 1 or 2 and bytes that pass `LayoutOk` for its magic, the
    fields; on anything else, `InvalidAccountData`. -/
theorem decode_ok_iff (role : Nat) (b : List Nat) (s : Bucket) :
    decode role b = .ok s ↔ ∃ mg, magicOf role = some mg ∧ LayoutOk mg role b ∧ s = fields b := by
  unfold decode
  constructor
  · intro h
    split at h
    · rename_i mg hm
      split at h
      · rename_i hL; cases h; exact ⟨mg, hm, hL, rfl⟩
      · cases h
    · cases h
  · rintro ⟨mg, hm, hL, rfl⟩
    rw [hm]
    simp only [if_pos hL]

/-- Every refusal of `decode` is `InvalidAccountData`. -/
theorem decode_error (role : Nat) (b : List Nat) (c : Nat) (h : decode role b = .error c) :
    c = IAD := by
  unfold decode at h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h; rfl

/-- `encode` returns bytes exactly on a bucket that passes `Valid` and a role 1 or 2, and they are
    the layout with the magic of the role. -/
theorem encode_ok_iff (role : Nat) (s : Bucket) (b : List Nat) :
    encode role s = .ok b ↔ Valid s ∧ ∃ mg, magicOf role = some mg ∧ b = layout mg role s := by
  unfold encode
  constructor
  · intro h
    split at h
    · rename_i hv
      split at h
      · rename_i mg hm; cases h; exact ⟨hv, mg, hm, rfl⟩
      · cases h
    · cases h
  · rintro ⟨hv, mg, hm, rfl⟩
    rw [if_pos hv, hm]

/-- Every refusal of `encode` is `InvalidAccountData`. -/
theorem encode_error (role : Nat) (s : Bucket) (c : Nat) (h : encode role s = .error c) :
    c = IAD := by
  unfold encode at h
  split at h
  · split at h
    · cases h
    · cases h; rfl
  · cases h; rfl

/-- Round trip: a bucket that `encode` accepts is decoded back from its bytes. -/
theorem decode_encode (role : Nat) (s : Bucket) (hs : Shaped s) (b : List Nat)
    (h : encode role s = .ok b) : decode role b = .ok s := by
  obtain ⟨hv, mg, hm, rfl⟩ := (encode_ok_iff role s b).mp h
  obtain ⟨hg, -, -⟩ := magicOf_some hm
  exact (decode_ok_iff _ _ _).mpr ⟨mg, hm, layoutOk_layout mg role s hs hv hg,
    (fields_layout mg role s hs hg).symm⟩

/-- Round trip the other way: bytes that `decode` accepts are the bytes `encode` writes for the
    decoded bucket with the same role. Every byte of the account is read or checked. -/
theorem encode_decode (role : Nat) (b : List Nat) (hb : Bytes b) (s : Bucket)
    (h : decode role b = .ok s) : encode role s = .ok b := by
  obtain ⟨mg, hm, hL, rfl⟩ := (decode_ok_iff role b s).mp h
  exact (encode_ok_iff _ _ _).mpr ⟨fields_valid mg role b hL, mg, hm,
    (layout_fields mg role b hL hb).symm⟩

/-- A bucket that `decode` returns has the values an `OwnerBucketTraderVNext` can hold and passes
    `Valid`. -/
theorem decode_shaped (role : Nat) (b : List Nat) (hb : Bytes b) (s : Bucket)
    (h : decode role b = .ok s) : Shaped s ∧ Valid s := by
  obtain ⟨mg, -, hL, rfl⟩ := (decode_ok_iff role b s).mp h
  exact ⟨fields_shaped mg role b hL hb, fields_valid mg role b hL⟩

/-! ## Fields written in place -/

macro "bk_write_tac" : tactic => `(tactic| (
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := ‹Lens _ _›
  unfold layout
  simp (disch := simp only [List.length_cons, List.length_nil, Nat.le_zero_eq, Nat.reduceAdd,
      Nat.reduceLeDiff, Nat.reduceMul, Nat.zero_add, Std.le_refl, le_length, reduceCtorEq,
      ring_length, *])
    only [List.append_assoc, write_append_right,
    write_append_left, write_head, List.length_append, List.length_cons, List.length_nil,
    le_length, ring_length, List.length_replicate, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
    Nat.zero_add, *]))

section
variable (mg : List Nat) (role : Nat) (s : Bucket) (hL : Lens mg s)
include hL

/-- Bytes 1048..1056 hold the bucket revision: writing the 8 little-endian bytes of `v` there gives
    the layout of the same bucket at revision `v`, every other field unchanged. -/
theorem write_revision (v : Nat) :
    write (layout mg role s) 1048 (le 8 v) = layout mg role { s with revision := v } := by
  bk_write_tac; rfl

/-- Bytes 184..192 hold the free atoms: writing the 8 little-endian bytes of `v` there gives the
    layout of the same bucket with `v` free atoms. -/
theorem write_free (v : Nat) :
    write (layout mg role s) 184 (le 8 v) = layout mg role { s with free := v } := by
  bk_write_tac; rfl

/-- Bytes 192..200 hold the allocated atoms: writing the 8 little-endian bytes of `v` there gives
    the layout of the same bucket with `v` allocated atoms. -/
theorem write_allocated (v : Nat) :
    write (layout mg role s) 192 (le 8 v) = layout mg role { s with allocated := v } := by
  bk_write_tac; rfl

end

end RealSpec.BucketCodecM
