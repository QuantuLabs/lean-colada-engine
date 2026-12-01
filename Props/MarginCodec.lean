/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.MarginCodecM
public import Props.ByteLayoutM

/-!
# Properties of the hand specification of the margin codec

Properties of the hand specification of the margin codec (`Spec/MarginCodecM.lean`, program
candidate edba36ea), without extracted code: the fields read back from the layout, both round
trips, what `decode` accepts and refuses, what `validate` requires, and the bytes of the fields
that handlers write in place (status at 9, recognized atoms at 176..184, revision at 184..192).

Rust source: `state/accounts.rs` under `programs/engine/src` at commit edba36ea, as
`Spec.MarginCodecM` gives it.

The tactic macros `lay_tac` (25 uses) and `write_tac` (3 uses) hold the `simp` sets that split the
layout into its pieces, for reads and for writes in place; written out at every use, each set would
hide the statement it serves.

Proven on the specification only; `Headline.MarginCodec` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.MarginCodecM
open Spec.ByteLayoutM Props.ByteLayoutM

theorem MAGIC_length : MAGIC.length = 8 := rfl

theorem MAGIC_bytes : Bytes MAGIC := by unfold Bytes MAGIC; decide

/-- The pieces of the layout, read with `bytes` and `byte`. -/
macro "lay_tac" : tactic => `(tactic| (
  unfold layout
  simp (disch := simp [MAGIC, *]) only [List.append_assoc, bytes_append_left,
    bytes_append_right, byte_append_left, byte_append_right, List.length_append, List.length_cons,
    List.length_nil, le_length, bytes_self, MAGIC_length, Nat.reduceAdd, Nat.reduceSub,
    Nat.zero_add, *]))

section
variable (s : Margin) (hm : s.market.length = 32) (hd : s.descriptor.length = 32)
  (hh : s.descriptorHash.length = 32) (hv : s.vault.length = 32)
include hm hd hh hv

/-- A layout has 256 bytes. -/
theorem layout_length : (layout s).length = 256 := by
  unfold layout
  simp only [List.length_append, List.length_cons, List.length_nil, le_length, hm, hd, hh, hv,
    MAGIC_length]

set_option linter.unusedSectionVars false in
theorem lay_magic : bytes (layout s) 0 8 = MAGIC := by
  unfold layout; simp only [List.append_assoc]; exact bytes_prefix _ _ _ MAGIC_length
set_option linter.unusedSectionVars false in
theorem lay_8 : byte (layout s) 8 = 1 := by lay_tac; rfl
set_option linter.unusedSectionVars false in
theorem lay_9 : byte (layout s) 9 = s.status := by lay_tac; rfl
set_option linter.unusedSectionVars false in
theorem lay_10 : byte (layout s) 10 = s.bump := by lay_tac; rfl
set_option linter.unusedSectionVars false in
theorem lay_zero : bytes (layout s) 11 16 = [0, 0, 0, 0, 0] := by lay_tac; rfl
theorem lay_flag : byte (layout s) 240 = if s.incidentActive then 1 else 0 := by lay_tac; rfl
theorem lay_255 : byte (layout s) 255 = 0 := by lay_tac; rfl

set_option linter.unusedSectionVars false in
theorem lay_market : bytes (layout s) 16 48 = s.market := by lay_tac
set_option linter.unusedSectionVars false in
theorem lay_incarnation : bytes (layout s) 48 56 = le 8 s.incarnation := by lay_tac
set_option linter.unusedSectionVars false in
theorem lay_descriptor : bytes (layout s) 56 88 = s.descriptor := by lay_tac
set_option linter.unusedSectionVars false in
theorem lay_hash : bytes (layout s) 88 120 = s.descriptorHash := by lay_tac
theorem lay_vault : bytes (layout s) 120 152 = s.vault := by lay_tac
theorem lay_seed : bytes (layout s) 152 160 = le 8 s.seed := by lay_tac
theorem lay_backing : bytes (layout s) 160 168 = le 8 s.backing := by lay_tac
theorem lay_claims : bytes (layout s) 168 176 = le 8 s.claimsPayable := by lay_tac
theorem lay_recognized : bytes (layout s) 176 184 = le 8 s.recognized := by lay_tac
theorem lay_revision : bytes (layout s) 184 192 = le 8 s.revision := by lay_tac
theorem lay_allocated : bytes (layout s) 192 200 = le 8 s.allocatedUser := by lay_tac
theorem lay_baddebt : bytes (layout s) 200 208 = le 8 s.badDebt := by lay_tac
theorem lay_fslot : bytes (layout s) 208 216 = le 8 s.firstSeededSlot := by lay_tac
theorem lay_fts : bytes (layout s) 216 224 = le 8 (i64Bits s.firstSeededTs) := by lay_tac
theorem lay_islot : bytes (layout s) 224 232 = le 8 s.incidentSlot := by lay_tac
theorem lay_its : bytes (layout s) 232 240 = le 8 (i64Bits s.incidentTs) := by lay_tac
theorem lay_fee : bytes (layout s) 241 243 = le 2 s.creatorFeeBps := by lay_tac
theorem lay_pending : bytes (layout s) 243 251 = le 8 s.pendingReward := by lay_tac
theorem lay_epoch : bytes (layout s) 251 255 = le 4 s.rewardEpoch := by lay_tac

end

theorem shaped_keys {s : Margin} (hs : Shaped s) : s.market.length = 32 ∧ s.descriptor.length = 32 ∧
    s.descriptorHash.length = 32 ∧ s.vault.length = 32 := by
  obtain ⟨_, _, ⟨hm, _⟩, _, ⟨hd, _⟩, ⟨hh, _⟩, ⟨hv, _⟩, _⟩ := hs
  exact ⟨hm, hd, hh, hv⟩

/-- The fields read back from the layout of a margin are the margin. -/
theorem fields_layout (s : Margin) (hs : Shaped s) : fields (layout s) = s := by
  obtain ⟨hk1, hk2, hk3, hk4⟩ := shaped_keys hs
  obtain ⟨h1, h2, -, h4, -, -, -, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23⟩ := hs
  rw [p64] at h4 h8 h9 h10 h11 h12 h13 h14 h15 h18 h22
  rw [p16] at h21
  rw [p32] at h23
  unfold fields
  rw [lay_9 s hk1 hk2 hk3 hk4, lay_10 s hk1 hk2 hk3 hk4, lay_market s hk1 hk2 hk3 hk4,
      lay_incarnation s hk1 hk2 hk3 hk4, lay_descriptor s hk1 hk2 hk3 hk4,
      lay_hash s hk1 hk2 hk3 hk4, lay_vault s hk1 hk2 hk3 hk4, lay_seed s hk1 hk2 hk3 hk4,
      lay_backing s hk1 hk2 hk3 hk4, lay_claims s hk1 hk2 hk3 hk4, lay_recognized s hk1 hk2 hk3 hk4,
      lay_revision s hk1 hk2 hk3 hk4, lay_allocated s hk1 hk2 hk3 hk4,
      lay_baddebt s hk1 hk2 hk3 hk4, lay_fslot s hk1 hk2 hk3 hk4, lay_fts s hk1 hk2 hk3 hk4,
      lay_islot s hk1 hk2 hk3 hk4, lay_its s hk1 hk2 hk3 hk4, lay_fee s hk1 hk2 hk3 hk4,
      lay_pending s hk1 hk2 hk3 hk4, lay_epoch s hk1 hk2 hk3 hk4, lay_flag s hk1 hk2 hk3 hk4]
  have g1 : i64Bits s.firstSeededTs < 256 ^ 8 := by rw [← p64]; exact i64Bits_lt _
  have g2 : i64Bits s.incidentTs < 256 ^ 8 := by rw [← p64]; exact i64Bits_lt _
  rw [leValue_le _ _ h4, leValue_le _ _ h8, leValue_le _ _ h9, leValue_le _ _ h10,
    leValue_le _ _ h11, leValue_le _ _ h12, leValue_le _ _ h13, leValue_le _ _ h14,
    leValue_le _ _ h15, leValue_le _ _ g1, i64Of_bits _ h16 h17,
    leValue_le _ _ h18, leValue_le _ _ g2, i64Of_bits _ h19 h20,
    leValue_le _ _ h21, leValue_le _ _ h22, leValue_le _ _ h23]
  cases s with
  | mk st bu ma inc de dh va se ba cl re rv al bd fs ft is it ia fe pe ep =>
    cases ia <;> rfl

/-- The layout of a margin passes the checks of `decode`. -/
theorem layoutOk_layout (s : Margin) (hs : Shaped s) : LayoutOk (layout s) := by
  obtain ⟨hk1, hk2, hk3, hk4⟩ := shaped_keys hs
  refine ⟨layout_length s hk1 hk2 hk3 hk4, lay_magic s hk1 hk2 hk3 hk4, lay_8 s hk1 hk2 hk3 hk4, ?_,
    lay_255 s hk1 hk2 hk3 hk4, ?_, ?_⟩
  · rw [lay_zero s hk1 hk2 hk3 hk4]; decide
  · rw [lay_flag s hk1 hk2 hk3 hk4]; split <;> decide
  · rw [lay_9 s hk1 hk2 hk3 hk4]; exact hs.1

/-- The bytes of a layout are byte values. -/
theorem layout_bytes (s : Margin) (hs : Shaped s) : Bytes (layout s) := by
  obtain ⟨h1, h2, ⟨-, hm⟩, -, ⟨-, hd⟩, ⟨-, hh⟩, ⟨-, hv⟩, -⟩ := hs
  have hdr : Bytes [1, s.status, s.bump, 0, 0, 0, 0, 0] :=
    Bytes_cons (by decide) (Bytes_cons (by omega) (Bytes_cons (by omega) (Bytes_cons (by decide)
      (Bytes_cons (by decide) (Bytes_cons (by decide) (Bytes_cons (by decide)
      (Bytes_cons (by decide) Bytes_nil)))))))
  have hf : Bytes [if s.incidentActive then 1 else 0] :=
    Bytes_cons (by split <;> decide) Bytes_nil
  have hz : Bytes [0] := Bytes_cons (by decide) Bytes_nil
  unfold layout
  exact Bytes_append (Bytes_append (Bytes_append
      (Bytes_append (Bytes_append (Bytes_append
      (Bytes_append (Bytes_append (Bytes_append
      (Bytes_append (Bytes_append (Bytes_append
      (Bytes_append (Bytes_append (Bytes_append
      (Bytes_append (Bytes_append (Bytes_append
      (Bytes_append (Bytes_append (Bytes_append (Bytes_append MAGIC_bytes (hdr)) (hm))
      (le_bytes _ _)) (hd)) (hh)) (hv)) (le_bytes _ _)) (le_bytes _ _)) (le_bytes _ _))
      (le_bytes _ _)) (le_bytes _ _)) (le_bytes _ _)) (le_bytes _ _)) (le_bytes _ _))
      (le_bytes _ _)) (le_bytes _ _)) (le_bytes _ _)) (hf)) (le_bytes _ _))
      (le_bytes _ _)) (le_bytes _ _)) (hz)

theorem flag_eq (x : Nat) (h : x ≤ 1) : (if decide (x = 1) = true then 1 else 0) = x := by
  by_cases hx : x = 1 <;> simp [hx] <;> omega

/-- Bytes that pass the checks of `decode` are the layout of the fields read from them. -/
theorem layout_fields (b : List Nat) (hL : LayoutOk b) (hb : Bytes b) : layout (fields b) = b := by
  obtain ⟨hl, hmag, h8, hz, h255, h240, h9⟩ := hL
  have e : b = bytes b 0 256 := by rw [← hl, bytes_all]
  have h816 : bytes b 8 16 = [1, byte b 9, byte b 10, 0, 0, 0, 0, 0] := by
    have s8 : bytes b 8 9 = [byte b 8] := bytes_single b 8 (by omega)
    have s9 : bytes b 9 10 = [byte b 9] := bytes_single b 9 (by omega)
    have s10 : bytes b 10 11 = [byte b 10] := bytes_single b 10 (by omega)
    have z5 : (bytes b 11 16).length = 5 := by have := bytes_length b 11 16 (by omega); omega
    rw [← bytes_append_bytes b 8 9 16 (by decide) (by decide),
      ← bytes_append_bytes b 9 10 16 (by decide) (by decide),
      ← bytes_append_bytes b 10 11 16 (by decide) (by decide), s8, s9, s10, h8,
      eq_zeros (bytes b 11 16) 5 z5 hz]
    all_goals rfl
  have s240 : bytes b 240 241 = [byte b 240] := bytes_single b 240 (by omega)
  have s255 : bytes b 255 256 = [byte b 255] := bytes_single b 255 (by omega)
  refine Eq.trans ?_ e.symm
  rw [← bytes_append_bytes b 0 8 256 (by decide) (by decide),
      ← bytes_append_bytes b 8 16 256 (by decide) (by decide),
      ← bytes_append_bytes b 16 48 256 (by decide) (by decide),
      ← bytes_append_bytes b 48 56 256 (by decide) (by decide),
      ← bytes_append_bytes b 56 88 256 (by decide) (by decide),
      ← bytes_append_bytes b 88 120 256 (by decide) (by decide),
      ← bytes_append_bytes b 120 152 256 (by decide) (by decide),
      ← bytes_append_bytes b 152 160 256 (by decide) (by decide),
      ← bytes_append_bytes b 160 168 256 (by decide) (by decide),
      ← bytes_append_bytes b 168 176 256 (by decide) (by decide),
      ← bytes_append_bytes b 176 184 256 (by decide) (by decide),
      ← bytes_append_bytes b 184 192 256 (by decide) (by decide),
      ← bytes_append_bytes b 192 200 256 (by decide) (by decide),
      ← bytes_append_bytes b 200 208 256 (by decide) (by decide),
      ← bytes_append_bytes b 208 216 256 (by decide) (by decide),
      ← bytes_append_bytes b 216 224 256 (by decide) (by decide),
      ← bytes_append_bytes b 224 232 256 (by decide) (by decide),
      ← bytes_append_bytes b 232 240 256 (by decide) (by decide),
      ← bytes_append_bytes b 240 241 256 (by decide) (by decide),
      ← bytes_append_bytes b 241 243 256 (by decide) (by decide),
      ← bytes_append_bytes b 243 251 256 (by decide) (by decide),
      ← bytes_append_bytes b 251 255 256 (by decide) (by decide)]
  rw [hmag, h816, s240, s255, h255]
  unfold layout fields
  have t1 : i64Bits (i64Of (leValue (bytes b 216 224))) = leValue (bytes b 216 224) :=
    i64Bits_of _ (by rw [p64]; exact leValue_bytes_lt b 216 224 8 (by omega) rfl hb)
  have t2 : i64Bits (i64Of (leValue (bytes b 232 240))) = leValue (bytes b 232 240) :=
    i64Bits_of _ (by rw [p64]; exact leValue_bytes_lt b 232 240 8 (by omega) rfl hb)
  simp only [t1, t2, flag_eq _ h240, le_leValue_bytes b 48 56 8 (by omega) rfl hb,
      le_leValue_bytes b 152 160 8 (by omega) rfl hb,
      le_leValue_bytes b 160 168 8 (by omega) rfl hb,
      le_leValue_bytes b 168 176 8 (by omega) rfl hb,
      le_leValue_bytes b 176 184 8 (by omega) rfl hb,
      le_leValue_bytes b 184 192 8 (by omega) rfl hb,
      le_leValue_bytes b 192 200 8 (by omega) rfl hb,
      le_leValue_bytes b 200 208 8 (by omega) rfl hb,
      le_leValue_bytes b 208 216 8 (by omega) rfl hb,
      le_leValue_bytes b 224 232 8 (by omega) rfl hb,
      le_leValue_bytes b 241 243 2 (by omega) rfl hb,
      le_leValue_bytes b 243 251 8 (by omega) rfl hb,
      le_leValue_bytes b 251 255 4 (by omega) rfl hb,
      le_leValue_bytes b 216 224 8 (by omega) rfl hb,
      le_leValue_bytes b 232 240 8 (by omega) rfl hb, List.append_assoc]
  all_goals rfl

/-- The fields read from bytes that pass the checks of `decode` are a margin. -/
theorem fields_shaped (b : List Nat) (hL : LayoutOk b) (hb : Bytes b) : Shaped (fields b) := by
  obtain ⟨hl, hmag, h8, hz, h255, h240, h9⟩ := hL
  have kb : ∀ i j, j ≤ 256 → j - i = 32 → Key (bytes b i j) := fun i j h1 h2 =>
    ⟨by rw [bytes_length b i j (by omega)]; omega, bytes_bytes b i j hb⟩
  have u8 : ∀ i j, j ≤ 256 → j - i = 8 → leValue (bytes b i j) < 2 ^ 64 := fun i j h1 h2 => by
    rw [p64]; exact leValue_bytes_lt b i j 8 (by omega) h2 hb
  refine ⟨h9, byte_lt b 10 hb, kb 16 48 (by decide) rfl, u8 48 56 (by decide) rfl,
    kb 56 88 (by decide) rfl, kb 88 120 (by decide) rfl, kb 120 152 (by decide) rfl,
    u8 152 160 (by decide) rfl, u8 160 168 (by decide) rfl, u8 168 176 (by decide) rfl,
    u8 176 184 (by decide) rfl, u8 184 192 (by decide) rfl, u8 192 200 (by decide) rfl,
    u8 200 208 (by decide) rfl, u8 208 216 (by decide) rfl,
    (i64Of_lt _ (u8 216 224 (by decide) rfl)).1, (i64Of_lt _ (u8 216 224 (by decide) rfl)).2,
    u8 224 232 (by decide) rfl, (i64Of_lt _ (u8 232 240 (by decide) rfl)).1,
    (i64Of_lt _ (u8 232 240 (by decide) rfl)).2, ?_, u8 243 251 (by decide) rfl, ?_⟩
  · show leValue (bytes b 241 243) < 2 ^ 16
    rw [p16]; exact leValue_bytes_lt b 241 243 2 (by omega) rfl hb
  · show leValue (bytes b 251 255) < 2 ^ 32
    rw [p32]; exact leValue_bytes_lt b 251 255 4 (by omega) rfl hb

/-! ## The round trips -/

/-- What `decode` returns: on bytes that pass `LayoutOk` and whose fields pass `validate`, the
    fields; on bytes that fail `LayoutOk`, `InvalidAccountData`; otherwise the refusal of
    `validate`. -/
theorem decode_ok_iff (b : List Nat) (s : Margin) :
    decode b = .ok s ↔ LayoutOk b ∧ validate (fields b) = .ok () ∧ s = fields b := by
  unfold decode
  constructor
  · intro h
    split at h
    · rename_i hL
      split at h
      · rename_i hv; cases h; exact ⟨hL, hv, rfl⟩
      · cases h
    · cases h
  · rintro ⟨hL, hv, rfl⟩
    rw [if_pos hL, hv]

theorem decode_refuses_layout (b : List Nat) (h : ¬ LayoutOk b) : decode b = .error IAD := by
  unfold decode; rw [if_neg h]

theorem decode_refuses_validate (b : List Nat) (h : LayoutOk b) (c : Nat)
    (hv : validate (fields b) = .error c) : decode b = .error c := by
  unfold decode; rw [if_pos h, hv]

/-- Round trip the other way: bytes that `decode` accepts are the bytes `encode` writes for the
    decoded margin. Every byte of the account is read or checked: none is ignored. -/
theorem encode_decode (b : List Nat) (hb : Bytes b) (s : Margin) (h : decode b = .ok s) :
    encode s = .ok b := by
  obtain ⟨hL, hv, rfl⟩ := (decode_ok_iff b s).mp h
  unfold encode
  rw [hv, layout_fields b hL hb]

/-- A margin that `decode` returns has the values a `MarketMarginVNext` can hold. -/
theorem decode_shaped (b : List Nat) (hb : Bytes b) (s : Margin) (h : decode b = .ok s) :
    Shaped s := by
  obtain ⟨hL, -, rfl⟩ := (decode_ok_iff b s).mp h
  exact fields_shaped b hL hb

/-! ## What `validate` and `encode` accept -/

theorem freeUserAtoms_ok (s : Margin) (v f : Nat) (h : freeUserAtoms s v = .ok f) :
    s.recognized ≤ v ∧ nonfree s < 2 ^ 64 ∧ nonfree s ≤ s.recognized ∧
      f + nonfree s = s.recognized := by
  unfold freeUserAtoms at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; omega

/-- What a margin that `validate` accepts satisfies: a creator fee share of at most 2,500 bps; a
    pending settler reward at most the claims payable; when `Closed`, no seed, backing, allocated
    user atoms, claims payable or recognized atoms; the first-seeded pair both set or both unset;
    the incident pair set exactly when the incident is active (both unset otherwise); and the
    seed, allocated user atoms, backing and claims payable add up to at most the recognized
    atoms (and below `2^64`). -/
theorem validate_ok (s : Margin) (h : validate s = .ok ()) :
    s.creatorFeeBps ≤ 2500 ∧ s.pendingReward ≤ s.claimsPayable ∧
    (s.status = 7 → s.seed = 0 ∧ s.backing = 0 ∧ s.allocatedUser = 0 ∧ s.claimsPayable = 0 ∧
      s.recognized = 0) ∧
    (pairSet s.firstSeededSlot s.firstSeededTs || pairUnset s.firstSeededSlot s.firstSeededTs) ∧
    (s.incidentActive → pairSet s.incidentSlot s.incidentTs) ∧
    (!s.incidentActive → pairUnset s.incidentSlot s.incidentTs) ∧
    nonfree s < 2 ^ 64 ∧ nonfree s ≤ s.recognized := by
  unfold validate at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i h3
        split at h
        · rename_i f hf
          obtain ⟨-, hn, hr, -⟩ := freeUserAtoms_ok s s.recognized f hf
          refine ⟨by omega, by omega, fun h7 => by omega, ?_, ?_, ?_, hn, hr⟩
          · revert h3; cases pairSet s.firstSeededSlot s.firstSeededTs <;>
              cases pairUnset s.firstSeededSlot s.firstSeededTs <;> simp
          · revert h3; cases s.incidentActive <;> cases pairSet s.incidentSlot s.incidentTs <;>
              cases pairUnset s.incidentSlot s.incidentTs <;> simp
          · revert h3; cases s.incidentActive <;> cases pairSet s.incidentSlot s.incidentTs <;>
              cases pairUnset s.incidentSlot s.incidentTs <;> simp
        · cases h

/-- `encode` returns bytes exactly on a margin that `validate` accepts, and they are its layout. -/
theorem encode_ok_iff (s : Margin) (b : List Nat) :
    encode s = .ok b ↔ validate s = .ok () ∧ b = layout s := by
  unfold encode
  constructor
  · intro h
    split at h
    · rename_i hv; exact ⟨hv, (Except.ok.inj h).symm⟩
    · cases h
  · rintro ⟨hv, rfl⟩
    rw [hv]

/-- Round trip: a margin that `encode` accepts is decoded back from its bytes. -/
theorem decode_encode (s : Margin) (hs : Shaped s) (b : List Nat) (h : encode s = .ok b) :
    decode b = .ok s := by
  obtain ⟨hv, rfl⟩ := (encode_ok_iff s b).mp h
  unfold decode
  rw [if_pos (layoutOk_layout s hs), fields_layout s hs, hv]

/-- A refusal of `encode` is the refusal of `validate`. -/
theorem encode_error (s : Margin) (c : Nat) : encode s = .error c ↔ validate s = .error c := by
  unfold encode
  constructor
  · intro h; split at h
    · cases h
    · rename_i c' hv; cases h; exact hv
  · intro h; rw [h]

/-- `validate` refuses only with `InvalidAccountData` or, when the non-free atoms do not fit
    `u64`, `ArithmeticOverflow`. -/
theorem validate_error (s : Margin) (c : Nat) (h : validate s = .error c) : c = IAD ∨ c = OVF := by
  unfold validate at h
  split at h
  · cases h; left; rfl
  · split at h
    · cases h; left; rfl
    · split at h
      · cases h; left; rfl
      · split at h
        · cases h
        · rename_i c' hf
          cases h
          unfold freeUserAtoms at hf
          split at hf
          · cases hf; left; rfl
          · split at hf
            · cases hf; right; rfl
            · split at hf
              · cases hf; left; rfl
              · cases hf

/-! ## Fields written in place -/

section
variable (s : Margin) (hm : s.market.length = 32) (hd : s.descriptor.length = 32)
  (hh : s.descriptorHash.length = 32) (hv : s.vault.length = 32)
include hm hd hh hv

/-- The pieces of the layout, written in place with `write`. -/
macro "write_tac" : tactic => `(tactic| (
  unfold layout
  simp (disch := simp [MAGIC, *]) only [List.append_assoc, write_append_right, write_append_left,
    write_head, List.length_append, List.length_cons, List.length_nil, le_length, MAGIC_length,
    Nat.reduceAdd, Nat.reduceSub, Nat.zero_add, *]))

/-- Bytes 176..184 hold the recognized raw atoms: writing the 8 little-endian bytes of `v` there
    gives the layout of the same margin with `v` recognized atoms, every other field unchanged. -/
theorem write_recognized (v : Nat) :
    write (layout s) 176 (le 8 v) = layout { s with recognized := v } := by
  write_tac; rfl

/-- Bytes 184..192 hold the market revision: writing the 8 little-endian bytes of `v` there gives
    the layout of the same margin at revision `v`, every other field unchanged. -/
theorem write_revision (v : Nat) :
    write (layout s) 184 (le 8 v) = layout { s with revision := v } := by
  write_tac; rfl

set_option linter.unusedSectionVars false in
/-- Byte 9 holds the status: writing `x` there gives the layout of the same margin with status
    `x`, every other field unchanged. -/
theorem write_status (x : Nat) :
    write (layout s) 9 [x] = layout { s with status := x } := by
  write_tac; rfl

end

end RealSpec.MarginCodecM
