/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.MatcherPositionCodec

/-!
# Properties of the two position readers on their specification

Properties of the two position readers on their specification (`Spec/MatcherPositionCodec.lean`):
what each decoder accepts and returns, each refusal with its condition, and what the lifecycle,
locator-shape and forced-close checks say in words. Plain Lean.

Rust source: `state/matcher.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.MatcherPositionCodec` gives it.

Proven on the specification only; `Headline.MatcherPositionCodec` states them on the extracted
functions.
-/

@[expose] public section

namespace Props.MatcherPositionCodec
open Spec.CodecBytes Spec.MatcherPositionCodec

/-! ## The locator decoder -/

/-- `locatorDecode` accepts exactly when the data has a byte 378 and passes the lifecycle checks
    and the shape checks; it returns the locator read. -/
theorem locatorDecode_ok_iff (b : List Nat) (s : Nat) (l : Locator) :
    locatorDecode b s = .ok l ↔ 378 < b.length ∧ lifecycleBad b s = false ∧
      locatorShape (locatorFields b) s = true ∧ locatorFields b = l := by
  constructor
  · intro h
    unfold locatorDecode at h
    split at h
    · cases h
    rename_i h1
    split at h
    · cases h
    rename_i h2
    split at h
    · cases h
    rename_i h3
    cases h
    simp only [Bool.not_eq_true, Bool.not_eq_false] at h2 h3
    exact ⟨by omega, h2, h3, rfl⟩
  · rintro ⟨h1, h2, h3, rfl⟩
    simp only [locatorDecode, show ¬ b.length ≤ 378 by omega, h2, h3, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false]

theorem locatorDecode_length (b : List Nat) (s : Nat) (h : b.length ≤ 378) :
    locatorDecode b s = .error VNEXT_ACCOUNT_LENGTH := by
  simp only [locatorDecode, h, ↓reduceIte]

theorem locatorDecode_lifecycle (b : List Nat) (s : Nat) (h1 : 378 < b.length)
    (h : lifecycleBad b s = true) : locatorDecode b s = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [locatorDecode, show ¬ b.length ≤ 378 by omega, h, ↓reduceIte]

theorem locatorDecode_shape (b : List Nat) (s : Nat) (h1 : 378 < b.length)
    (h2 : lifecycleBad b s = false) (h : locatorShape (locatorFields b) s = false) :
    locatorDecode b s = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [locatorDecode, show ¬ b.length ≤ 378 by omega, h2, h, ↓reduceIte, Bool.false_eq_true]

/-- With status 2 the shape checks pass exactly for a nonzero trading session, a nonzero
    authorization lane and the two different. -/
theorem locatorShape_open (l : Locator) :
    locatorShape l 2 = true ↔ l.trading_session ≠ zeros 32 ∧ l.authorization_lane ≠ zeros 32 ∧
      l.trading_session ≠ l.authorization_lane := by
  simp [locatorShape, and_assoc]

/-- With another status the shape checks pass exactly for a zero locator. -/
theorem locatorShape_closed (l : Locator) (s : Nat) (hs : s ≠ 2) :
    locatorShape l s = true ↔ l.trading_session = zeros 32 ∧ l.authorization_lane = zeros 32 ∧
      l.authorization_lane_sequence = 0 ∧ l.authorization_lane_id = 0 := by
  simp [locatorShape, hs, and_assoc]

/-! ## The lifecycle checks in words -/

theorem lifecycle_split (b : List Nat) (s : Nat) (h : lifecycleBad b s = false) :
    decide (1 < byte b 378) = false ∧
      (!(decide (416 ≤ b.length) && seg b 414 2 == zeros 2)) = false ∧
      (b[413]? != some (flags b)) = false ∧
      (byte b 378 == 0 && (u64 b 184 != 0 || u64 b 192 != 0)) = false ∧
      (byte b 378 != 0 &&
        (!(s == 2 || s == 3 || s == 4 || s == 5) || u64 b 272 == 0 ||
          (s == 2 && (u64 b 280 != 0 || u64 b 288 != 0)) ||
          (s == 3 && (u64 b 288 == 0 || u64 b 280 != 0 || u64 b 184 == 0)) ||
          ((s == 4 || s == 5) && (u64 b 280 == 0 || (u64 b 288 != 0 && u64 b 184 == 0))) ||
          (!(s == 3 || s == 4 || s == 5) && (u64 b 184 != 0 || u64 b 192 != 0)) ||
          (u64 b 184 == 0 && u64 b 192 != 0) ||
          (u64 b 288 == 0 && u64 b 184 != 0))) = false := by
  unfold lifecycleBad at h
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h3, h4, h5⟩

/-- The checks that hold for every status: a pending byte 378 of at most 1, at least 416 bytes
    with bytes 414..416 zero, the flags byte 413 equal to `flags`. -/
theorem lifecycle_basic (b : List Nat) (s : Nat) (h : lifecycleBad b s = false) :
    byte b 378 ≤ 1 ∧ 416 ≤ b.length ∧ seg b 414 2 = zeros 2 ∧ b[413]? = some (flags b) := by
  obtain ⟨h1, h2, h3, -, -⟩ := lifecycle_split b s h
  simp only [decide_eq_false_iff_not, Nat.not_lt] at h1
  simp only [Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2
  simp only [bne_eq_false_iff_eq] at h3
  exact ⟨h1, h2.1, h2.2, h3⟩

/-- Not pending (byte 378 zero): the closed slot and the closed timestamp are zero. -/
theorem lifecycle_not_pending (b : List Nat) (s : Nat) (h : lifecycleBad b s = false)
    (hp : byte b 378 = 0) : u64 b 184 = 0 ∧ u64 b 192 = 0 := by
  obtain ⟨-, -, -, h4, -⟩ := lifecycle_split b s h
  simp only [hp, beq_self_eq_true, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h4
  exact h4

/-- Pending (byte 378 nonzero): a status 2, 3, 4 or 5, a nonzero open nonce, a zero closed
    timestamp when the closed slot is zero, a zero closed slot when the terminal nonce is zero. -/
theorem lifecycle_pending (b : List Nat) (s : Nat) (h : lifecycleBad b s = false)
    (hp : byte b 378 ≠ 0) :
    (s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) ∧ u64 b 272 ≠ 0 ∧ (u64 b 184 = 0 → u64 b 192 = 0) ∧
      (u64 b 288 = 0 → u64 b 184 = 0) := by
  obtain ⟨-, -, -, -, h5⟩ := lifecycle_split b s h
  have hp' : (byte b 378 != 0) = true := by simpa using hp
  rw [hp', Bool.true_and] at h5
  simp only [Bool.or_eq_false_iff] at h5
  obtain ⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, -⟩, -⟩, -⟩, -⟩, g7⟩, g8⟩ := h5
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases hk : (s == 2 || s == 3 || s == 4 || s == 5)
    · rw [hk] at g1
      exact absurd g1 (by decide)
    · simp only [Bool.or_eq_true, beq_iff_eq] at hk
      omega
  · simpa using g2
  · intro hc
    simpa [hc] using g7
  · intro ht
    simpa [ht] using g8

/-- Pending with status 2 (open): final nonce, terminal nonce, closed slot and closed timestamp
    zero. -/
theorem lifecycle_open (b : List Nat) (h : lifecycleBad b 2 = false) (hp : byte b 378 ≠ 0) :
    u64 b 280 = 0 ∧ u64 b 288 = 0 ∧ u64 b 184 = 0 ∧ u64 b 192 = 0 := by
  obtain ⟨-, -, -, -, h5⟩ := lifecycle_split b 2 h
  have hp' : (byte b 378 != 0) = true := by simpa using hp
  rw [hp', Bool.true_and] at h5
  simp only [Bool.or_eq_false_iff] at h5
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, g3⟩, -⟩, -⟩, g6⟩, -⟩, -⟩ := h5
  simp only [BEq.rfl, Bool.true_and, Bool.or_eq_false_iff, bne_eq_false_iff_eq, Nat.reduceBEq,
    Bool.or_self, Bool.not_false] at g3 g6
  exact ⟨g3.1, g3.2, g6.1, g6.2⟩

/-- Pending with status 3: a nonzero terminal nonce, a zero final nonce, a nonzero closed slot. -/
theorem lifecycle_closing (b : List Nat) (h : lifecycleBad b 3 = false) (hp : byte b 378 ≠ 0) :
    u64 b 288 ≠ 0 ∧ u64 b 280 = 0 ∧ u64 b 184 ≠ 0 := by
  obtain ⟨-, -, -, -, h5⟩ := lifecycle_split b 3 h
  have hp' : (byte b 378 != 0) = true := by simpa using hp
  rw [hp', Bool.true_and] at h5
  simp only [Bool.or_eq_false_iff] at h5
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, g4⟩, -⟩, -⟩, -⟩, -⟩ := h5
  simp at g4
  exact ⟨g4.1.1, g4.1.2, g4.2⟩

/-- Pending with status 4 or 5: a nonzero final nonce, and a nonzero closed slot when the terminal
    nonce is nonzero. -/
theorem lifecycle_final (b : List Nat) (s : Nat) (h : lifecycleBad b s = false)
    (hp : byte b 378 ≠ 0) (hs : s = 4 ∨ s = 5) :
    u64 b 280 ≠ 0 ∧ (u64 b 288 ≠ 0 → u64 b 184 ≠ 0) := by
  obtain ⟨-, -, -, -, h5⟩ := lifecycle_split b s h
  have hp' : (byte b 378 != 0) = true := by simpa using hp
  rw [hp', Bool.true_and] at h5
  simp only [Bool.or_eq_false_iff] at h5
  obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, g5⟩, -⟩, -⟩, -⟩ := h5
  have hs' : (s == 4 || s == 5) = true := by rcases hs with rfl | rfl <;> rfl
  rw [hs', Bool.true_and] at g5
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
    ne_eq] at g5
  obtain ⟨g5a, g5b⟩ := g5
  refine ⟨g5a, fun ht hc => ?_⟩
  rcases g5b with g | g
  · exact absurd g ht
  · exact g hc

/-! ## The position decoder -/

/-- `decode` accepts exactly the bytes that pass `header`, with bytes 244..248 zero, an accrued
    byte 412 of at most 1, a status byte 9 of at most 5, that the locator decoder accepts on that
    status, and whose fields pass the forced-close checks; it returns these fields. -/
theorem decode_ok_iff (b : List Nat) (p : Position) :
    decode b = .ok p ↔ header b = true ∧ seg b 244 4 = zeros 4 ∧ byte b 412 ≤ 1 ∧
      byte b 9 ≤ 5 ∧ (∃ l, locatorDecode b (byte b 9) = .ok l) ∧
      forcedOk (fields b) (byte b 378) = true ∧ fields b = p := by
  constructor
  · intro h
    unfold decode at h
    split at h
    · cases h
    rename_i h1
    split at h
    · cases h
    rename_i h2
    split at h
    · cases h
    rename_i h3
    split at h
    · cases h
    rename_i h4
    split at h
    · cases h
    rename_i h5
    split at h
    · cases h
    rename_i h6
    split at h
    · cases h
    rename_i h7
    split at h
    · cases h
    rename_i l hl
    split at h
    · rename_i hf
      cases h
      simp only [ne_eq, Decidable.not_not, Nat.not_lt] at h1 h2 h3 h4 h5 h6 h7
      refine ⟨?_, h5, h6, h7, ⟨l, hl⟩, hf, rfl⟩
      simp only [header, h1, h2, h3, h4, beq_self_eq_true, Bool.and_self]
    · cases h
  · rintro ⟨hh, hg, ha, hs, ⟨l, hl⟩, hf, rfl⟩
    simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
    simp only [decode, h1, h2, h3, h4, hg, hl, hf, ne_eq, eq_self_iff_true, not_true_eq_false,
      show ¬ 1 < byte b 412 by omega, show ¬ 5 < byte b 9 by omega, ↓reduceIte]

/-- The refusals of `decode`, each with its condition, in the order of its checks. -/
theorem decode_length (b : List Nat) (h : b.length ≠ 416) :
    decode b = .error VNEXT_ACCOUNT_LENGTH := by
  simp only [decode, h, ne_eq, not_false_eq_true, ↓reduceIte]

theorem decode_discriminator (b : List Nat) (h1 : b.length = 416) (h : seg b 0 8 ≠ DISC) :
    decode b = .error VNEXT_ACCOUNT_DISCRIMINATOR := by
  simp only [decode, h1, h, ne_eq, eq_self_iff_true, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]

theorem decode_version (b : List Nat) (h1 : b.length = 416) (h2 : seg b 0 8 = DISC)
    (h : seg b 8 1 ≠ [1]) : decode b = .error VNEXT_ACCOUNT_VERSION := by
  simp only [decode, h1, h2, h, ne_eq, eq_self_iff_true, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]

theorem decode_reserved (b : List Nat) (h1 : b.length = 416) (h2 : seg b 0 8 = DISC)
    (h3 : seg b 8 1 = [1]) (h : seg b 11 5 ≠ zeros 5) :
    decode b = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [decode, h1, h2, h3, h, ne_eq, eq_self_iff_true, not_true_eq_false,
      not_false_eq_true, ↓reduceIte]

theorem decode_gap (b : List Nat) (hh : header b = true) (h : seg b 244 4 ≠ zeros 4) :
    decode b = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  simp only [decode, h1, h2, h3, h4, h, ne_eq, eq_self_iff_true, not_true_eq_false,
    not_false_eq_true, ↓reduceIte]

theorem decode_accrued (b : List Nat) (hh : header b = true) (hg : seg b 244 4 = zeros 4)
    (h : 1 < byte b 412) : decode b = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  simp only [decode, h1, h2, h3, h4, hg, h, ne_eq, eq_self_iff_true, not_true_eq_false, ↓reduceIte]

theorem decode_status (b : List Nat) (hh : header b = true) (hg : seg b 244 4 = zeros 4)
    (ha : byte b 412 ≤ 1) (h : 5 < byte b 9) : decode b = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  simp only [decode, h1, h2, h3, h4, hg, h, show ¬ 1 < byte b 412 by omega, ne_eq,
    eq_self_iff_true, not_true_eq_false, ↓reduceIte]

/-- A refusal of the locator decoder on the status is the refusal of `decode`. -/
theorem decode_locator (b : List Nat) (hh : header b = true) (hg : seg b 244 4 = zeros 4)
    (ha : byte b 412 ≤ 1) (hs : byte b 9 ≤ 5) (e : Nat)
    (h : locatorDecode b (byte b 9) = .error e) : decode b = .error e := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  simp only [decode, h1, h2, h3, h4, hg, h, show ¬ 1 < byte b 412 by omega,
    show ¬ 5 < byte b 9 by omega, ne_eq, eq_self_iff_true, not_true_eq_false, ↓reduceIte]

theorem decode_forced (b : List Nat) (hh : header b = true) (hg : seg b 244 4 = zeros 4)
    (ha : byte b 412 ≤ 1) (hs : byte b 9 ≤ 5) (l : Locator)
    (hl : locatorDecode b (byte b 9) = .ok l) (h : forcedOk (fields b) (byte b 378) = false) :
    decode b = .error VNEXT_ACCOUNT_RESERVED := by
  simp only [header, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hh
  simp only [decode, h1, h2, h3, h4, hg, hl, h, show ¬ 1 < byte b 412 by omega,
    show ¬ 5 < byte b 9 by omega, ne_eq, eq_self_iff_true, not_true_eq_false, ↓reduceIte,
    Bool.false_eq_true]

/-- A position `decode` returns has a status of at most 5, passes the lifecycle checks and the
    locator-shape checks on that status, and passes the forced-close checks. -/
theorem decode_checks (b : List Nat) (p : Position) (h : decode b = .ok p) :
    p.status ≤ 5 ∧ lifecycleBad b p.status = false ∧
      locatorShape (locatorFields b) p.status = true ∧ forcedOk p (byte b 378) = true := by
  obtain ⟨-, -, -, hs, ⟨l, hl⟩, hf, rfl⟩ := (decode_ok_iff b p).1 h
  obtain ⟨-, h2, h3, -⟩ := (locatorDecode_ok_iff _ _ _).1 hl
  exact ⟨hs, h2, h3, hf⟩

end Props.MatcherPositionCodec
