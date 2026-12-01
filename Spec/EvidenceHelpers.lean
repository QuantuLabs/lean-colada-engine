/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.OracleEvidence
/-!
# The condition helpers of `oracle/evidence.rs` on every input

Hand-written specifications of the helper functions of `programs/engine/src/oracle/evidence.rs`
at the program commit 5b65de6c (engine tree 35112c97) that `evidence` and `snapshot_matches`
call and that read bytes or index slices: `ev_quiet_bad` (:231), `ev_floor_unbacked` (:242),
`ev_band_above` (:262), `sm_converter_point` (:289), `sm_floor_differs` (:294) and
`sm_sampled_differs` (:299). Each is stated on every input: the answer, the error
`InvalidInstructionData` (read as `2^32 + 1`) where a checked reader passes the end of the data,
and `none` where the Rust panics (an index outside the slice). On inputs long enough for every
read, each one is the term of `Spec/OracleEvidence.lean` that the specification of `evidence` or
`snapshot_matches` uses (the `*_long` theorems). The helpers that read no bytes (`dual_shape`,
`ev_native_quiet_bad`, `ev_point_bad`, `ev_sampled_bad`, `ev_floor_missing`,
`ev_band_unsupported`, `ev_support_bad`, `ev_span_unsupported`) are the terms of
`Spec/OracleEvidence.lean` themselves, on every input.

Plain Lean on natural numbers and integers; a byte string is the list of its byte values.
Nothing here is extracted. This file does not establish what the callers pass.
-/
@[expose] public section

namespace RealSpec.EvidenceHelpers
open RealSpec.OracleEvidence

/-- `ev_quiet_bad` (evidence.rs:231) on every record `ev`: `false` without the quiet flag (bit 0
    of `flags`); otherwise `InvalidInstructionData` when the `i64` at 24 passes the end of the
    record, `true` when it is after `now`, `true` when the `i64` at 16 is after `now`,
    `InvalidInstructionData` when the `u64` at 32 passes the end, and otherwise whether that slot
    is after `nowSlot` or more than `maxAge` before it. -/
def quietBadAt (ev : List Nat) (flags : Nat) (now : Int) (nowSlot maxAge : Nat) :
    Except Nat Bool :=
  if flags &&& F_QUIET = 0 then .ok false
  else if ev.length < 32 then .error INVALID_INSTRUCTION_DATA
  else if sle ev 24 > now then .ok true
  else if sle ev 16 > now then .ok true
  else if ev.length < 40 then .error INVALID_INSTRUCTION_DATA
  else .ok (decide (le ev 32 8 > nowSlot) || decide (nowSlot - le ev 32 8 > maxAge))

/-- `ev_floor_unbacked` (evidence.rs:242) on every snapshot `snap`: `false` for a floor of 0 or
    when a sampled, point or support flag is set; `true` for other nonzero flags; with flags 0,
    a panic (`none`) when the snapshot has no byte 107, `true` when that source byte is neither 1
    nor 2, `InvalidInstructionData` when the `u128` at 456 passes the end of the snapshot, and
    otherwise whether the floor differs from that `u128`. -/
def floorUnbackedAt (snap : List Nat) (flags floor : Nat) : Option (Except Nat Bool) :=
  if floor = 0 then some (.ok false)
  else if flags &&& (F_SAMPLED ||| F_POINT ||| F_SUPPORT) ≠ 0 then some (.ok false)
  else if flags ≠ 0 then some (.ok true)
  else if snap.length ≤ 107 then none
  else if ¬ (snap[107]! = 1 ∨ snap[107]! = 2) then some (.ok true)
  else if snap.length < 472 then some (.error INVALID_INSTRUCTION_DATA)
  else some (.ok (decide (floor ≠ le snap 456 16)))

/-- `ev_band_above` (evidence.rs:262) on every record `ev`: with the sampled flag (bit 1),
    `InvalidInstructionData` when the `u16` at 44 passes the end of the record, `true` when the
    larger of the `u16` at 42 and at 44 is above `maxConf`; then, without the quiet flag (bit 0),
    `false`; with it, `InvalidInstructionData` when the `u16` at 40 passes the end, otherwise
    whether that `u16` is above `maxConf`. -/
def bandAboveAt (ev : List Nat) (flags maxConf : Nat) : Except Nat Bool :=
  if flags &&& F_SAMPLED ≠ 0 ∧ ev.length < 46 then .error INVALID_INSTRUCTION_DATA
  else if flags &&& F_SAMPLED ≠ 0 ∧ max (le ev 42 2) (le ev 44 2) > maxConf then .ok true
  else if flags &&& F_QUIET = 0 then .ok false
  else if ev.length < 42 then .error INVALID_INSTRUCTION_DATA
  else .ok (decide (le ev 40 2 > maxConf))

/-- `sm_converter_point` (evidence.rs:289) on every snapshot `s`: `false` outside a converter;
    for a converter, a panic (`none`) when the snapshot has no byte 107, otherwise whether that
    source byte is 7. -/
def converterPointAt (s : List Nat) (converter : Bool) : Option Bool :=
  if converter = false then some false
  else if s.length ≤ 107 then none
  else some (s[107]! == 7)

/-- The comparison of the two floors that `sm_floor_differs` makes when it reads both: the
    snapshot's `u128` at 456 (`InvalidInstructionData` when it passes the end of the snapshot),
    then the record's `u128` at 64 (the same error when it passes the end of the record), then
    whether they differ. -/
def floorsDiffer (s ev : List Nat) : Except Nat Bool :=
  if s.length < 472 then .error INVALID_INSTRUCTION_DATA
  else if ev.length < 80 then .error INVALID_INSTRUCTION_DATA
  else .ok (decide (le s 456 16 ≠ le ev 64 16))

/-- `sm_floor_differs` (evidence.rs:294) on every snapshot `s` and record `ev`: for a converter,
    `floorsDiffer`; otherwise a panic (`none`) when the snapshot has no byte 107, `floorsDiffer`
    when that source byte is 6 or 7, and else: `InvalidInstructionData` when the record's
    `u128` at 64 passes the end of the record, `false` when that floor is 0, the same error when
    the snapshot's `u128` at 456 passes the end of the snapshot, and otherwise whether the two
    floors differ. -/
def floorDiffersAt (s ev : List Nat) (converter : Bool) : Option (Except Nat Bool) :=
  if converter then some (floorsDiffer s ev)
  else if s.length ≤ 107 then none
  else if s[107]! = 6 ∨ s[107]! = 7 then some (floorsDiffer s ev)
  else if ev.length < 80 then some (.error INVALID_INSTRUCTION_DATA)
  else if le ev 64 16 = 0 then some (.ok false)
  else if s.length < 472 then some (.error INVALID_INSTRUCTION_DATA)
  else some (.ok (decide (le s 456 16 ≠ le ev 64 16)))

/-- `sm_sampled_differs` (evidence.rs:299) on every snapshot `s` and record `ev`: `false` for a
    converter; otherwise a panic (`none`) when the snapshot has no byte 107 or the record no
    byte 7, and else whether "the source byte is 6" and "the sampled flag (bit 1 of byte 7) is
    set" differ. -/
def sampledDiffersAt (s ev : List Nat) (converter : Bool) : Option Bool :=
  if converter then some false
  else if s.length ≤ 107 ∨ ev.length ≤ 7 then none
  else some ((s[107]! == 6) != decide (ev[7]! &&& F_SAMPLED ≠ 0))

/-- On a record of 40 bytes or more, `ev_quiet_bad` answers the refusal term `quietBad` of
    `evidence`. -/
theorem quietBadAt_long {ev : List Nat} (h : 40 ≤ ev.length) (flags : Nat) (now : Int)
    (nowSlot maxAge : Nat) :
    quietBadAt ev flags now nowSlot maxAge = .ok (quietBad ev flags now nowSlot maxAge) := by
  unfold quietBadAt quietBad
  by_cases hq : flags &&& F_QUIET = 0
  · simp [hq]
  · rw [ite_eq_right hq, ite_eq_right (by omega)]
    by_cases a : sle ev 24 > now
    · simp [hq, a]
    · rw [ite_eq_right a]
      by_cases b : sle ev 16 > now
      · simp [hq, a, b]
      · rw [ite_eq_right b, ite_eq_right (by omega)]
        simp [hq, a, b]

/-- On a snapshot of 472 bytes or more, `ev_floor_unbacked` returns the refusal term
    `floorUnbacked` of `evidence`. -/
theorem floorUnbackedAt_long {snap : List Nat} (h : 472 ≤ snap.length) (flags floor : Nat) :
    floorUnbackedAt snap flags floor = some (.ok (floorUnbacked snap flags floor)) := by
  unfold floorUnbackedAt floorUnbacked
  generalize snap[107]! = b
  by_cases h0 : floor = 0
  · simp [h0]
  · rw [ite_eq_right h0]
    by_cases h1 : flags &&& (F_SAMPLED ||| F_POINT ||| F_SUPPORT) ≠ 0
    · simp [h0, h1]
    · have h1' : flags &&& (F_SAMPLED ||| F_POINT ||| F_SUPPORT) = 0 := Decidable.of_not_not h1
      rw [ite_eq_right h1]
      by_cases h2 : flags ≠ 0
      · simp [h0, h1', h2]
      · have h2' : flags = 0 := Decidable.of_not_not h2
        rw [ite_eq_right h2, ite_eq_right (by omega)]
        by_cases h3 : b = 1 ∨ b = 2
        · rw [ite_eq_right (not_not_intro h3), ite_eq_right (by omega)]
          rcases h3 with h3 | h3 <;> simp [h0, h2', h3]
        · rw [ite_eq_left h3]
          have e1 : b ≠ 1 := fun e => h3 (Or.inl e)
          have e2 : b ≠ 2 := fun e => h3 (Or.inr e)
          simp [h0, h2', e1, e2]

/-- On a record of 46 bytes or more, `ev_band_above` answers the stale band `staleBand` of
    `evidence`. -/
theorem bandAboveAt_long {ev : List Nat} (h : 46 ≤ ev.length) (flags maxConf : Nat) :
    bandAboveAt ev flags maxConf = .ok (staleBand ev flags maxConf) := by
  unfold bandAboveAt staleBand
  rw [ite_eq_right (by omega)]
  by_cases hs : flags &&& F_SAMPLED ≠ 0
  · by_cases hm : max (le ev 42 2) (le ev 44 2) > maxConf
    · simp [hs, hm]
    · rw [ite_eq_right (fun e => hm e.2)]
      by_cases hq : flags &&& F_QUIET = 0
      · simp [hs, hm, hq]
      · rw [ite_eq_right hq, ite_eq_right (by omega)]
        simp [hs, hm, hq]
  · rw [ite_eq_right (fun e => hs e.1)]
    by_cases hq : flags &&& F_QUIET = 0
    · simp [hs, hq]
    · rw [ite_eq_right hq, ite_eq_right (by omega)]
      simp [hs, hq]

/-- On a snapshot with a byte 107, `sm_converter_point` answers the refusal term
    `converterPoint` of `snapshot_matches`. -/
theorem converterPointAt_long {s : List Nat} (h : 108 ≤ s.length) (converter : Bool) :
    converterPointAt s converter = some (converterPoint s[107]! converter) := by
  unfold converterPointAt converterPoint
  cases converter
  · simp
  · rw [ite_eq_right (by simp), ite_eq_right (by omega)]
    simp

/-- On a snapshot of 472 bytes or more and a record of 80 bytes or more, `sm_floor_differs`
    returns the refusal term `floorDiffers` of `snapshot_matches`. -/
theorem floorDiffersAt_long {s ev : List Nat} (hs : 472 ≤ s.length) (he : 80 ≤ ev.length)
    (converter : Bool) :
    floorDiffersAt s ev converter =
      some (.ok (floorDiffers s[107]! (le ev 64 16) (le s 456 16) converter)) := by
  have hb : floorsDiffer s ev = .ok (decide (le s 456 16 ≠ le ev 64 16)) := by
    unfold floorsDiffer
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold floorDiffersAt floorDiffers
  rw [hb]
  generalize s[107]! = b
  cases converter
  · rw [ite_eq_right (by simp), ite_eq_right (by omega)]
    by_cases h67 : b = 6 ∨ b = 7
    · rw [ite_eq_left h67]
      rcases h67 with h67 | h67 <;> simp [h67]
    · rw [ite_eq_right h67, ite_eq_right (by omega)]
      have e6 : b ≠ 6 := fun e => h67 (Or.inl e)
      have e7 : b ≠ 7 := fun e => h67 (Or.inr e)
      by_cases h0 : le ev 64 16 = 0
      · rw [ite_eq_left h0]
        simp [h0, e6, e7]
      · rw [ite_eq_right h0, ite_eq_right (by omega)]
        simp [h0]
  · simp

/-- On a snapshot with a byte 107 and a record with a byte 7, `sm_sampled_differs` answers the
    refusal term `sampledDiffers` of `snapshot_matches`. -/
theorem sampledDiffersAt_long {s ev : List Nat} (hs : 108 ≤ s.length) (he : 8 ≤ ev.length)
    (converter : Bool) :
    sampledDiffersAt s ev converter = some (sampledDiffers s[107]! ev[7]! converter) := by
  unfold sampledDiffersAt sampledDiffers
  cases converter
  · rw [ite_eq_right (by simp), ite_eq_right (by omega)]
    simp
  · simp

end RealSpec.EvidenceHelpers
