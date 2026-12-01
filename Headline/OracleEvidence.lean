/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleEvidence
public import Props.OracleEvidence

/-!
# Headline theorems on the extracted functions of `oracle/evidence.rs`

Headline theorems on the extracted functions of `oracle/evidence.rs`, from
`Interface.OracleEvidence` and `Props/OracleEvidence.lean`: the evidence decision (each refusal
with its condition, the stale band, what an accepted record satisfies and when a record is
accepted), the snapshot's agreement with the record, the dual decision, the membership length,
the converter block's offset, the converter's leg, the degraded publication's converter and the
oldest contributor ring slot.

The theorems take the `Refines` statements of `Interface.OracleEvidence` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleEvidence
open RealSpec.OracleEvidence Interface.OracleEvidence

/-! ## The evidence decision -/

/-- `evidence` never panics on records of 80 bytes or more and snapshots of 472 bytes or more,
    and refuses with `InvalidAccountData` every record for which one of these sixteen conditions
    holds (flags = byte 7, `k` = byte 3, effective count = byte 4, configured count = byte 2,
    oldest ring slot = u64 at 8, floor = u128 at 64, support = i64 at 48 and 56; the named
    conditions are stated plainly in `Props/OracleEvidence.lean`): 1. a native quiet flag that is
    not a supported `F_NATIVE_QUIET` within the quiet age bound; 2. bytes 46, 47 not zero; 3. no
    effective source; 4. more effective sources than `k`; 5. `k` above the configured count;
    6.–8. an oldest ring slot of 0, after the current slot or more than `maxAge` before it; 9. a
    bad point; 10. a sampled support that ended more than 60 s before `now` or after it; 11. a
    quiet window after `now` or a quiet end slot out of age; 12. sampled or point without a floor;
    13. an unbacked floor; 14. sampled or quiet without support; 15. a support that ends after
    `now` or lasts less than 120 s; 16. a start or end without support. -/
theorem evidence_refuses {m : Model} (h : Refines m) (ev snap : Slice Std.U8) (nowSlot : Std.U64)
    (now : Std.I64) (maxAge maxConf : Std.U16) (maxQuiet : Std.I64)
    (h1 : 80 ≤ ev.val.length) (h2 : 472 ≤ snap.val.length)
    (hc : let e := bytes ev
      nativeQuietBad e[7]! now.val (sle e 56) maxQuiet.val = true ∨ le e 46 2 ≠ 0 ∨ e[4]! = 0 ∨
        e[3]! < e[4]! ∨ e[2]! < e[3]! ∨ le e 8 8 = 0 ∨ nowSlot.val < le e 8 8 ∨
        maxAge.val < nowSlot.val - le e 8 8 ∨
        pointBad e[7]! (le e 8 8) nowSlot.val (le e 64 16) = true ∨
        sampledBad e[7]! now.val (sle e 56) = true ∨
        quietBad e e[7]! now.val nowSlot.val maxAge.val = true ∨
        floorMissing e[7]! (le e 64 16) = true ∨
            floorUnbacked (bytes snap) e[7]! (le e 64 16) = true ∨
        bandUnsupported e[7]! = true ∨ supportBad e[7]! (sle e 48) (sle e 56) now.val = true ∨
        spanUnsupported e[7]! (sle e 48) (sle e 56) = true) :
    ∃ err, m.evidence ev snap nowSlot now maxAge maxConf maxQuiet = ok (.Err err) ∧
      m.code err = INVALID_ACCOUNT_DATA := by
  obtain ⟨r, hr, hrv⟩ := h.evidence ev snap nowSlot now maxAge maxConf maxQuiet h1 h2
  rw [evidence_refused ((refusals_any_iff _ _ _ _ _ _).mpr hc)] at hrv
  cases r with
  | Ok v => simp [Interface.readR] at hrv
  | Err err => exact ⟨err, hr, by simpa [Interface.readR] using hrv⟩

/-- A record that passes the sixteen refusals but whose band is stale (sampled with a band, u16 at
    42, or a close, u16 at 44, above `maxConf`; or quiet with a quiet band, u16 at 40, above it) is
    refused with `OrderStalePrice` (111). -/
theorem evidence_stale_band {m : Model} (h : Refines m) (ev snap : Slice Std.U8)
    (nowSlot : Std.U64) (now : Std.I64) (maxAge maxConf : Std.U16) (maxQuiet : Std.I64)
    (h1 : 80 ≤ ev.val.length) (h2 : 472 ≤ snap.val.length)
    (h0 : (refusals (bytes ev) (bytes snap) nowSlot.val now.val maxAge.val maxQuiet.val).any id =
      false)
    (hs : let e := bytes ev
      (e[7]! &&& F_SAMPLED ≠ 0 ∧ maxConf.val < max (le e 42 2) (le e 44 2)) ∨
        (e[7]! &&& F_QUIET ≠ 0 ∧ maxConf.val < le e 40 2)) :
    ∃ err, m.evidence ev snap nowSlot now maxAge maxConf maxQuiet = ok (.Err err) ∧
      m.code err = ORDER_STALE_PRICE := by
  obtain ⟨r, hr, hrv⟩ := h.evidence ev snap nowSlot now maxAge maxConf maxQuiet h1 h2
  rw [evidence_stale h0 ((staleBand_iff _ _ _).mpr hs)] at hrv
  cases r with
  | Ok v => simp [Interface.readR] at hrv
  | Err err => exact ⟨err, hr, by simpa [Interface.readR] using hrv⟩

/-- What `evidence` accepts: on its domain, a record it returns as accepted (floor `p.1`, support
    `p.2`) has `0 < effective ≤ k ≤ configured`, bytes 46 and 47 zero, an oldest ring slot not 0,
    not after the current slot and at most `maxAge` before it; if sampled, a support that ended at
    most 60 s before `now` and not after it, and a band and close at most `maxConf`; if a point, an
    oldest ring slot equal to the current slot, a floor, and the point tag `(2^32-1, 2^32-1)` as
    support; if quiet, a quiet band at most `maxConf`, a window that ended and last moved at or
    before `now`, an end slot not after the current slot and at most `maxAge` before it; if
    supported, a support that ends at or before `now` and lasts 120 s or more; and the floor
    returned is the record's (none when 0). -/
theorem evidence_accepted {m : Model} (h : Refines m) (ev snap : Slice Std.U8) (nowSlot : Std.U64)
    (now : Std.I64) (maxAge maxConf : Std.U16) (maxQuiet : Std.I64)
    (h1 : 80 ≤ ev.val.length) (h2 : 472 ≤ snap.val.length)
    (p : Option Std.U128 × Option (Std.U32 × Std.U32))
    (hok : m.evidence ev snap nowSlot now maxAge maxConf maxQuiet = ok (.Ok p)) :
    let e := bytes ev
    let q := evidenceR p
    0 < e[4]! ∧ e[4]! ≤ e[3]! ∧ e[3]! ≤ e[2]! ∧ le e 46 2 = 0 ∧
      0 < le e 8 8 ∧ le e 8 8 ≤ nowSlot.val ∧ nowSlot.val - le e 8 8 ≤ maxAge.val ∧
      (e[7]! &&& F_SAMPLED ≠ 0 → 0 ≤ now.val - sle e 56 ∧ now.val - sle e 56 ≤ 60 ∧
        le e 42 2 ≤ maxConf.val ∧ le e 44 2 ≤ maxConf.val) ∧
      (e[7]! &&& F_POINT ≠ 0 → le e 8 8 = nowSlot.val ∧ le e 64 16 ≠ 0 ∧
        q.2 = some (2 ^ 32 - 1, 2 ^ 32 - 1)) ∧
      (e[7]! &&& F_QUIET ≠ 0 → le e 40 2 ≤ maxConf.val ∧ sle e 24 ≤ now.val ∧ sle e 16 ≤ now.val ∧
        le e 32 8 ≤ nowSlot.val ∧ nowSlot.val - le e 32 8 ≤ maxAge.val) ∧
      (e[7]! &&& F_SUPPORT ≠ 0 → sle e 56 ≤ now.val ∧ 120 ≤ sle e 56 - sle e 48) ∧
      q.1 = (if le e 64 16 = 0 then none else some (le e 64 16)) := by
  obtain ⟨r, hr, hrv⟩ := h.evidence ev snap nowSlot now maxAge maxConf maxQuiet h1 h2
  rw [hok] at hr
  have hr' := Result.ok_injective hr
  subst hr'
  exact evidence_ok_facts hrv.symm

/-- When a record passes the sixteen refusals and the stale band and its support is the
    specification's (`supportOf`: the point tag, the support's start and end when both fit `u32`,
    or none without support), `evidence` accepts it and returns the record's floor (none when 0)
    and that support. -/
theorem evidence_accepts {m : Model} (h : Refines m) (ev snap : Slice Std.U8) (nowSlot : Std.U64)
    (now : Std.I64) (maxAge maxConf : Std.U16) (maxQuiet : Std.I64)
    (h1 : 80 ≤ ev.val.length) (h2 : 472 ≤ snap.val.length)
    (h0 : (refusals (bytes ev) (bytes snap) nowSlot.val now.val maxAge.val maxQuiet.val).any id =
      false)
    (hs : staleBand (bytes ev) (bytes ev)[7]! maxConf.val = false)
    (sup : Option (Nat × Nat)) (hsup : supportOf (bytes ev) = .ok sup) :
    ∃ p, m.evidence ev snap nowSlot now maxAge maxConf maxQuiet = ok (.Ok p) ∧
      evidenceR p = (if le (bytes ev) 64 16 = 0 then none
          else some (le (bytes ev) 64 16), sup) := by
  obtain ⟨r, hr, hrv⟩ := h.evidence ev snap nowSlot now maxAge maxConf maxQuiet h1 h2
  simp only [evidence, h0, hs, hsup, Bool.false_eq_true, ↓reduceIte] at hrv
  cases r with
  | Ok v =>
    simp only [Interface.readR, Except.ok.injEq] at hrv
    exact ⟨v, hr, hrv⟩
  | Err err => simp [Interface.readR] at hrv

/-! ## The snapshot's agreement with the record -/

/-- `snapshot_matches` never panics on snapshots of 472 bytes or more and records of 80 bytes or
    more; it accepts exactly when none of these fourteen conditions holds, and otherwise refuses
    with `InvalidAccountData`: 1. a converter's snapshot of source kind 7 (point); 2. a floor
    (u128 at 456) that differs from the record's when checked (a converter, a sampled or point
    snapshot, or a record with a floor); 3. another revision (u64 at 96); 4. another slot (u64 at
    116); 5.–8. a source count (byte 252), effective count (429), venue count (253) or correlation
    count (254) other than the record's; 9. more attackers (byte 428) than effective sources;
    10. outside a converter, a sampled snapshot (source kind 6) without the sampled flag or the
    reverse; 11. a point snapshot without the point flag or the reverse; 12. a lower bound (u128 at
    216) of 0; 13. a lower bound above the price (u128 at 200); 14. a price above the upper bound
    (u128 at 232). -/
theorem snapshot_matches_cases {m : Model} (h : Refines m) (s ev : Slice Std.U8)
    (revision slot : Std.U64) (converter : Bool) (h1 : 472 ≤ s.val.length)
    (h2 : 80 ≤ ev.val.length) :
    let x := bytes s
    let e := bytes ev
    (m.snapshot_matches s ev revision slot converter = ok (.Ok ()) ↔
      ¬ (converterPoint x[107]! converter = true ∨
        floorDiffers x[107]! (le e 64 16) (le x 456 16) converter = true ∨
        le x 96 8 ≠ revision.val ∨ le x 116 8 ≠ slot.val ∨ x[252]! ≠ e[3]! ∨ x[429]! ≠ e[4]! ∨
        x[253]! ≠ e[5]! ∨ x[254]! ≠ e[6]! ∨ e[4]! < x[428]! ∨
        sampledDiffers x[107]! e[7]! converter = true ∨ pointDiffers x[107]! e[7]! = true ∨
        le x 216 16 = 0 ∨ le x 200 16 < le x 216 16 ∨ le x 232 16 < le x 200 16)) ∧
    (∀ err, m.snapshot_matches s ev revision slot converter = ok (.Err err) →
      m.code err = INVALID_ACCOUNT_DATA) := by
  dsimp only
  obtain ⟨r, hr, hrv⟩ := h.snapshot_matches s ev revision slot converter h1 h2
  obtain ⟨hok, -, herr⟩ := snapshotMatches_cases (bytes s) (bytes ev)
      revision.val slot.val converter
  rw [← snapshotRefusals_any_iff]
  refine ⟨?_, ?_⟩
  · rw [hr]
    constructor
    · intro e1
      have e2 := Result.ok_injective e1
      subst e2
      have := hok.mp (by simpa [Interface.readR] using hrv.symm)
      simp [this]
    · intro hn
      have hf : (snapshotRefusals (bytes s) (bytes ev) revision.val slot.val converter).any id =
          false := by
        simpa using hn
      have := hok.mpr hf
      rw [this] at hrv
      cases r with
      | Ok v => cases v; rfl
      | Err err => simp [Interface.readR] at hrv
  · intro err herr'
    rw [hr] at herr'
    have e2 := Result.ok_injective herr'
    subst e2
    exact herr _ (by simpa [Interface.readR] using hrv.symm)

/-! ## The dual decision, the membership length and the converter block -/

/-- `dual_decision` never panics on records of 8 bytes or more; when it accepts, its answer is the
    record's point flag (bit 2 of byte 7), the tuple is the one `tupleValid` requires, and a dual
    feed's flag byte is exactly `F_POINT` (a point) or `F_SUPPORT`. -/
theorem dual_decision_accepted {m : Model} (h : Refines m) (d tuple ev : Slice Std.U8)
    (hev : 8 ≤ ev.val.length) (b : Bool) (hok : m.dual_decision d tuple ev = ok (.Ok b)) :
    ∃ dual, dualDescriptor (bytes d) = .ok dual ∧
      b = decide ((bytes ev)[7]! &&& F_POINT ≠ 0) ∧
      tupleValid (bytes d) (bytes tuple) dual (decide ((bytes ev)[7]! &&& F_POINT ≠ 0)) = true ∧
      (dual = true → (bytes ev)[7]! = (if (bytes ev)[7]! &&& F_POINT ≠ 0
          then F_POINT else F_SUPPORT)) := by
  obtain ⟨r, hr, hrv⟩ := h.dual_decision d tuple ev hev
  rw [hok] at hr
  have hr' := Result.ok_injective hr
  subst hr'
  simp only [Interface.readR, id] at hrv
  exact dualDecision_ok hrv.symm

/-- `membership_len` never panics on descriptors of 16 bytes or more and returns 4 for a derived
    binding (bit 1 of byte 15), otherwise 4 plus 65 per member (byte 14). -/
theorem membership_len_value {m : Model} (h : Refines m) (d : Slice Std.U8)
    (hd : 16 ≤ d.val.length) :
    ∃ v, m.membership_len d = ok v ∧
      v.val = (if (bytes d)[15]! &&& 2 ≠ 0 then 4 else 4 + 65 * (bytes d)[14]!) :=
  h.membership_len d hd

/-- `classic_converter_at` never panics; it refuses with `InvalidAccountData` an account without
    byte 650 (`H_S`) or with that byte 0, and otherwise returns the start of the converter block
    after the rows, `1558 + 944 · n` with `n` = byte 649 (`H_N`). -/
theorem classic_converter_at_value {m : Model} (h : Refines m) (x : Slice Std.U8) :
    (x.val.length ≤ H_S ∨ (bytes x)[H_S]! = 0 →
      ∃ err, m.classic_converter_at x = ok (.Err err) ∧ m.code err = INVALID_ACCOUNT_DATA) ∧
    (¬ (x.val.length ≤ H_S ∨ (bytes x)[H_S]! = 0) →
      ∃ v, m.classic_converter_at x = ok (.Ok v) ∧ v.val = ROWS + ROW_LEN * (bytes x)[H_N]!) := by
  obtain ⟨r, hr, hrv⟩ := h.classic_converter_at x
  have hl : (bytes x).length = x.val.length := by simp [bytes]
  unfold classicConverterAt at hrv
  rw [hl] at hrv
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · simp only [hc, ↓reduceIte] at hrv
    cases r with
    | Ok v => simp [Interface.readR] at hrv
    | Err err => exact ⟨err, hr, by simpa [Interface.readR] using hrv⟩
  · simp only [hc, ↓reduceIte] at hrv
    cases r with
    | Ok v => exact ⟨v, hr, by simpa [Interface.readR] using hrv⟩
    | Err err => simp [Interface.readR] at hrv

/-! ## The converter's leg -/

/-- `classic_converter_leg` never panics; it refuses with `Account` an account without a converter
    block (no byte 650, or 0) or shorter than the block's 325-byte configuration and its 512-byte
    snapshot at `+1285`. -/
theorem classic_converter_leg_account {m : Model} (h : Refines m) (x : Slice Std.U8) (c : m.Conv)
    (lp : Bool) (hc : ∀ base, classicConverterAt (bytes x) = .ok base →
        x.val.length < base + 1285 + 512) :
    ∃ e, m.classic_converter_leg x c lp = ok (.Err e) ∧ m.refusal e = .account := by
  obtain ⟨r, hr, hrv⟩ := h.classic_converter_leg x c lp
  have hl : (bytes x).length = x.val.length := by simp [bytes]
  rw [classicConverterLeg_account (fun b hb => by rw [hl]; exact hc b hb)] at hrv
  cases r with
  | Ok v => simp [readE] at hrv
  | Err e => exact ⟨e, hr, by simpa [readE] using hrv⟩

/-- With the converter block and its snapshot in the account (block start `base`),
    `classic_converter_leg` refuses with `Price` when the converter's lower bound is 0 or the
    snapshot price (u128 at 200 of the snapshot at `base + 1285`) is below the lower bound or
    above the upper bound. -/
theorem classic_converter_leg_price {m : Model} (h : Refines m) (x : Slice Std.U8) (c : m.Conv)
    (lp : Bool) (base : Nat) (hb : classicConverterAt (bytes x) = .ok base)
    (hl : base + 1285 + 512 ≤ x.val.length)
    (hp : (m.conv c).lower = 0 ∨ le (((bytes x).drop (base + 1285)).take 512)
        200 16 < (m.conv c).lower ∨
      (m.conv c).upper < le (((bytes x).drop (base + 1285)).take 512) 200 16) :
    ∃ e, m.classic_converter_leg x c lp = ok (.Err e) ∧ m.refusal e = .price := by
  obtain ⟨r, hr, hrv⟩ := h.classic_converter_leg x c lp
  have hl' : (bytes x).length = x.val.length := by simp [bytes]
  rw [classicConverterLeg_price hb (by rw [hl']; exact hl) hp] at hrv
  cases r with
  | Ok v => simp [readE] at hrv
  | Err e => exact ⟨e, hr, by simpa [readE] using hrv⟩

/-- An accepted leg: the converter block and its snapshot are in the account, the converter's
    lower bound is not 0 and the snapshot price (u128 at 200 of the snapshot) lies between the
    converter's bounds; the leg carries that price, the cap (`2^128 - 1` for a live point, else
    the sampled position cap of the converter's floor), the configuration revision (u64 at 304 of
    the block), the snapshot's publish time (i64 at 132), confidence (u16 at 248) and dispersion
    (u16 at 250), and the economic-floor flag (the snapshot's source, byte 107, is 1 or 2 and the
    converter's evidence flag byte, 776, is 0). -/
theorem classic_converter_leg_accepted {m : Model} (h : Refines m) (x : Slice Std.U8) (c : m.Conv)
    (lp : Bool) (l : m.LegT) (hok : m.classic_converter_leg x c lp = ok (.Ok l)) :
    ∃ base, classicConverterAt (bytes x) = .ok base ∧ base + 1285 + 512 ≤ x.val.length ∧
      (m.conv c).lower ≠ 0 ∧ (m.conv c).lower ≤ le
          (((bytes x).drop (base + 1285)).take 512) 200 16 ∧
      le (((bytes x).drop (base + 1285)).take 512) 200 16 ≤ (m.conv c).upper ∧
      (m.leg l).point = le (((bytes x).drop (base + 1285)).take 512) 200 16 ∧
      (m.leg l).cap = (if lp then 2 ^ 128 - 1 else sampledPositionCap (m.conv c).floor) ∧
      (m.leg l).configRevision = le (((bytes x).drop base).take 325) 304 8 ∧
      (m.leg l).publishTime = sle (((bytes x).drop (base + 1285)).take 512) 132 ∧
      (m.leg l).confidenceBps = le (((bytes x).drop (base + 1285)).take 512) 248 2 ∧
      (m.leg l).dispersionBps = le (((bytes x).drop (base + 1285)).take 512) 250 2 ∧
      (m.leg l).economicFloor = (((((bytes x).drop (base + 1285)).take 512)[107]! == 1 ||
        (((bytes x).drop (base + 1285)).take 512)[107]! == 2) &&
        (bytes x)[CONVERTER_EV_FLAGS]! == 0) := by
  obtain ⟨r, hr, hrv⟩ := h.classic_converter_leg x c lp
  rw [hok] at hr
  have hr' := Result.ok_injective hr
  subst hr'
  simp only [readE] at hrv
  have hl : (bytes x).length = x.val.length := by simp [bytes]
  obtain ⟨base, hb, hlen, h0, h1, h2, hl2⟩ := classicConverterLeg_ok hrv.symm
  rw [hl2]
  exact ⟨base, hb, by rw [← hl]; exact hlen, h0, h1, h2, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The degraded publication's converter -/

/-- With a converter block at `c` (`classicConverterAt`) but no 512-byte converter snapshot at
    `c + 1285`, `degraded_converter` refuses with `InvalidAccountData` (without a block it refuses
    as `classic_converter_at` does). -/
theorem degraded_converter_no_snapshot {m : Model} (h : RefinesDegraded m) (x : Slice Std.U8)
    (feed : Array Std.U8 32#usize) (ps carried : Std.U64) (maxAge : Std.U16)
    (quote : Array Std.U8 32#usize) (c : Nat) (hb : classicConverterAt (bytes x) = .ok c)
    (hl : x.val.length < c + 1285 + 512) :
    ∃ e, m.degraded_converter x feed ps carried maxAge quote = ok (.Err e) ∧
      m.code e = INVALID_ACCOUNT_DATA := by
  have hl' : (bytes x).length = x.val.length := by simp [bytes]
  exact (h x feed ps carried maxAge quote).spec_err
    (degradedConverter_no_snapshot hb (by rw [hl']; exact hl))

/-- `degraded_converter` never panics, and with the converter block at `c` and its snapshot `cs`
    (512 bytes at `c + 1285`) in the account it refuses with `InvalidAccountData` when one of these
    seventeen conditions holds: 1. the snapshot does not start with the snapshot magic; 2. the
    converter's feed (32 bytes at `c + 16`) is zero; 3. it is not the requested feed; 4. the
    snapshot's feed (32 bytes at 16) is not the converter's; 5. the snapshot's status (byte 104) is
    not 0; 6. its source (byte 107) is 7; 7. its revision (u64 at 96) is 0; 8. its slot (u64 at 116)
    is after the publication slot; 9. the carried slot is more than `maxAge` after it; 10. its
    window end slot (u64 at 164) is after its slot; 11. the converter's own slot (u64 at
    `c + 701`) is before that end slot; 12. its valid-until slot (u64 at 124) is before its slot;
    13. its floor (u128 at 456) is 0; 14. the converter's quote mint (32 bytes at `c + 80`) is not
    the requested one; 15. its lower bound (u128 at 216) is 0; 16. its price (u128 at 200) is below
    the lower bound; 17. its upper bound (u128 at 232) is below the price. -/
theorem degraded_converter_refuses {m : Model} (h : RefinesDegraded m) (x : Slice Std.U8)
    (feed : Array Std.U8 32#usize) (ps carried : Std.U64) (maxAge : Std.U16)
    (quote : Array Std.U8 32#usize) (c : Nat) (cs : List Nat)
    (hb : classicConverterAt (bytes x) = .ok c) (hl : c + 1285 + 512 ≤ x.val.length)
    (hcs : cs = ((bytes x).drop (c + 1285)).take 512)
    (hr : cs.take 8 ≠ SNAPSHOT_MAGIC ∨ ((bytes x).drop (c + 16)).take 32 = List.replicate 32 0 ∨
      ((bytes x).drop (c + 16)).take 32 ≠ feed.val.map (·.val) ∨
      (cs.drop 16).take 32 ≠ ((bytes x).drop (c + 16)).take 32 ∨ cs[104]! ≠ 0 ∨ cs[107]! = 7 ∨
      le cs 96 8 = 0 ∨ ps.val < le cs 116 8 ∨ maxAge.val < carried.val - le cs 116 8 ∨
      le cs 116 8 < le cs 164 8 ∨ le (bytes x) (c + 701) 8 < le cs 164 8 ∨
      le cs 124 8 < le cs 116 8 ∨ le cs 456 16 = 0 ∨
      ((bytes x).drop (c + 80)).take 32 ≠ quote.val.map (·.val) ∨ le cs 216 16 = 0 ∨
      le cs 200 16 < le cs 216 16 ∨ le cs 232 16 < le cs 200 16) :
    ∃ e, m.degraded_converter x feed ps carried maxAge quote = ok (.Err e) ∧
      m.code e = INVALID_ACCOUNT_DATA := by
  subst hcs
  have hl' : (bytes x).length = x.val.length := by simp [bytes]
  exact (h x feed ps carried maxAge quote).spec_err
    (degradedConverter_refused hb (by rw [hl']; exact hl)
      ((degradedRefusals_any_iff _ _ _ _ _ _ _ _).mpr hr))

/-- An accepted degraded converter: the account holds the converter block at `c` and its snapshot
    `cs` (512 bytes at `c + 1285`), none of the seventeen refusals holds (the snapshot magic; a
    converter feed that is not zero and is the requested feed and the snapshot's; status 0;
    source not 7; a revision not 0; a snapshot slot at most the publication slot, at most `maxAge`
    before the carried slot, at or after the window end slot and at most the valid-until slot; a
    window end slot at most the converter's own slot; a floor not 0; the requested quote mint; a
    lower bound not 0 and the price between the bounds), and the converter returned is the
    requested feed with the snapshot's revision, slot, valid-until slot, lower and upper bounds and
    floor, without support. -/
theorem degraded_converter_accepted {m : Model} (h : RefinesDegraded m) (x : Slice Std.U8)
    (feed : Array Std.U8 32#usize) (ps carried : Std.U64) (maxAge : Std.U16)
    (quote : Array Std.U8 32#usize) (v : m.Conv)
    (hok : m.degraded_converter x feed ps carried maxAge quote = ok (.Ok v)) :
    ∃ c cs, cs = ((bytes x).drop (c + 1285)).take 512 ∧ classicConverterAt (bytes x) = .ok c ∧
      c + 1285 + 512 ≤ x.val.length ∧
      cs.take 8 = SNAPSHOT_MAGIC ∧ ((bytes x).drop (c + 16)).take 32 ≠ List.replicate 32 0 ∧
      ((bytes x).drop (c + 16)).take 32 = feed.val.map (·.val) ∧
      (cs.drop 16).take 32 = feed.val.map (·.val) ∧ cs[104]! = 0 ∧ cs[107]! ≠ 7 ∧
      le cs 96 8 ≠ 0 ∧ le cs 116 8 ≤ ps.val ∧ carried.val - le cs 116 8 ≤ maxAge.val ∧
      le cs 164 8 ≤ le cs 116 8 ∧ le cs 164 8 ≤ le (bytes x) (c + 701) 8 ∧
      le cs 116 8 ≤ le cs 124 8 ∧ le cs 456 16 ≠ 0 ∧
      ((bytes x).drop (c + 80)).take 32 = quote.val.map (·.val) ∧ le cs 216 16 ≠ 0 ∧
      le cs 216 16 ≤ le cs 200 16 ∧ le cs 200 16 ≤ le cs 232 16 ∧
      (m.conv v).feed = feed.val.map (·.val) ∧ (m.conv v).revision = le cs 96 8 ∧
      (m.conv v).slot = le cs 116 8 ∧ (m.conv v).validUntil = le cs 124 8 ∧
      (m.conv v).lower = le cs 216 16 ∧ (m.conv v).upper = le cs 232 16 ∧
      (m.conv v).floor = le cs 456 16 ∧ (m.conv v).support = none := by
  have hs := (h x feed ps carried maxAge quote).ok_spec hok
  have hl : (bytes x).length = x.val.length := by simp [bytes]
  obtain ⟨c, cs, hcs, hb, hlen, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14,
    a15, a16, a17, hv⟩ := degradedConverter_ok hs
  rw [hv]
  exact ⟨c, cs, hcs, hb, by rw [← hl]; exact hlen, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11,
    a12, a13, a14, a15, a16, a17, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The oldest contributor ring slot -/

/-- With a snapshot shorter than 302 bytes (no source mask, u64 at 294), `contributor_ring_slot`
    (at most 10 rows, each row's ring inside the account) refuses with `InvalidInstructionData`. -/
theorem contributor_ring_slot_short {m : Model} (h : RefinesRingSlot m) (x : Slice Std.U8)
    (g : m.Geo) (n : Std.Usize) (s : Slice Std.U8) (nowSlot : Std.U64) (hn : n.val ≤ 10)
    (hin : ∀ r, r < n.val → ((m.geom g).rows[r]!).1 + 944 ≤ x.val.length)
    (hs : s.val.length < 302) :
    ∃ e, m.contributor_ring_slot x g n s nowSlot = ok (.Err e) ∧
      m.code e = INVALID_INSTRUCTION_DATA := by
  have hl : (bytes s).length = s.val.length := by simp [bytes]
  exact (h x g n s nowSlot hn hin).spec_err (contributorRingSlot_short (by rw [hl]; exact hs))

/-- `contributor_ring_slot` never panics on its domain (at most 10 rows, each row's ring inside the
    account), and refuses with `InvalidAccountData` when the rows before a row `o` (row starts
    `pre`, then `o`) are accepted (state `st`: the bits seen and the two minimum slots) and row `o`
    contributes (its ring's bit, `2 ^` byte 48 of the ring, is in the snapshot's mask, u64 at 294)
    while its bit was already seen, its ring (544 bytes at `o + 400`) does not open with
    `MIMIRRNG`, or its newest slot (u64 at 64 of the ring) is 0 or after `nowSlot`. -/
theorem contributor_ring_slot_row_refuses {m : Model} (h : RefinesRingSlot m) (x : Slice Std.U8)
    (g : m.Geo) (n : Std.Usize) (s : Slice Std.U8) (nowSlot : Std.U64) (hn : n.val ≤ 10)
    (hin : ∀ r, r < n.val → ((m.geom g).rows[r]!).1 + 944 ≤ x.val.length)
    (hs : 302 ≤ s.val.length) (pre post : List Nat) (o : Nat) (st : Nat × Nat × Nat)
    (hrows : ((m.geom g).rows.take n.val).map (·.1) = pre ++ o :: post)
    (hpre : pre.foldlM (ringSlotStep (bytes x) (le (bytes s) 294 8) nowSlot.val)
      (0, 2 ^ 64 - 1, 2 ^ 64 - 1) = .ok st)
    (hc : le (bytes s) 294 8 &&& ringBit (bytes x) o ≠ 0)
    (hr : st.1 &&& ringBit (bytes x) o ≠ 0 ∨ (ringAt (bytes x) o).take 8 ≠ RING_MAGIC ∨
      ringNewest (bytes x) o = 0 ∨ nowSlot.val < ringNewest (bytes x) o) :
    ∃ e, m.contributor_ring_slot x g n s nowSlot = ok (.Err e) ∧
      m.code e = INVALID_ACCOUNT_DATA := by
  have hl : (bytes s).length = s.val.length := by simp [bytes]
  have hspec := h x g n s nowSlot hn hin
  rw [hrows] at hspec
  exact hspec.spec_err (contributorRingSlot_fold_error (by rw [hl]; exact hs)
    (ringSlotFold_refuses hpre (ringSlotStep_refuses hc hr)))

/-- After the rows are accepted (bits seen `seen`), `contributor_ring_slot` refuses with
    `InvalidAccountData` a mask of 0, bits seen other than the mask, or a number of bits seen other
    than the snapshot's source count (byte 252). -/
theorem contributor_ring_slot_mask_refuses {m : Model} (h : RefinesRingSlot m) (x : Slice Std.U8)
    (g : m.Geo) (n : Std.Usize) (s : Slice Std.U8) (nowSlot : Std.U64) (hn : n.val ≤ 10)
    (hin : ∀ r, r < n.val → ((m.geom g).rows[r]!).1 + 944 ≤ x.val.length)
    (hs : 302 ≤ s.val.length) (seen all oldest : Nat)
    (hf : (((m.geom g).rows.take n.val).map (·.1)).foldlM
      (ringSlotStep (bytes x) (le (bytes s) 294 8) nowSlot.val) (0, 2 ^ 64 - 1, 2 ^ 64 - 1) =
        .ok (seen, all, oldest))
    (hr : le (bytes s) 294 8 = 0 ∨ seen ≠ le (bytes s) 294 8 ∨ ones64 seen ≠ (bytes s)[252]!) :
    ∃ e, m.contributor_ring_slot x g n s nowSlot = ok (.Err e) ∧
      m.code e = INVALID_ACCOUNT_DATA := by
  have hl : (bytes s).length = s.val.length := by simp [bytes]
  exact (h x g n s nowSlot hn hin).spec_err
    (contributorRingSlot_mask_refused (by rw [hl]; exact hs) hf hr)

/-- An accepted answer `p = (all, oldest)` of `contributor_ring_slot`: the snapshot has its mask
    (not 0); the rows' fold is accepted with the bits seen equal to the mask and as many as the
    snapshot's source count (byte 252); both slots are at most `2^64 - 1`; `all` is at most every
    row's newest slot; every contributing row (its bit in the mask) has a ring opening with
    `MIMIRRNG` whose newest slot is not 0, not after `nowSlot`, and at least `oldest`. -/
theorem contributor_ring_slot_accepted {m : Model} (h : RefinesRingSlot m) (x : Slice Std.U8)
    (g : m.Geo) (n : Std.Usize) (s : Slice Std.U8) (nowSlot : Std.U64) (hn : n.val ≤ 10)
    (hin : ∀ r, r < n.val → ((m.geom g).rows[r]!).1 + 944 ≤ x.val.length)
    (p : Std.U64 × Std.U64) (hok : m.contributor_ring_slot x g n s nowSlot = ok (.Ok p)) :
    302 ≤ s.val.length ∧ le (bytes s) 294 8 ≠ 0 ∧
      (((m.geom g).rows.take n.val).map (·.1)).foldlM
        (ringSlotStep (bytes x) (le (bytes s) 294 8) nowSlot.val) (0, 2 ^ 64 - 1, 2 ^ 64 - 1) =
          .ok (le (bytes s) 294 8, p.1.val, p.2.val) ∧
      ones64 (le (bytes s) 294 8) = (bytes s)[252]! ∧
      p.1.val ≤ 2 ^ 64 - 1 ∧ p.2.val ≤ 2 ^ 64 - 1 ∧
      ∀ o ∈ ((m.geom g).rows.take n.val).map (·.1), p.1.val ≤ ringNewest (bytes x) o ∧
        (le (bytes s) 294 8 &&& ringBit (bytes x) o ≠ 0 →
          (ringAt (bytes x) o).take 8 = RING_MAGIC ∧ ringNewest (bytes x) o ≠ 0 ∧
          ringNewest (bytes x) o ≤ nowSlot.val ∧ p.2.val ≤ ringNewest (bytes x) o) := by
  have hspec := (h x g n s nowSlot hn hin).ok_spec hok
  have hl : (bytes s).length = s.val.length := by simp [bytes]
  obtain ⟨hs, h0, hf, hcount⟩ := contributorRingSlot_ok hspec
  obtain ⟨b1, b2, hall⟩ := ringSlotFold_ok _ _ _ hf
  exact ⟨by rw [← hl]; exact hs, h0, hf, hcount, b1, b2, hall⟩

end Headline.OracleEvidence
