/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OracleEvidence

/-!
# Properties of the specification of `oracle/evidence.rs`

Properties of the specification of `oracle/evidence.rs` (`Spec/OracleEvidence.lean`): the
refusals of `evidence` and of `snapshot_matches`, each with its condition, and what an accepted
evidence record satisfies.

Proven on the specification only; `Headline.OracleEvidence` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.OracleEvidence

/-! ## The refusal terms as conditions -/

theorem nativeQuietBad_iff (flags : Nat) (now fin maxQuiet : Int) :
    nativeQuietBad flags now fin maxQuiet = true ↔
      flags >>> 4 ≠ 0 ∧ (flags >>> 4 ≠ 1 ∨ flags &&& F_SUPPORT = 0 ∨ maxQuiet ≤ 0 ∨
        now - fin < -2 ^ 63 ∨ 2 ^ 63 ≤ now - fin ∨ maxQuiet < now - fin) := by
  simp only [nativeQuietBad, subOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, or_assoc,
        Int.not_le, Int.not_lt, ne_eq]

theorem pointBad_iff (flags ring nowSlot floor : Nat) :
    pointBad flags ring nowSlot floor = true ↔
      flags &&& F_POINT ≠ 0 ∧ (flags &&& (F_SAMPLED ||| F_QUIET) ≠ 0 ∨
          ring ≠ nowSlot ∨ floor = 0) := by
  simp only [pointBad, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc]

theorem sampledBad_iff (flags : Nat) (now fin : Int) :
    sampledBad flags now fin = true ↔
      flags &&& F_SAMPLED ≠ 0 ∧ (now - fin < -2 ^ 63 ∨ 2 ^ 63 ≤ now - fin ∨ now - fin < 0 ∨
        60 < now - fin) := by
  simp only [sampledBad, subOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, or_assoc,
        Int.not_le, Int.not_lt, ne_eq]

theorem quietBad_iff (ev : List Nat) (flags : Nat) (now : Int) (nowSlot maxAge : Nat) :
    quietBad ev flags now nowSlot maxAge = true ↔
      flags &&& F_QUIET ≠ 0 ∧ (now < sle ev 24 ∨ now < sle ev 16 ∨ nowSlot < le ev 32 8 ∨
        maxAge < nowSlot - le ev 32 8) := by
  simp only [quietBad, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, gt_iff_lt, or_assoc]

theorem floorMissing_iff (flags floor : Nat) :
    floorMissing flags floor = true ↔ flags &&& (F_SAMPLED ||| F_POINT) ≠ 0 ∧ floor = 0 := by
  simp only [floorMissing, Bool.and_eq_true, decide_eq_true_eq]

theorem floorUnbacked_iff (snap : List Nat) (flags floor : Nat) :
    floorUnbacked snap flags floor = true ↔
      floor ≠ 0 ∧ flags &&& (F_SAMPLED ||| F_POINT ||| F_SUPPORT) = 0 ∧
        (flags ≠ 0 ∨ (snap[107]! ≠ 1 ∧ snap[107]! ≠ 2) ∨ floor ≠ le snap 456 16) := by
  simp only [floorUnbacked, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.or_eq_false_iff,
    beq_eq_false_iff_ne, or_assoc, and_assoc, ne_eq]

theorem bandUnsupported_iff (flags : Nat) :
    bandUnsupported flags = true ↔ flags &&& (F_SAMPLED ||| F_QUIET) ≠ 0 ∧
        flags &&& F_SUPPORT = 0 := by
  simp only [bandUnsupported, Bool.and_eq_true, decide_eq_true_eq]

theorem supportBad_iff (flags : Nat) (start fin now : Int) :
    supportBad flags start fin now = true ↔
      flags &&& F_SUPPORT ≠ 0 ∧ (now < fin ∨ fin - start < -2 ^ 63 ∨ 2 ^ 63 ≤ fin - start ∨
        fin - start < 120) := by
  simp only [supportBad, subOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, or_assoc,
        Int.not_le, Int.not_lt, ne_eq]

theorem spanUnsupported_iff (flags : Nat) (start fin : Int) :
    spanUnsupported flags start fin = true ↔ flags &&& F_SUPPORT = 0 ∧ (start ≠ 0 ∨ fin ≠ 0) := by
  simp only [spanUnsupported, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

theorem staleBand_iff (ev : List Nat) (flags maxConf : Nat) :
    staleBand ev flags maxConf = true ↔
      (flags &&& F_SAMPLED ≠ 0 ∧ maxConf < max (le ev 42 2) (le ev 44 2)) ∨
        (flags &&& F_QUIET ≠ 0 ∧ maxConf < le ev 40 2) := by
  simp only [staleBand, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]

/-! ## `evidence` -/

/-- One of the sixteen refusals of `evidence` holds exactly when one of these sixteen conditions
    holds. -/
theorem refusals_any_iff (ev snap : List Nat) (nowSlot : Nat) (now : Int) (maxAge : Nat)
    (maxQuiet : Int) :
    (refusals ev snap nowSlot now maxAge maxQuiet).any id = true ↔
      (nativeQuietBad ev[7]! now (sle ev 56) maxQuiet = true ∨ le ev 46 2 ≠ 0 ∨ ev[4]! = 0 ∨
        ev[3]! < ev[4]! ∨ ev[2]! < ev[3]! ∨ le ev 8 8 = 0 ∨ nowSlot < le ev 8 8 ∨
        maxAge < nowSlot - le ev 8 8 ∨
        pointBad ev[7]! (le ev 8 8) nowSlot (le ev 64 16) = true ∨
        sampledBad ev[7]! now (sle ev 56) = true ∨ quietBad ev ev[7]! now nowSlot maxAge = true ∨
        floorMissing ev[7]! (le ev 64 16) = true ∨ floorUnbacked snap ev[7]! (le ev 64 16) = true ∨
        bandUnsupported ev[7]! = true ∨ supportBad ev[7]! (sle ev 48) (sle ev 56) now = true ∨
        spanUnsupported ev[7]! (sle ev 48) (sle ev 56) = true) := by
  simp only [refusals, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq, gt_iff_lt]

/-- A record for which one of the sixteen refusals holds is refused with `InvalidAccountData`. -/
theorem evidence_refused {ev snap : List Nat} {nowSlot : Nat} {now : Int} {maxAge maxConf : Nat}
    {maxQuiet : Int} (h : (refusals ev snap nowSlot now maxAge maxQuiet).any id = true) :
    evidence ev snap nowSlot now maxAge maxConf maxQuiet = .error INVALID_ACCOUNT_DATA := by
  simp only [evidence, h, ↓reduceIte]

/-- Otherwise a stale band is refused with `OrderStalePrice`. -/
theorem evidence_stale {ev snap : List Nat} {nowSlot : Nat} {now : Int} {maxAge maxConf : Nat}
    {maxQuiet : Int} (h0 : (refusals ev snap nowSlot now maxAge maxQuiet).any id = false)
    (h : staleBand ev ev[7]! maxConf = true) :
    evidence ev snap nowSlot now maxAge maxConf maxQuiet = .error ORDER_STALE_PRICE := by
  simp only [evidence, h0, h, Bool.false_eq_true, ↓reduceIte]

/-- An accepted record: none of the refusals, no stale band, the support of `supportOf` and the
    record's floor (none when 0). -/
theorem evidence_ok {ev snap : List Nat} {nowSlot : Nat} {now : Int} {maxAge maxConf : Nat}
    {maxQuiet : Int} {p : Option Nat × Option (Nat × Nat)}
    (h : evidence ev snap nowSlot now maxAge maxConf maxQuiet = .ok p) :
    (refusals ev snap nowSlot now maxAge maxQuiet).any id = false ∧
      staleBand ev ev[7]! maxConf = false ∧ supportOf ev = .ok p.2 ∧
      p.1 = (if le ev 64 16 = 0 then none else some (le ev 64 16)) := by
  unfold evidence at h
  split at h
  · cases h
  · rename_i h0
    split at h
    · cases h
    · rename_i hs
      split at h
      · cases h
      · rename_i sup hsup
        cases h
        exact ⟨by simpa using h0, by simpa using hs, hsup, rfl⟩

/-- What an accepted record satisfies: `0 < effective ≤ k ≤ configured`; bytes 46 and 47 are 0;
    the oldest ring slot is not 0, not after the current slot and at most `maxAge` before it; a
    sampled record's support ended at most 60 s before `now` and not after it, and its band and
    close are at most `maxConf`; a point's oldest ring slot is the current slot, it has a floor and
    its support is the point tag; a quiet record's quiet band is at most `maxConf`, its window
    ended and last moved at or before `now`, and its end slot is not after the current slot and at
    most `maxAge` before it; a supported record's support ends at or before `now` and lasts 120 s
    or more; the floor returned is the record's (none when 0). -/
theorem evidence_ok_facts {ev snap : List Nat} {nowSlot : Nat} {now : Int} {maxAge maxConf : Nat}
    {maxQuiet : Int} {p : Option Nat × Option (Nat × Nat)}
    (h : evidence ev snap nowSlot now maxAge maxConf maxQuiet = .ok p) :
    0 < ev[4]! ∧ ev[4]! ≤ ev[3]! ∧ ev[3]! ≤ ev[2]! ∧ le ev 46 2 = 0 ∧
      0 < le ev 8 8 ∧ le ev 8 8 ≤ nowSlot ∧ nowSlot - le ev 8 8 ≤ maxAge ∧
      (ev[7]! &&& F_SAMPLED ≠ 0 → 0 ≤ now - sle ev 56 ∧ now - sle ev 56 ≤ 60 ∧
        le ev 42 2 ≤ maxConf ∧ le ev 44 2 ≤ maxConf) ∧
      (ev[7]! &&& F_POINT ≠ 0 → le ev 8 8 = nowSlot ∧ le ev 64 16 ≠ 0 ∧
        p.2 = some (2 ^ 32 - 1, 2 ^ 32 - 1)) ∧
      (ev[7]! &&& F_QUIET ≠ 0 → le ev 40 2 ≤ maxConf ∧ sle ev 24 ≤ now ∧ sle ev 16 ≤ now ∧
        le ev 32 8 ≤ nowSlot ∧ nowSlot - le ev 32 8 ≤ maxAge) ∧
      (ev[7]! &&& F_SUPPORT ≠ 0 → sle ev 56 ≤ now ∧ 120 ≤ sle ev 56 - sle ev 48) ∧
      p.1 = (if le ev 64 16 = 0 then none else some (le ev 64 16)) := by
  obtain ⟨h0, hs, hsup, hp⟩ := evidence_ok h
  have hn := (not_congr (refusals_any_iff ev snap nowSlot now maxAge maxQuiet)).mp
    (by rw [h0]; exact Bool.false_ne_true)
  simp only [not_or] at hn
  obtain ⟨-, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, -, -, -, n15, -⟩ := hn
  have hs' := (not_congr (staleBand_iff ev ev[7]! maxConf)).mp
      (by rw [hs]; exact Bool.false_ne_true)
  refine ⟨by omega, by omega, by omega, by simpa using n2, by omega, by omega, by omega, ?_, ?_, ?_,
    ?_, hp⟩
  · intro hf
    rw [sampledBad_iff] at n10
    have := (not_and.mp n10) hf
    simp only [not_or, Int.not_lt, Int.not_le] at this
    refine ⟨this.2.2.1, this.2.2.2, ?_, ?_⟩
    · exact Classical.byContradiction fun hc => hs' (Or.inl ⟨hf, by omega⟩)
    · exact Classical.byContradiction fun hc => hs' (Or.inl ⟨hf, by omega⟩)
  · intro hf
    rw [pointBad_iff] at n9
    have := (not_and.mp n9) hf
    simp only [not_or, Decidable.not_not, ne_eq] at this
    refine ⟨this.2.1, this.2.2, ?_⟩
    simp only [supportOf, hf, ne_eq, not_false_eq_true, ↓reduceIte, Except.ok.injEq] at hsup
    exact hsup.symm
  · intro hf
    rw [quietBad_iff] at n11
    have := (not_and.mp n11) hf
    simp only [not_or, Int.not_lt, Nat.not_lt] at this
    refine ⟨?_, this.1, this.2.1, this.2.2.1, this.2.2.2⟩
    exact Classical.byContradiction fun hc => hs' (Or.inr ⟨hf, by omega⟩)
  · intro hf
    rw [supportBad_iff] at n15
    have := (not_and.mp n15) hf
    simp only [not_or, Int.not_lt, Int.not_le] at this
    exact ⟨this.1, this.2.2.2⟩

/-! ## `snapshot_matches` -/

theorem converterPoint_iff (src : Nat) (converter : Bool) :
    converterPoint src converter = true ↔ converter = true ∧ src = 7 := by
  simp only [converterPoint, Bool.and_eq_true, beq_iff_eq]

theorem floorDiffers_iff (src evFloor sFloor : Nat) (converter : Bool) :
    floorDiffers src evFloor sFloor converter = true ↔
      (converter = true ∨ src = 6 ∨ src = 7 ∨ evFloor ≠ 0) ∧ sFloor ≠ evFloor := by
  simp only [floorDiffers, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    or_assoc]

theorem sampledDiffers_iff (src flags : Nat) (converter : Bool) :
    sampledDiffers src flags converter = true ↔
      converter = false ∧ ((src = 6 ∧ flags &&& F_SAMPLED = 0) ∨
          (src ≠ 6 ∧ flags &&& F_SAMPLED ≠ 0)) := by
  unfold sampledDiffers
  by_cases h1 : src = 6 <;> by_cases h2 : flags &&& F_SAMPLED =
      0 <;> cases converter <;> simp [h1, h2]

theorem pointDiffers_iff (src flags : Nat) :
    pointDiffers src flags = true ↔
      (src = 7 ∧ flags &&& F_POINT = 0) ∨ (src ≠ 7 ∧ flags &&& F_POINT ≠ 0) := by
  unfold pointDiffers
  by_cases h1 : src = 7 <;> by_cases h2 : flags &&& F_POINT = 0 <;> simp [h1, h2]

/-- One of the fourteen refusals of `snapshot_matches` holds exactly when one of these fourteen
    conditions holds. -/
theorem snapshotRefusals_any_iff (s ev : List Nat) (revision slot : Nat) (converter : Bool) :
    (snapshotRefusals s ev revision slot converter).any id = true ↔
      (converterPoint s[107]! converter = true ∨
        floorDiffers s[107]! (le ev 64 16) (le s 456 16) converter = true ∨
        le s 96 8 ≠ revision ∨ le s 116 8 ≠ slot ∨ s[252]! ≠ ev[3]! ∨ s[429]! ≠ ev[4]! ∨
        s[253]! ≠ ev[5]! ∨ s[254]! ≠ ev[6]! ∨ ev[4]! < s[428]! ∨
        sampledDiffers s[107]! ev[7]! converter = true ∨ pointDiffers s[107]! ev[7]! = true ∨
        le s 216 16 = 0 ∨ le s 200 16 < le s 216 16 ∨ le s 232 16 < le s 200 16) := by
  simp only [snapshotRefusals, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq, gt_iff_lt]

/-- `snapshot_matches` accepts exactly when none of its refusals holds, and otherwise refuses with
    `InvalidAccountData`. -/
theorem snapshotMatches_cases (s ev : List Nat) (revision slot : Nat) (converter : Bool) :
    (snapshotMatches s ev revision slot converter = .ok () ↔
      (snapshotRefusals s ev revision slot converter).any id = false) ∧
    (snapshotMatches s ev revision slot converter = .error INVALID_ACCOUNT_DATA ↔
      (snapshotRefusals s ev revision slot converter).any id = true) ∧
    (∀ c, snapshotMatches s ev revision slot converter = .error c → c = INVALID_ACCOUNT_DATA) := by
  unfold snapshotMatches
  cases (snapshotRefusals s ev revision slot converter).any id <;> simp

/-! ## The dual decision -/

/-- An accepted dual decision: the descriptor's answer `dual`, the record's point flag as the
    answer, the tuple `tupleValid` requires, and for a dual feed a flag byte of exactly `F_POINT`
    (a point) or `F_SUPPORT`. -/
theorem dualDecision_ok {d tuple ev : List Nat} {b : Bool} (h : dualDecision d tuple ev = .ok b) :
    ∃ dual, dualDescriptor d = .ok dual ∧ b = decide (ev[7]! &&& F_POINT ≠ 0) ∧
      tupleValid d tuple dual (decide (ev[7]! &&& F_POINT ≠ 0)) = true ∧
      (dual = true → ev[7]! = (if ev[7]! &&& F_POINT ≠ 0 then F_POINT else F_SUPPORT)) := by
  unfold dualDecision at h
  cases hd : dualDescriptor d with
  | error c => rw [hd] at h; cases h
  | ok dual =>
    rw [hd] at h
    refine ⟨dual, rfl, ?_⟩
    by_cases hc : ¬ tupleValid d tuple dual (decide (ev[7]! &&& F_POINT ≠ 0)) = true ∨
        (dual = true ∧ ev[7]! ≠ (if ev[7]! &&& F_POINT ≠ 0 then F_POINT else F_SUPPORT))
    · simp only [hc, ↓reduceIte] at h
      cases h
    · simp only [hc, ↓reduceIte, Except.ok.injEq] at h
      simp only [not_or, Decidable.not_not, not_and] at hc
      exact ⟨h.symm, hc.1, hc.2⟩

/-! ## The converter's leg -/

/-- `classicConverterLeg` refuses with `account` an account without a converter block or too
    short for the block's configuration and its snapshot. -/
theorem classicConverterLeg_account {x : List Nat} {conv : Converter} {lp : Bool}
    (h : ∀ base, classicConverterAt x = .ok base → x.length < base + 1285 + 512) :
    classicConverterLeg x conv lp = .error .account := by
  unfold classicConverterLeg
  cases hb : classicConverterAt x with
  | error e => rfl
  | ok base =>
    have hl := h base hb
    by_cases h1 : x.length < base + 325
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte, hl]

/-- With the block in the account, `classicConverterLeg` refuses with `price` when the converter's
    lower bound is 0 or the snapshot price (u128 at 200 of the snapshot) is outside the
    converter's bounds. -/
theorem classicConverterLeg_price {x : List Nat} {conv : Converter} {lp : Bool} {base : Nat}
    (hb : classicConverterAt x = .ok base) (hl : base + 1285 + 512 ≤ x.length)
    (hp : conv.lower = 0 ∨ le ((x.drop (base + 1285)).take 512) 200 16 < conv.lower ∨
      conv.upper < le ((x.drop (base + 1285)).take 512) 200 16) :
    classicConverterLeg x conv lp = .error .price := by
  unfold classicConverterLeg
  rw [hb]
  have h1 : ¬ x.length < base + 325 := by omega
  have h2 : ¬ x.length < base + 1285 + 512 := by omega
  simp only [h1, h2, ↓reduceIte, gt_iff_lt]
  rw [if_pos hp]

/-- An accepted leg: the converter block and its snapshot are in the account, the converter's
    lower bound is not 0 and the snapshot price is between its bounds; the leg is that price, the
    cap, the configuration revision, the snapshot's publish time, confidence and dispersion, and
    the economic-floor flag. -/
theorem classicConverterLeg_ok {x : List Nat} {conv : Converter} {lp : Bool} {l : Leg}
    (h : classicConverterLeg x conv lp = .ok l) :
    ∃ base, classicConverterAt x = .ok base ∧ base + 1285 + 512 ≤ x.length ∧
      conv.lower ≠ 0 ∧ conv.lower ≤ le ((x.drop (base + 1285)).take 512) 200 16 ∧
      le ((x.drop (base + 1285)).take 512) 200 16 ≤ conv.upper ∧
      l = { point := le ((x.drop (base + 1285)).take 512) 200 16,
            cap := if lp then 2 ^ 128 - 1 else sampledPositionCap conv.floor,
            configRevision := le ((x.drop base).take 325) 304 8,
            publishTime := sle ((x.drop (base + 1285)).take 512) 132,
            confidenceBps := le ((x.drop (base + 1285)).take 512) 248 2,
            dispersionBps := le ((x.drop (base + 1285)).take 512) 250 2,
            economicFloor := (((x.drop (base + 1285)).take 512)[107]! == 1 ||
              ((x.drop (base + 1285)).take 512)[107]! == 2) && x[CONVERTER_EV_FLAGS]! == 0 } := by
  unfold classicConverterLeg at h
  cases hb : classicConverterAt x with
  | error e => rw [hb] at h; cases h
  | ok base =>
    rw [hb] at h
    by_cases h1 : x.length < base + 325
    · simp only [h1, ↓reduceIte] at h; cases h
    by_cases h2 : x.length < base + 1285 + 512
    · simp only [h1, h2, ↓reduceIte] at h; cases h
    simp only [h1, h2, ↓reduceIte, gt_iff_lt] at h
    by_cases hp : conv.lower = 0 ∨ le ((x.drop (base + 1285)).take 512) 200 16 < conv.lower ∨
        conv.upper < le ((x.drop (base + 1285)).take 512) 200 16
    · rw [if_pos hp] at h; cases h
    rw [if_neg hp] at h
    simp only [Except.ok.injEq] at h
    simp only [not_or, Nat.not_lt] at hp
    exact ⟨base, rfl, by omega, hp.1, hp.2.1, hp.2.2, h.symm⟩

/-! ## The degraded publication's converter -/

/-- One of the seventeen refusals of `degraded_converter` holds exactly when one of these
    seventeen conditions holds (`c` the converter block's start, `cs` its snapshot). -/
theorem degradedRefusals_any_iff (x : List Nat) (c : Nat) (cs feed : List Nat)
    (publicationSlot carriedSlot maxAge : Nat) (quoteMint : List Nat) :
    (degradedRefusals x c cs feed publicationSlot carriedSlot maxAge quoteMint).any id = true ↔
      (cs.take 8 ≠ SNAPSHOT_MAGIC ∨ (x.drop (c + 16)).take 32 = List.replicate 32 0 ∨
        (x.drop (c + 16)).take 32 ≠ feed ∨ (cs.drop 16).take 32 ≠ (x.drop (c + 16)).take 32 ∨
        cs[104]! ≠ 0 ∨ cs[107]! = 7 ∨ le cs 96 8 = 0 ∨ publicationSlot < le cs 116 8 ∨
        maxAge < carriedSlot - le cs 116 8 ∨ le cs 116 8 < le cs 164 8 ∨
        le x (c + 701) 8 < le cs 164 8 ∨ le cs 124 8 < le cs 116 8 ∨ le cs 456 16 = 0 ∨
        (x.drop (c + 80)).take 32 ≠ quoteMint ∨ le cs 216 16 = 0 ∨
        le cs 200 16 < le cs 216 16 ∨ le cs 232 16 < le cs 200 16) := by
  simp only [degradedRefusals, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true,
    decide_eq_true_eq, gt_iff_lt]

/-- Without a converter block, `degradedConverter` refuses with the block's refusal. -/
theorem degradedConverter_no_block {x feed quoteMint : List Nat} {ps carried maxAge e : Nat}
    (hb : classicConverterAt x = .error e) :
    degradedConverter x feed ps carried maxAge quoteMint = .error e := by
  unfold degradedConverter
  rw [hb]

/-- With a converter block at `c` but no 512-byte converter snapshot at `c + 1285`,
    `degradedConverter` refuses with `InvalidAccountData`. -/
theorem degradedConverter_no_snapshot {x feed quoteMint : List Nat} {ps carried maxAge c : Nat}
    (hb : classicConverterAt x = .ok c) (hl : x.length < c + 1285 + 512) :
    degradedConverter x feed ps carried maxAge quoteMint = .error INVALID_ACCOUNT_DATA := by
  unfold degradedConverter
  rw [hb]
  simp only [hl, ↓reduceIte]

/-- With the block and its snapshot in the account, `degradedConverter` refuses with
    `InvalidAccountData` when one of the seventeen refusals holds. -/
theorem degradedConverter_refused {x feed quoteMint : List Nat} {ps carried maxAge c : Nat}
    (hb : classicConverterAt x = .ok c) (hl : c + 1285 + 512 ≤ x.length)
    (hr : (degradedRefusals x c ((x.drop (c + 1285)).take 512) feed ps carried maxAge
      quoteMint).any id = true) :
    degradedConverter x feed ps carried maxAge quoteMint = .error INVALID_ACCOUNT_DATA := by
  unfold degradedConverter
  rw [hb]
  have h1 : ¬ x.length < c + 1285 + 512 := by omega
  simp only [h1, ↓reduceIte, hr]

/-- An accepted degraded converter: the account holds the converter block at `c` and its 512-byte
    snapshot `cs` at `c + 1285`; none of the seventeen refusals holds; and the converter is the
    requested feed with the snapshot's revision, slot, valid-until slot, bounds and floor, without
    support. -/
theorem degradedConverter_ok {x feed quoteMint : List Nat} {ps carried maxAge : Nat}
    {conv : Converter} (h : degradedConverter x feed ps carried maxAge quoteMint = .ok conv) :
    ∃ c cs, cs = (x.drop (c + 1285)).take 512 ∧ classicConverterAt x = .ok c ∧
      c + 1285 + 512 ≤ x.length ∧
      cs.take 8 = SNAPSHOT_MAGIC ∧ (x.drop (c + 16)).take 32 ≠ List.replicate 32 0 ∧
      (x.drop (c + 16)).take 32 = feed ∧ (cs.drop 16).take 32 = feed ∧ cs[104]! = 0 ∧
      cs[107]! ≠ 7 ∧ le cs 96 8 ≠ 0 ∧ le cs 116 8 ≤ ps ∧ carried - le cs 116 8 ≤ maxAge ∧
      le cs 164 8 ≤ le cs 116 8 ∧ le cs 164 8 ≤ le x (c + 701) 8 ∧ le cs 116 8 ≤ le cs 124 8 ∧
      le cs 456 16 ≠ 0 ∧ (x.drop (c + 80)).take 32 = quoteMint ∧ le cs 216 16 ≠ 0 ∧
      le cs 216 16 ≤ le cs 200 16 ∧ le cs 200 16 ≤ le cs 232 16 ∧
      conv = { feed := feed, revision := le cs 96 8, slot := le cs 116 8,
               validUntil := le cs 124 8, lower := le cs 216 16, upper := le cs 232 16,
               floor := le cs 456 16, support := none } := by
  unfold degradedConverter at h
  cases hb : classicConverterAt x with
  | error e => rw [hb] at h; cases h
  | ok c =>
    rw [hb] at h
    by_cases h1 : x.length < c + 1285 + 512
    · simp only [h1, ↓reduceIte] at h; cases h
    simp only [h1, ↓reduceIte] at h
    cases hr : (degradedRefusals x c ((x.drop (c + 1285)).take 512) feed ps carried maxAge
        quoteMint).any id with
    | true => simp only [hr, ↓reduceIte] at h; try cases h
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      simp only [degradedRefusals, List.any_cons, List.any_nil, id_eq, Bool.or_false,
        Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, ne_eq, Decidable.not_not,
        Nat.not_lt] at hr
      obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := hr
      refine ⟨c, _, rfl, rfl, by omega, a1, a2, a3, a4.trans a3, a5, a6, a7, a8, a9, a10, a11,
        a12, a13, a14, a15, a16, a17, ?_⟩
      rw [← h, a3]

/-! ## The oldest contributor ring slot -/

/-- The ring of the row starting at `o`: 544 bytes at `o + 400`. -/
def ringAt (x : List Nat) (o : Nat) : List Nat := (x.drop (o + 400)).take 544

/-- The ring's newest slot (u64 at 64 of the ring). -/
def ringNewest (x : List Nat) (o : Nat) : Nat := le (ringAt x o) 64 8

/-- The ring's source bit: `2 ^ i` for its index `i` (byte 48 of the ring) below 64, else 0. -/
def ringBit (x : List Nat) (o : Nat) : Nat :=
  if (ringAt x o)[48]! < 64 then 2 ^ (ringAt x o)[48]! else 0

theorem ringSlotStep_eq (x : List Nat) (mask nowSlot : Nat) (st : Nat × Nat × Nat) (o : Nat) :
    ringSlotStep x mask nowSlot st o =
      if mask &&& ringBit x o = 0 then .ok (st.1, min st.2.1 (ringNewest x o), st.2.2)
      else if st.1 &&& ringBit x o ≠ 0 ∨ (ringAt x o).take 8 ≠ RING_MAGIC ∨ ringNewest x o = 0 ∨
          ringNewest x o > nowSlot then .error INVALID_ACCOUNT_DATA
      else .ok (st.1 ||| ringBit x o, min st.2.1 (ringNewest x o), min st.2.2 (ringNewest x o)) :=
  rfl

/-- A contributing row (its bit in the mask) is refused with `InvalidAccountData` when its bit was
    already seen, its ring does not open with `MIMIRRNG`, or its newest slot is 0 or after
    `nowSlot`. -/
theorem ringSlotStep_refuses {x : List Nat} {mask nowSlot : Nat} {st : Nat × Nat × Nat} {o : Nat}
    (hc : mask &&& ringBit x o ≠ 0)
    (hr : st.1 &&& ringBit x o ≠ 0 ∨ (ringAt x o).take 8 ≠ RING_MAGIC ∨ ringNewest x o = 0 ∨
      nowSlot < ringNewest x o) :
    ringSlotStep x mask nowSlot st o = .error INVALID_ACCOUNT_DATA := by
  rw [ringSlotStep_eq, if_neg hc, if_pos hr]

/-- With the rows before row `o` accepted (state `st`) and the row `o` refused, the rows' fold
    refuses with the row's refusal. -/
theorem ringSlotFold_refuses {x : List Nat} {mask nowSlot c : Nat} {pre post : List Nat} {o : Nat}
    {init st : Nat × Nat × Nat}
    (hpre : pre.foldlM (ringSlotStep x mask nowSlot) init = .ok st)
    (hrow : ringSlotStep x mask nowSlot st o = .error c) :
    (pre ++ o :: post).foldlM (ringSlotStep x mask nowSlot) init = .error c := by
  rw [List.foldlM_append, hpre]
  show (o :: post).foldlM (ringSlotStep x mask nowSlot) st = .error c
  rw [List.foldlM_cons, hrow]
  rfl

/-- An accepted fold of the rows: the minimum newest slot of all rows is at most the start's and
    each row's newest slot; each contributing row (bit in the mask) has a `MIMIRRNG` ring whose
    newest slot is not 0, not after `nowSlot`, and at least the minimum over the contributing rows,
    which is at most the start's. -/
theorem ringSlotFold_ok {x : List Nat} {mask nowSlot : Nat} :
    ∀ (rows : List Nat) (st st' : Nat × Nat × Nat),
      rows.foldlM (ringSlotStep x mask nowSlot) st = .ok st' →
      st'.2.1 ≤ st.2.1 ∧ st'.2.2 ≤ st.2.2 ∧
      ∀ o ∈ rows, st'.2.1 ≤ ringNewest x o ∧
        (mask &&& ringBit x o ≠ 0 → (ringAt x o).take 8 = RING_MAGIC ∧ ringNewest x o ≠ 0 ∧
          ringNewest x o ≤ nowSlot ∧ st'.2.2 ≤ ringNewest x o) := by
  intro rows
  induction rows with
  | nil =>
    intro st st' h
    have h' : (Except.ok st : Except Nat (Nat × Nat × Nat)) = .ok st' := h
    injection h' with h'
    subst h'
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun o ho => by simp at ho⟩
  | cons o rest ih =>
    intro st st' h
    rw [List.foldlM_cons] at h
    cases hs : ringSlotStep x mask nowSlot st o with
    | error c => rw [hs] at h; cases h
    | ok s1 =>
      rw [hs] at h
      have h2 : rest.foldlM (ringSlotStep x mask nowSlot) s1 = .ok st' := h
      obtain ⟨i1, i2, i3⟩ := ih s1 st' h2
      rw [ringSlotStep_eq] at hs
      by_cases hc : mask &&& ringBit x o = 0
      · rw [if_pos hc] at hs
        injection hs with hs
        subst hs
        simp only at i1 i2
        refine ⟨by omega, i2, ?_⟩
        intro o' ho'
        rcases List.mem_cons.mp ho' with he | ho'
        · subst he
          exact ⟨by omega, fun h => absurd hc h⟩
        · exact i3 o' ho'
      · rw [if_neg hc] at hs
        by_cases hr : st.1 &&& ringBit x o ≠ 0 ∨ (ringAt x o).take 8 ≠ RING_MAGIC ∨
            ringNewest x o = 0 ∨ ringNewest x o > nowSlot
        · rw [if_pos hr] at hs
          cases hs
        · rw [if_neg hr] at hs
          injection hs with hs
          subst hs
          simp only at i1 i2
          simp only [not_or, ne_eq, Decidable.not_not, gt_iff_lt, Nat.not_lt] at hr
          obtain ⟨_, hm, hn0, hns⟩ := hr
          refine ⟨by omega, by omega, ?_⟩
          intro o' ho'
          rcases List.mem_cons.mp ho' with he | ho'
          · subst he
            exact ⟨by omega, fun _ => ⟨hm, hn0, hns, by omega⟩⟩
          · exact i3 o' ho'

/-- A snapshot shorter than 302 bytes (no source mask, u64 at 294) is refused with
    `InvalidInstructionData`. -/
theorem contributorRingSlot_short {x rows s : List Nat} {nowSlot : Nat} (hs : s.length < 302) :
    contributorRingSlot x rows s nowSlot = .error INVALID_INSTRUCTION_DATA := by
  unfold contributorRingSlot
  rw [if_pos hs]

/-- A refused fold of the rows is the answer. -/
theorem contributorRingSlot_fold_error {x rows s : List Nat} {nowSlot c : Nat} (hs : 302 ≤ s.length)
    (hf : rows.foldlM (ringSlotStep x (le s 294 8) nowSlot) (0, 2 ^ 64 - 1,
        2 ^ 64 - 1) = .error c) :
    contributorRingSlot x rows s nowSlot = .error c := by
  unfold contributorRingSlot
  rw [if_neg (by omega)]
  simp only [hf]

/-- After an accepted fold, the mask 0, bits seen other than the mask, or a number of bits seen
    other than the snapshot's source count (byte 252) are refused with `InvalidAccountData`. -/
theorem contributorRingSlot_mask_refused {x rows s : List Nat} {nowSlot seen all oldest : Nat}
    (hs : 302 ≤ s.length)
    (hf : rows.foldlM (ringSlotStep x (le s 294 8) nowSlot) (0, 2 ^ 64 - 1, 2 ^ 64 - 1) =
      .ok (seen, all, oldest))
    (hr : le s 294 8 = 0 ∨ seen ≠ le s 294 8 ∨ ones64 seen ≠ s[252]!) :
    contributorRingSlot x rows s nowSlot = .error INVALID_ACCOUNT_DATA := by
  unfold contributorRingSlot
  rw [if_neg (by omega)]
  simp only [hf]
  rw [if_pos hr]

/-- An accepted answer: the snapshot has its mask, the rows' fold is accepted with the bits seen
    equal to the mask (not 0) and as many as the snapshot's source count, and the answer is the
    fold's two minimum slots. -/
theorem contributorRingSlot_ok {x rows s : List Nat} {nowSlot all oldest : Nat}
    (h : contributorRingSlot x rows s nowSlot = .ok (all, oldest)) :
    302 ≤ s.length ∧ le s 294 8 ≠ 0 ∧
      rows.foldlM (ringSlotStep x (le s 294 8) nowSlot) (0, 2 ^ 64 - 1, 2 ^ 64 - 1) =
        .ok (le s 294 8, all, oldest) ∧ ones64 (le s 294 8) = s[252]! := by
  unfold contributorRingSlot at h
  by_cases hs : s.length < 302
  · rw [if_pos hs] at h; cases h
  rw [if_neg hs] at h
  cases hf : rows.foldlM (ringSlotStep x (le s 294 8) nowSlot) (0, 2 ^ 64 - 1, 2 ^ 64 - 1) with
  | error c => simp only [hf] at h; cases h
  | ok st =>
    obtain ⟨seen, a, o⟩ := st
    simp only [hf] at h
    by_cases hr : le s 294 8 = 0 ∨ seen ≠ le s 294 8 ∨ ones64 seen ≠ s[252]!
    · rw [if_pos hr] at h; cases h
    rw [if_neg hr] at h
    injection h with h
    injection h with h1 h2
    subst h1; subst h2
    simp only [not_or, ne_eq, Decidable.not_not] at hr
    obtain ⟨h0, hseen, hcount⟩ := hr
    subst hseen
    exact ⟨by omega, h0, rfl, hcount⟩

end RealSpec.OracleEvidence
