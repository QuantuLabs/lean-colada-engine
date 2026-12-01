/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OracleStored

/-!
# Properties of the stored-evidence specification

Properties of the stored-evidence specification (`Spec/OracleStored.lean`): an observation is
accepted exactly inside its age and slot bounds, a Live acceptance is also a voluntary stored
one, the freshness flag is bit 7 and reads back, and the persisted cells mean what the topology
bit and the mask say, with one encoding for each answer.

Rust source: `oracle/stored.rs` under `programs/engine/src` at commit edba36ea, as
`Spec.OracleStored` gives it.

Proven on the specification only; `Headline.OracleStored` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.OracleStored

/-! ## Age -/

/-- `age_ok` accepts exactly when the oldest component slot is not 0, not after the publication
    slot, which is not after the current slot, and the current slot is at most the policy age and
    at most the mode's cap past the oldest component slot. -/
theorem ageOk_iff (published oldest slot policyAge : Nat) (m : Mode) :
    ageOk published oldest slot policyAge m = true ↔
      oldest ≠ 0 ∧ oldest ≤ published ∧ published ≤ slot ∧
        slot ≤ oldest + policyAge ∧ slot ≤ oldest + cap m := by
  unfold ageOk ageBoundFor
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    exact ⟨h0, h1, h2, by omega, by omega⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨⟨⟨h0, h1⟩, h2⟩, by omega⟩

/-- An accepted Live observation is at most 2 slots old, a voluntary stored one at most 8. -/
theorem ageOk_cap (published oldest slot policyAge : Nat) (m : Mode)
    (h : ageOk published oldest slot policyAge m = true) :
    slot - oldest ≤ cap m ∧ slot - oldest ≤ policyAge := by
  have := (ageOk_iff published oldest slot policyAge m).mp h
  omega

theorem cap_live : cap .live = 2 := rfl
theorem cap_stored : cap .voluntaryStored = 8 := rfl

/-- What Live accepts, voluntary stored accepts. -/
theorem ageOk_live_stored (published oldest slot policyAge : Nat)
    (h : ageOk published oldest slot policyAge .live = true) :
    ageOk published oldest slot policyAge .voluntaryStored = true := by
  rw [ageOk_iff] at h ⊢
  simp only [cap] at h ⊢
  unfold LIVE_MAX_AGE_SLOTS at h
  unfold VOLUNTARY_STORED_MAX_AGE_SLOTS
  omega

/-! ## The freshness flag -/

/-- The flag of a mode reads back as that mode. -/
theorem fromFlag_flag (m : Mode) : fromFlag (flag m) = m := by
  cases m <;> rfl

/-- On a byte, the flag reads `VoluntaryStored` exactly when bit 7 is set. -/
theorem fromFlag_stored_iff (f : Nat) (hf : f < 256) :
    fromFlag f = .voluntaryStored ↔ 128 ≤ f := by
  have key : ∀ v, v < 256 → (v &&& 128 = 0 ↔ v < 128) := by
    intro v hv
    have t128 : ∀ i, (128 : Nat).testBit i = decide (7 = i) := fun i => by
      rw [show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_two_pow]
    constructor
    · intro h0
      show v < 2 ^ 7
      apply Nat.lt_pow_two_of_testBit
      intro i hi
      by_cases h7 : i = 7
      · subst h7
        have := congrArg (fun x => x.testBit 7) h0
        simp only [Nat.testBit_and, t128, decide_true, Bool.and_true, Nat.zero_testBit] at this
        exact this
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
    · intro hl
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and, t128, Nat.zero_testBit]
      by_cases h7 : i = 7
      · subst h7
        rw [Nat.testBit_lt_two_pow (show v < 2 ^ 7 from hl), Bool.false_and]
      · rw [decide_eq_false (Ne.symm h7), Bool.and_false]
  unfold fromFlag EXTENDED_FRESHNESS_FLAG
  by_cases h : f &&& 0x80 = 0
  · rw [if_pos h]
    have := (key f hf).mp h
    simp only [reduceCtorEq, false_iff]
    omega
  · rw [if_neg h]
    have : ¬ f < 128 := fun h' => h ((key f hf).mpr h')
    simp only [true_iff]
    omega

/-- On a byte, only bit 7 of the flag matters. -/
theorem fromFlag_bit7 (f g : Nat) (hf : f < 256) (hg : g < 256) (h : (128 ≤ f ↔ 128 ≤ g)) :
    fromFlag f = fromFlag g := by
  cases hF : fromFlag f <;> cases hG : fromFlag g
  · rfl
  · exact absurd (h.mpr ((fromFlag_stored_iff g hg).mp hG))
      (fun h' => by rw [(fromFlag_stored_iff f hf).mpr h'] at hF; cases hF)
  · exact absurd (h.mp ((fromFlag_stored_iff f hf).mp hF))
      (fun h' => by rw [(fromFlag_stored_iff g hg).mpr h'] at hG; cases hG)
  · rfl

/-! ## The persisted cells -/

/-- The cells of `persistedCells` once accepted, as a function of the topology bit. -/
def cellsOf (stored : Bool) (mask present : Nat) : List Bool :=
  (List.range 3).map fun c => decide (c < present) && (stored || (mask >>> c) &&& 1 != 0)

/-- The refusal rule of `persistedCells`, as a function of the topology bit. -/
abbrev refusedOf (stored : Bool) (mask present : Nat) : Prop :=
  present = 0 ∨ 3 < present ∨ mask &&& (255 - allMask present) ≠ 0 ∨
    (stored = true ∧ mask ≠ 0) ∨ (mask ≠ 0 ∧ mask = allMask present)

theorem persistedCells_eq (topology mask present : Nat) :
    persistedCells topology mask present =
      if refusedOf (storedBit topology) mask present then none
      else some (cellsOf (storedBit topology) mask present) := rfl

/-- `persisted_cells` refuses exactly on its five conditions. -/
theorem persistedCells_none_iff (topology mask present : Nat) :
    persistedCells topology mask present = none ↔ refusedOf (storedBit topology) mask present := by
  rw [persistedCells_eq]
  by_cases h : refusedOf (storedBit topology) mask present
  · simp [h]
  · simp [h]

/-- An accepted answer: three cells; cell `c` is persisted exactly when it is present and the
    topology bit is set or bit `c` of the mask is. -/
theorem persistedCells_some (topology mask present : Nat) (cells : List Bool)
    (h : persistedCells topology mask present = some cells) :
    ¬ refusedOf (storedBit topology) mask present ∧
        cells = cellsOf (storedBit topology) mask present := by
  rw [persistedCells_eq] at h
  by_cases hr : refusedOf (storedBit topology) mask present
  · rw [if_pos hr] at h; cases h
  · rw [if_neg hr] at h
    exact ⟨hr, (Option.some.inj h).symm⟩

/-- A byte mask that names no cell outside the first `present` (1 to 3) is below `2 ^ present`. -/
theorem mask_small (mask present : Nat) (hm : mask < 256) (h1 : 1 ≤ present) (h3 : present ≤ 3)
    (h : mask &&& (255 - allMask present) = 0) : mask < 2 ^ present := by
  have hall : allMask present = 2 ^ present - 1 := by unfold allMask; rw [Nat.min_eq_left h3]
  rw [hall] at h
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases h8 : i < 8
  · have k : ∀ n, n < 4 → ∀ j, j < 8 → n ≤ j → (255 - (2 ^ n - 1)).testBit j = true := by
      decide
    have := congrArg (fun x => x.testBit i) h
    simp only [Nat.testBit_and, k present (by omega) i h8 hi, Bool.and_true,
      Nat.zero_testBit] at this
    exact this
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))

set_option synthInstance.maxSize 4096 in
/-- The decision behind the statements below, on every topology bit, mask below 8 and count of
    present cells from 1 to 3. -/
theorem cells_table (s1 s2 : Bool) : ∀ p, p < 4 → ∀ m1, m1 < 8 → ∀ m2, m2 < 8 →
    (1 ≤ p ∧ ¬ refusedOf s1 m1 p ∧ ¬ refusedOf s2 m2 p ∧ cellsOf s1 m1 p = cellsOf s2 m2 p) →
    s1 = s2 ∧ m1 = m2 := by
  intro p hp m1 hm1 m2 hm2 ⟨h1, r1, r2, hc⟩
  have hp3 : p ≤ 3 := by omega
  have hall : allMask p = 2 ^ p - 1 := by unfold allMask; rw [Nat.min_eq_left hp3]
  unfold refusedOf at r1 r2
  rw [hall] at r1 r2
  suffices table : ∀ m1, m1 < 2 ^ p → ∀ m2, m2 < 2 ^ p → (s1 = true → m1 = 0) →
      (s2 = true → m2 = 0) → (m1 ≠ 0 → m1 ≠ 2 ^ p - 1) → (m2 ≠ 0 → m2 ≠ 2 ^ p - 1) →
      cellsOf s1 m1 p = cellsOf s2 m2 p → s1 = s2 ∧ m1 = m2 from
    table m1 (mask_small m1 p (by omega) h1 hp3 (by rw [hall]; omega))
      m2 (mask_small m2 p (by omega) h1 hp3 (by rw [hall]; omega))
      (fun hs => Decidable.byContradiction fun hm =>
        r1 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, hm⟩)))))
      (fun hs => Decidable.byContradiction fun hm =>
        r2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨hs, hm⟩)))))
      (fun hm he => r1 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, he⟩)))))
      (fun hm he => r2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm, he⟩)))))
      hc
  unfold cellsOf
  rcases (show p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl <;>
    cases s1 <;> cases s2 <;> decide

/-- One encoding for each answer: two accepted inputs with the same number of present cells and
    the same persisted cells have the same topology bit and the same mask. -/
theorem persistedCells_canonical (t1 t2 m1 m2 present : Nat) (hm1 : m1 < 256) (hm2 : m2 < 256)
    (cells : List Bool) (h1 : persistedCells t1 m1 present = some cells)
    (h2 : persistedCells t2 m2 present = some cells) :
    storedBit t1 = storedBit t2 ∧ m1 = m2 := by
  obtain ⟨r1, c1⟩ := persistedCells_some t1 m1 present cells h1
  obtain ⟨r2, c2⟩ := persistedCells_some t2 m2 present cells h2
  have hp1 : 1 ≤ present := by unfold refusedOf at r1; omega
  have hp3 : present ≤ 3 := by unfold refusedOf at r1; omega
  have hz1 : m1 &&& (255 - allMask present) = 0 := by unfold refusedOf at r1; omega
  have hz2 : m2 &&& (255 - allMask present) = 0 := by unfold refusedOf at r2; omega
  have s1 := mask_small m1 present hm1 hp1 hp3 hz1
  have s2 := mask_small m2 present hm2 hp1 hp3 hz2
  have h8 : 2 ^ present ≤ 8 := by
    rcases (show present = 1 ∨ present = 2 ∨ present = 3 by omega) with rfl | rfl | rfl <;> decide
  exact cells_table _ _ present (by omega) m1 (by omega) m2 (by omega) ⟨hp1,
      r1, r2, c1.symm.trans c2⟩

/-- With the topology bit set, an accepted answer has a zero mask and persists every present
    cell and no other. -/
theorem persistedCells_stored (topology mask present : Nat) (cells : List Bool)
    (hs : storedBit topology = true) (h : persistedCells topology mask present = some cells) :
    mask = 0 ∧ cells = (List.range 3).map (fun c => decide (c < present)) := by
  obtain ⟨r, hc⟩ := persistedCells_some topology mask present cells h
  rw [hs] at r hc
  have h0 : mask = 0 := by
    unfold refusedOf at r
    by_cases hm : mask = 0
    · exact hm
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hm⟩)))) r
  refine ⟨h0, ?_⟩
  rw [hc]
  unfold cellsOf
  simp

/-- Without the topology bit and with a zero mask, an accepted answer persists no cell. -/
theorem persistedCells_live (topology present : Nat) (cells : List Bool)
    (hs : storedBit topology = false) (h : persistedCells topology 0 present = some cells) :
    cells = [false, false, false] := by
  obtain ⟨-, hc⟩ := persistedCells_some topology 0 present cells h
  rw [hs] at hc
  rw [hc]
  unfold cellsOf
  simp
  decide

/-- Without the topology bit and with a non-zero mask, an accepted answer persists some present
    cell and leaves some present cell live. -/
theorem persistedCells_masked (topology mask present : Nat) (cells : List Bool) (hm : mask < 256)
    (hs : storedBit topology = false) (hne : mask ≠ 0)
    (h : persistedCells topology mask present = some cells) :
    (∃ c, c < present ∧ cells[c]! = true) ∧ (∃ c, c < present ∧ cells[c]! = false) := by
  obtain ⟨r, hc⟩ := persistedCells_some topology mask present cells h
  rw [hs] at r hc
  have hp1 : 1 ≤ present := by unfold refusedOf at r; omega
  have hp3 : present ≤ 3 := by unfold refusedOf at r; omega
  have hz : mask &&& (255 - allMask present) = 0 := by unfold refusedOf at r; omega
  have hall : mask ≠ allMask present := fun e => r (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne, e⟩))))
  have s := mask_small mask present hm hp1 hp3 hz
  subst hc
  have tbl : ∀ p, p < 4 → ∀ m, m < 8 → (1 ≤ p ∧ m < 2 ^ p ∧ m ≠ 0 ∧ m ≠ allMask p) →
      (∃ c, c < p ∧ (cellsOf false m p)[c]! = true) ∧
        (∃ c, c < p ∧ (cellsOf false m p)[c]! = false) := by
    unfold allMask cellsOf
    decide
  have h8 : 2 ^ present ≤ 8 := by
    rcases (show present = 1 ∨ present = 2 ∨ present = 3 by omega) with rfl | rfl | rfl <;> decide
  exact tbl present (by omega) mask (by omega) ⟨hp1, s, hne, hall⟩

/-! ## The raw slot -/

theorem rawSlotAt_csp (l : List Nat) (h : isCsp l = true) : rawSlotAt l = 112 := by
  simp [rawSlotAt, h]

theorem rawSlotAt_spot (l : List Nat) (h : isCsp l = false) (hs : spotSource l = true) :
    rawSlotAt l = 140 := by
  simp [rawSlotAt, h, hs]

theorem rawSlotAt_other (l : List Nat) (h : isCsp l = false) (hs : spotSource l = false) :
    rawSlotAt l = 116 := by
  simp [rawSlotAt, h, hs]

/-- `raw_slot` is refused exactly when the snapshot ends before the 8 bytes it reads. -/
theorem rawSlot_error_iff (l : List Nat) :
    (∃ c, rawSlot l = .error c) ↔ l.length < rawSlotAt l + 8 := by
  unfold rawSlot readLE
  by_cases h : rawSlotAt l + 8 ≤ l.length
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp; omega

/-- On a snapshot of at least 148 bytes, `raw_slot` is never refused. -/
theorem rawSlot_ok (l : List Nat) (h : 148 ≤ l.length) :
    rawSlot l = .ok (leValue ((l.drop (rawSlotAt l)).take 8)) := by
  have h112 : rawSlotAt l ≤ 140 := by
    unfold rawSlotAt; split
    · omega
    · split <;> omega
  unfold rawSlot readLE
  rw [if_pos (by omega)]

end RealSpec.OracleStored
