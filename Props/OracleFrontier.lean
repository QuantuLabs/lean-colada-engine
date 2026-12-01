/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OracleFrontier

/-!
# Properties of the frontier specification

Properties of the frontier specification (`Spec/OracleFrontier.lean`): each check accepts
exactly when its rules hold, and refuses with the first rule that fails in the order of the code;
what a block that `validate_frontier` accepts guarantees to its readers (an F1 block decodes, its
kinds and fields carry the rules; an O1 block decodes and names one of five bits; the witness
index); the reader dispatch and the deep slots.

Rust source: `oracle/frontier.rs` under `programs/engine/src` at commit edba36ea, as
`Spec.OracleFrontier` gives it.

Proven on the specification only; `Headline.OracleFrontier` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.OracleFrontier

/-! ## The rule check -/

theorem need_bind (b : Bool) (r : Rule) (f : Unit → Except Rule Unit) :
    (need b r >>= f) = if b then f () else .error r := by
  cases b <;> rfl

theorem need_ok (b : Bool) (r : Rule) : need b r = .ok () ↔ b = true := by
  cases b <;> simp [need]

theorem need_bind_ok (b : Bool) (r : Rule) (f : Unit → Except Rule Unit) :
    (need b r >>= f) = .ok () ↔ b = true ∧ f () = .ok () := by
  rw [need_bind]; cases b <;> simp

theorem need_bind_unit (b : Bool) (r : Rule) :
    (need b r >>= fun _ => Except.ok ()) = need b r := by
  cases b <;> rfl

/-- A chain of rule checks answers the first rule whose condition is false, or `ok`. -/
def firstFail : List (Bool × Rule) → Except Rule Unit
  | [] => .ok ()
  | (b, r) :: cs => need b r >>= fun _ => firstFail cs

theorem firstFail_ok_iff (cs : List (Bool × Rule)) :
    firstFail cs = .ok () ↔ ∀ c ∈ cs, c.1 = true := by
  induction cs with
  | nil => simp [firstFail]
  | cons c cs ih =>
    obtain ⟨b, r⟩ := c
    simp only [firstFail, need_bind_ok, ih, List.mem_cons, forall_eq_or_imp]

/-- The chain refuses with a rule exactly when that rule's condition is false and every
    condition before it is true. -/
theorem firstFail_error_iff (cs : List (Bool × Rule)) (r : Rule) :
    firstFail cs = .error r ↔
      ∃ i, ∃ h : i < cs.length, cs[i].1 = false ∧ cs[i].2 = r ∧
        ∀ j (hj : j < i), cs[j].1 = true := by
  induction cs with
  | nil => simp [firstFail]
  | cons c cs ih =>
    obtain ⟨b, r'⟩ := c
    cases b
    · simp only [firstFail, need_bind, Bool.false_eq_true, ↓reduceIte, Except.error.injEq]
      constructor
      · intro e; exact ⟨0, by simp, rfl, e, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      · rintro ⟨i, hi, hb, hr, hj⟩
        cases i with
        | zero => exact hr
        | succ i => exact absurd (hj 0 (Nat.succ_pos i)) (by simp)
    · simp only [firstFail, need_bind, ↓reduceIte, ih]
      constructor
      · rintro ⟨i, hi, hb, hr, hj⟩
        refine ⟨i + 1, by simp; omega, hb, hr, fun j hj' => ?_⟩
        cases j with
        | zero => rfl
        | succ j => exact hj j (by omega)
      · rintro ⟨i, hi, hb, hr, hj⟩
        cases i with
        | zero => exact absurd hb (by simp)
        | succ i =>
          exact ⟨i, by simp at hi; omega, hb, hr, fun j hj' => hj (j + 1) (by omega)⟩

/-! ## The rules of each check, in the order of the code -/

/-- The kind codes that `validate_f1` reads: the first `n` nibbles, `n` the count at byte 185. -/
def codes (l : List Nat) : List Nat := (nibbles l).take l[185]!

/-- What the kind loop of `validate_f1` gathers over them. -/
def acc (l : List Nat) : Acc := scan (codes l)

/-- The rules of `validate_f1` before its last one, in order, each with its condition. -/
def f1Checks (l : List Nat) : List (Bool × Rule) :=
  [(decide (l[187]! = 0), .reserved),
   (decide (l[186]! ≤ 1), .eligibilityCode),
   (decide (1 ≤ l[185]! ∧ l[185]! ≤ 5) && decide (l[185]! = l[252]!), .count),
   (zero ((nibbles l).drop l[185]!), .unusedNibble),
   ((acc l).ok, .kindCode),
   (!((acc l).prep && (acc l).exec), .preparedExecution),
   (decide (0 < u16 l 172), .wireAge),
   (decide (u16 l 174 < u64 l 116) &&
      decide (u64 l 116 - u16 l 174 ≤ min (u64 l 140) (u64 l 148)), .slotLag),
   (decide (u16 l 176 = 0) || (acc l).quiet, .quietWithoutKind),
   ((decide (l[179]! = 0) && decide (l[180]! = 0)) || (acc l).sampled, .sampledWithoutKind),
   (decide (l[178]! = 0) || (acc l).quiet || (acc l).sampled, .timeWithoutKind),
   (!(decide (u32 l 156 = U32_MAX) && decide (u32 l 160 = U32_MAX)), .pointSupport),
   (if l[107]! = 5 then (!(acc l).sampled && !(acc l).ten && (acc l).nonzero, .src5Kinds)
    else ((acc l).sampled && !(acc l).ten, .src6Kinds))]

/-- `validate_f1` is the chain of its rules in the order of the code. -/
theorem validateF1_checks (l : List Nat) : validateF1 l = firstFail (f1Checks l) := by
  unfold validateF1 f1Checks acc codes
  by_cases h5 : l[107]! = 5
  · simp only [h5, ↓reduceIte, firstFail, need_bind_unit]
  · simp only [h5, ↓reduceIte, firstFail, need_bind_unit]

/-- The rules of `validate_o1`, in order. -/
def o1Checks (l : List Nat) : List (Bool × Rule) :=
  [(zero (range l 156 164) && zero (range l 174 184) && decide (l[186]! = 0) &&
      decide (l[187]! = 0), .reserved),
   (decide (l[185]! = 1) && decide (l[252]! = 1) && decide (l[429]! = 1), .count),
   (decide (0 < u16 l 172), .wireAge),
   (decide (u64 l 294 ≠ 0) && decide (u64 l 294 &&& (u64 l 294 - 1) = 0) &&
      decide (u64 l 294 < 32), .onlybMask)]

theorem validateO1_checks (l : List Nat) : validateO1 l = firstFail (o1Checks l) := by
  unfold validateO1 o1Checks
  simp only [firstFail, need_bind_unit]

/-- The rules of `validate_witness`, in order. -/
def witnessChecks (w l : List Nat) : List (Bool × Rule) :=
  [(decide (w.length = WITNESS_LEN) && decide (range w 0 8 = WITNESS_MAGIC) &&
      decide (u16 w 8 = 0) && decide (u16 w 10 = WITNESS_LEN), .witnessHeader),
   (decide (w[13]! = 1) && decide (w[15]! = 0), .witnessFormat),
   (zero (range w 128 136), .witnessReserved),
   (decide (u64 w 16 = u64 l 96), .witnessRevision),
   (decide (w[14]! < 64) && decide (u64 l 294 = 2 ^ w[14]!), .witnessIndex),
   (!zero (range w 80 112) && decide (u64 w 112 ≠ 0) && decide (u64 w 120 ≠ 0),
      .witnessFields)]

theorem validateWitness_checks (w l : List Nat) :
    validateWitness w l = firstFail (witnessChecks w l) := by
  unfold validateWitness witnessChecks
  simp only [firstFail, need_bind_unit]

/-! ## Acceptance, rule by rule -/

/-- The rules of `validate_f1`, as propositions: byte 187 is 0; the eligibility code at 186 is 0
    or 1; the count `n` at 185 is 1 to 5 and equals byte 252; the nibbles after the first `n` are
    0; each of the first `n` codes has a kind; no kind is prepared (1-3) or no kind is an
    execution kind (0x81-0x83); the wire age at 172 is positive; the slot lag at 174 is below the
    slot at 116 and the slot minus the lag is at most the slots at 140 and 148; a quiet basis at
    176 needs a quiet kind (4-6); a band or close (179, 180) needs a sampled kind (9); a time lag
    at 178 needs a quiet or sampled kind; the support at 156/160 is not the point support
    (`u32::MAX` twice); on source 5 no kind is sampled or 10 and some kind is not 0, on another
    source some kind is sampled and none is 10. -/
def F1Rules (l : List Nat) : Prop :=
  l[187]! = 0 ∧ l[186]! ≤ 1 ∧ ((1 ≤ l[185]! ∧ l[185]! ≤ 5) ∧ l[185]! = l[252]!) ∧
  zero ((nibbles l).drop l[185]!) = true ∧ (acc l).ok = true ∧
  ((acc l).prep = false ∨ (acc l).exec = false) ∧
  0 < u16 l 172 ∧
  (u16 l 174 < u64 l 116 ∧ u64 l 116 - u16 l 174 ≤ min (u64 l 140) (u64 l 148)) ∧
  (u16 l 176 = 0 ∨ (acc l).quiet = true) ∧
  ((l[179]! = 0 ∧ l[180]! = 0) ∨ (acc l).sampled = true) ∧
  ((l[178]! = 0 ∨ (acc l).quiet = true) ∨ (acc l).sampled = true) ∧
  (u32 l 156 ≠ U32_MAX ∨ u32 l 160 ≠ U32_MAX) ∧
  (if l[107]! = 5 then ((acc l).sampled = false ∧ (acc l).ten = false) ∧ (acc l).nonzero = true
   else (acc l).sampled = true ∧ (acc l).ten = false)

/-- `validate_f1` accepts exactly when its rules hold. -/
theorem validateF1_ok_iff (l : List Nat) : validateF1 l = .ok () ↔ F1Rules l := by
  rw [validateF1_checks, firstFail_ok_iff]
  unfold f1Checks F1Rules
  by_cases h5 : l[107]! = 5
  · simp only [if_pos h5]
    simp [and_assoc, or_assoc]
  · simp only [if_neg h5]
    simp [and_assoc, or_assoc]

/-- The rules of `validate_o1`: bytes 156..164 and 174..184 are 0, the eligibility byte 186 and
    byte 187 are 0, the counts at 185, 252 and 429 are 1, the wire age at 172 is positive, and the
    mask at 294 has exactly one bit set, below 32. -/
def O1Rules (l : List Nat) : Prop :=
  zero (range l 156 164) = true ∧ zero (range l 174 184) = true ∧ l[186]! = 0 ∧
  l[187]! = 0 ∧ l[185]! = 1 ∧ l[252]! = 1 ∧ l[429]! = 1 ∧ 0 < u16 l 172 ∧
  u64 l 294 ≠ 0 ∧ u64 l 294 &&& (u64 l 294 - 1) = 0 ∧ u64 l 294 < 32

theorem validateO1_ok_iff (l : List Nat) : validateO1 l = .ok () ↔ O1Rules l := by
  rw [validateO1_checks, firstFail_ok_iff]
  simp only [o1Checks, O1Rules, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- The rules of `validate_witness`: the witness is 136 bytes, starts with `MIMIROBW`, then the
    u16 0 and the u16 136; byte 13 is 1 and byte 15 is 0; bytes 128..136 are 0; its revision at 16
    is the snapshot's at 96; its index at 14 is below 64 and the snapshot's mask at 294 is
    `2^index`; bytes 80..112 are not all 0, and the u64 at 112 and at 120 are not 0. -/
def WitnessRules (w l : List Nat) : Prop :=
  w.length = WITNESS_LEN ∧ range w 0 8 = WITNESS_MAGIC ∧ u16 w 8 = 0 ∧
  u16 w 10 = WITNESS_LEN ∧ w[13]! = 1 ∧ w[15]! = 0 ∧ zero (range w 128 136) = true ∧
  u64 w 16 = u64 l 96 ∧ w[14]! < 64 ∧ u64 l 294 = 2 ^ w[14]! ∧
  zero (range w 80 112) = false ∧ u64 w 112 ≠ 0 ∧ u64 w 120 ≠ 0

theorem validateWitness_ok_iff (w l : List Nat) :
    validateWitness w l = .ok () ↔ WitnessRules w l := by
  rw [validateWitness_checks, firstFail_ok_iff]
  simp only [witnessChecks, WitnessRules, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    and_assoc]

/-- `Result::is_ok` of an answer. -/
theorem isOk_iff (x : Except Rule Unit) : isOk x = true ↔ x = .ok () := by
  cases x with
  | error r => simp [isOk]
  | ok u => cases u; simp [isOk]

/-- `validate_frontier` refuses `not-fresh` when the snapshot is not 512 bytes or byte 104 is
    not 0. -/
theorem validateFrontier_notFresh (l : List Nat) (h : ¬ (l.length = 512 ∧ l[104]! = 0)) :
    validateFrontier l = .error .notFresh := by
  unfold validateFrontier
  have hb : (decide (l.length = 512) && decide (l[104]! = 0)) = false := by simpa using h
  rw [need_bind, hb]
  simp

/-- `validate_frontier` accepts exactly a fresh 512-byte snapshot (byte 104 is 0) that, by
    source (byte 107), on sources 5 and 6 has a zero block (on source 6 with a zero floor at
    456..472) or an F1 tag with `validate_f1` accepting; on source 1 a zero block or an O1 tag with
    `validate_o1` accepting; on source 7 a zero block; any other source is accepted. -/
theorem validateFrontier_ok_iff (l : List Nat) :
    validateFrontier l = .ok () ↔
      l.length = 512 ∧ l[104]! = 0 ∧
      (if l[107]! = 5 ∨ l[107]! = 6 then
        (zero (range l 156 188) = true ∧ (l[107]! ≠ 6 ∨ zero (range l 456 472) = true)) ∨
        (zero (range l 156 188) = false ∧ l[184]! = TAG_F1 ∧ validateF1 l = .ok ())
      else if l[107]! = 1 then
        zero (range l 156 188) = true ∨
        (zero (range l 156 188) = false ∧ l[184]! = TAG_O1 ∧ validateO1 l = .ok ())
      else if l[107]! = 7 then zero (range l 156 188) = true
      else True) := by
  unfold validateFrontier
  rw [need_bind_ok]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  apply and_congr_right; intro _; apply and_congr_right; intro _
  by_cases h56 : l[107]! = 5 ∨ l[107]! = 6
  · simp only [if_pos h56]
    cases hz : zero (range l 156 188)
    · simp [need_bind_ok]
    · simp [need_ok]
  · simp only [if_neg h56]
    by_cases h1 : l[107]! = 1
    · simp only [if_pos h1]
      cases hz : zero (range l 156 188)
      · simp [need_bind_ok]
      · simp
    · simp only [if_neg h1]
      by_cases h7 : l[107]! = 7
      · simp only [if_pos h7, need_ok, iff_self]
      · simp only [if_neg h7]

/-- The rules of `validate_frontier`, in order: freshness, then by source (byte 107) the floor
    rule of a zero block on sources 5 and 6, or the tag and the rules of `validate_f1`; on source 1
    nothing for a zero block, or the tag and the rules of `validate_o1`; on source 7 the zero
    block; nothing on another source. -/
def frontierChecks (l : List Nat) : List (Bool × Rule) :=
  (decide (l.length = 512) && decide (l[104]! = 0), .notFresh) ::
  (if l[107]! = 5 ∨ l[107]! = 6 then
    (if zero (range l 156 188) then
      [(decide (l[107]! ≠ 6) || zero (range l 456 472), .floorWithoutFrontier)]
     else (decide (l[184]! = TAG_F1), .tag) :: f1Checks l)
  else if l[107]! = 1 then
    (if zero (range l 156 188) then [] else (decide (l[184]! = TAG_O1), .tag) :: o1Checks l)
  else if l[107]! = 7 then [(zero (range l 156 188), .pointBlock)]
  else [])

/-- `validate_frontier` is the chain of its rules: it refuses with a rule exactly when that rule's
    condition is false and every earlier one holds (`firstFail_error_iff`). -/
theorem validateFrontier_checks (l : List Nat) :
    validateFrontier l = firstFail (frontierChecks l) := by
  unfold validateFrontier frontierChecks
  rw [validateF1_checks, validateO1_checks]
  by_cases h56 : l[107]! = 5 ∨ l[107]! = 6
  · simp only [if_pos h56]
    cases zero (range l 156 188) <;>
      simp only [Bool.false_eq_true, ↓reduceIte, firstFail, need_bind_unit]
  · simp only [if_neg h56]
    by_cases h1 : l[107]! = 1
    · simp only [if_pos h1]
      cases zero (range l 156 188) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, firstFail, need_bind_unit]
    · simp only [if_neg h1]
      by_cases h7 : l[107]! = 7
      · simp only [if_pos h7, firstFail, need_bind_unit]
      · simp only [if_neg h7, firstFail, need_bind_unit]

/-- A refusal of a chain names one of its rules. -/
theorem firstFail_error_mem (cs : List (Bool × Rule)) (r : Rule) (h : firstFail cs = .error r) :
    r ∈ cs.map Prod.snd := by
  induction cs with
  | nil => simp [firstFail] at h
  | cons c cs ih =>
    obtain ⟨b, r'⟩ := c
    cases b
    · simp only [firstFail, need_bind, Bool.false_eq_true, ↓reduceIte, Except.error.injEq] at h
      subst h; simp
    · simp only [firstFail, need_bind, ↓reduceIte] at h
      simp [ih h]

theorem f1Checks_notFresh (l : List Nat) : Rule.notFresh ∉ (f1Checks l).map Prod.snd := by
  unfold f1Checks
  by_cases h5 : l[107]! = 5
  · simp only [if_pos h5]; simp
  · simp only [if_neg h5]; simp

theorem o1Checks_notFresh (l : List Nat) : Rule.notFresh ∉ (o1Checks l).map Prod.snd := by
  unfold o1Checks; simp

/-- `validate_frontier` refuses `not-fresh` exactly when the snapshot is not 512 bytes or byte 104
    is not 0: no later rule is `not-fresh`. -/
theorem validateFrontier_notFresh_iff (l : List Nat) :
    validateFrontier l = .error .notFresh ↔ ¬ (l.length = 512 ∧ l[104]! = 0) := by
  refine ⟨fun h hf => ?_, validateFrontier_notFresh l⟩
  rw [validateFrontier_checks] at h
  unfold frontierChecks at h
  have hb : (decide (l.length = 512) && decide (l[104]! = 0)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hf
  rw [hb] at h
  simp only [firstFail, need_bind, ↓reduceIte] at h
  by_cases h56 : l[107]! = 5 ∨ l[107]! = 6
  · rw [if_pos h56] at h
    cases hz : zero (range l 156 188)
    · rw [hz] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hm := firstFail_error_mem _ _ h
      simp only [List.map_cons, List.mem_cons] at hm
      rcases hm with e | hm
      · cases e
      · exact f1Checks_notFresh l hm
    · rw [hz] at h
      simp only [↓reduceIte] at h
      have hm := firstFail_error_mem _ _ h
      simp at hm
  · rw [if_neg h56] at h
    by_cases h1 : l[107]! = 1
    · rw [if_pos h1] at h
      cases hz : zero (range l 156 188)
      · rw [hz] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        have hm := firstFail_error_mem _ _ h
        simp only [List.map_cons, List.mem_cons] at hm
        rcases hm with e | hm
        · cases e
        · exact o1Checks_notFresh l hm
      · rw [hz] at h
        simp [firstFail] at h
    · rw [if_neg h1] at h
      by_cases h7 : l[107]! = 7
      · rw [if_pos h7] at h
        have hm := firstFail_error_mem _ _ h
        simp at hm
      · rw [if_neg h7] at h
        simp [firstFail] at h

/-! ## The kinds of a code -/

/-- A code has a kind exactly when it is 0 to 7 or 9 to 13; among the sixteen nibble values, 8,
    14 and 15 have none. -/
theorem kindOf_none_iff (c : Nat) : kindOf c = none ↔ c = 8 ∨ 13 < c := by
  unfold kindOf
  by_cases h1 : c ≤ 7 ∨ c = 9
  · simp only [h1, ↓reduceIte, reduceCtorEq, false_iff]; omega
  · rw [if_neg h1]
    by_cases h2 : c = 10
    · simp only [h2, ↓reduceIte, reduceCtorEq, false_iff]; omega
    · rw [if_neg h2]
      by_cases h3 : c = 11
      · simp only [h3, ↓reduceIte, reduceCtorEq, false_iff]; omega
      · rw [if_neg h3]
        by_cases h4 : c = 12
        · simp only [h4, ↓reduceIte, reduceCtorEq, false_iff]; omega
        · rw [if_neg h4]
          by_cases h5 : c = 13
          · simp only [h5, ↓reduceIte, reduceCtorEq, false_iff]; omega
          · rw [if_neg h5]
            constructor
            · intro _; omega
            · intro _; rfl

/-- The value of a kind: a code 0 to 7 or 9 is its own kind, 10 is 10, 11 to 13 are the
    execution kinds 0x81 to 0x83. -/
theorem kindOf_some (c k : Nat) (h : kindOf c = some k) :
    k ≤ 7 ∨ k = 9 ∨ k = 10 ∨ (0x81 ≤ k ∧ k ≤ 0x83) := by
  unfold kindOf at h
  split at h
  · cases h; omega
  · split at h
    · cases h; omega
    · split at h
      · cases h; omega
      · split at h
        · cases h; omega
        · split at h
          · cases h; omega
          · cases h

/-- A list of codes has its kinds exactly when no code lacks one. -/
theorem mapM_none_iff (cs : List Nat) : cs.mapM kindOf = none ↔ ∃ c ∈ cs, kindOf c = none := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.mapM_cons]
    cases hk : kindOf c with
    | none => simp [hk]
    | some k =>
      cases hks : cs.mapM kindOf with
      | none => simpa [hk, hks] using ih
      | some ks => simpa [hk, hks] using ih

/-- `decode_f1` returns no record exactly when the snapshot is not 512 bytes, its tag at 184 is
    not `0x81`, or one of its first `min n 5` codes has no kind (8 or above 13). -/
theorem decodeF1_none_iff (l : List Nat) :
    decodeF1 l = none ↔
      ¬ (l.length = 512 ∧ l[184]! = TAG_F1) ∨
        ∃ c ∈ (nibbles l).take (min l[185]! 5), kindOf c = none := by
  unfold decodeF1
  by_cases hc : l.length = 512 ∧ l[184]! = TAG_F1
  · rw [if_pos hc]
    cases hm : ((nibbles l).take (min l[185]! 5)).mapM kindOf with
    | none =>
      exact ⟨fun _ => Or.inr ((mapM_none_iff _).mp hm), fun _ => rfl⟩
    | some ks =>
      constructor
      · intro e; cases e
      · rintro (h | h)
        · exact absurd hc h
        · rw [← mapM_none_iff, hm] at h; cases h
  · rw [if_neg hc]
    exact ⟨fun _ => Or.inl hc, fun _ => rfl⟩

/-- `decode_o1` returns no record exactly when the snapshot is not 512 bytes or its tag at 184 is
    not `0x82`. -/
theorem decodeO1_none_iff (l : List Nat) :
    decodeO1 l = none ↔ ¬ (l.length = 512 ∧ l[184]! = TAG_O1) := by
  unfold decodeO1
  by_cases hc : l.length = 512 ∧ l[184]! = TAG_O1
  · rw [if_pos hc]
    exact ⟨fun e => (by cases e), fun h => absurd hc h⟩
  · rw [if_neg hc]
    exact ⟨fun _ => hc, fun _ => rfl⟩

/-! ## The kind loop -/

/-- On codes that all have a kind, the loop gathers, from any state, whether some kind of each
    class is among their kinds, and keeps the `ok` flag. -/
theorem foldl_step_some (cs : List Nat) (a : Acc) (ks : List Nat)
    (h : cs.mapM kindOf = some ks) :
    cs.foldl step a =
      { prep := a.prep || ks.any (fun k => decide (1 ≤ k ∧ k ≤ 3)),
        exec := a.exec || ks.any (fun k => decide (0x81 ≤ k ∧ k ≤ 0x83)),
        quiet := a.quiet || ks.any (fun k => decide (4 ≤ k ∧ k ≤ 6)),
        sampled := a.sampled || ks.any (fun k => decide (k = 9)),
        ten := a.ten || ks.any (fun k => decide (k = 10)),
        nonzero := a.nonzero || ks.any (fun k => decide (k ≠ 0)),
        ok := a.ok } := by
  induction cs generalizing a ks with
  | nil =>
    simp only [List.mapM_nil] at h
    cases h
    cases a; simp
  | cons c cs ih =>
    rw [List.mapM_cons] at h
    cases hk : kindOf c with
    | none => simp [hk] at h
    | some k =>
      cases hks : cs.mapM kindOf with
      | none => simp [hk, hks] at h
      | some ks' =>
        simp [hk, hks] at h
        subst h
        rw [List.foldl_cons, ih (step a c) ks' hks]
        simp only [step, hk, List.any_cons, Bool.or_assoc]

/-- The `ok` flag of the loop: every code read has a kind. -/
theorem foldl_step_ok (cs : List Nat) (a : Acc) :
    (cs.foldl step a).ok = (a.ok && (cs.mapM kindOf).isSome) := by
  induction cs generalizing a with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih, List.mapM_cons]
    cases hk : kindOf c with
    | none => simp [step, hk]
    | some k =>
      cases hks : cs.mapM kindOf with
      | none => simp [step, hk, hks]
      | some ks' => simp [step, hk, hks]

theorem scan_ok_iff (cs : List Nat) : (scan cs).ok = true ↔ ∃ ks, cs.mapM kindOf = some ks := by
  unfold scan
  rw [foldl_step_ok]
  simp [Acc.init, Option.isSome_iff_exists]

theorem scan_some (cs : List Nat) (ks : List Nat) (h : cs.mapM kindOf = some ks) :
    scan cs =
      { prep := ks.any (fun k => decide (1 ≤ k ∧ k ≤ 3)),
        exec := ks.any (fun k => decide (0x81 ≤ k ∧ k ≤ 0x83)),
        quiet := ks.any (fun k => decide (4 ≤ k ∧ k ≤ 6)),
        sampled := ks.any (fun k => decide (k = 9)),
        ten := ks.any (fun k => decide (k = 10)),
        nonzero := ks.any (fun k => decide (k ≠ 0)),
        ok := true } := by
  unfold scan
  rw [foldl_step_some cs Acc.init ks h]
  simp [Acc.init]

theorem mapM_length (cs ks : List Nat) (h : cs.mapM kindOf = some ks) :
    ks.length = cs.length := by
  induction cs generalizing ks with
  | nil => simp only [List.mapM_nil] at h; cases h; rfl
  | cons c cs ih =>
    rw [List.mapM_cons] at h
    cases hk : kindOf c with
    | none => simp [hk] at h
    | some k =>
      cases hks : cs.mapM kindOf with
      | none => simp [hk, hks] at h
      | some ks' =>
        simp [hk, hks] at h
        subst h
        simp [ih ks' hks]

theorem mapM_kinds (cs ks : List Nat) (h : cs.mapM kindOf = some ks) :
    ∀ k ∈ ks, k ≤ 7 ∨ k = 9 ∨ k = 10 ∨ (0x81 ≤ k ∧ k ≤ 0x83) := by
  induction cs generalizing ks with
  | nil => simp only [List.mapM_nil] at h; cases h; simp
  | cons c cs ih =>
    rw [List.mapM_cons] at h
    cases hk : kindOf c with
    | none => simp [hk] at h
    | some k =>
      cases hks : cs.mapM kindOf with
      | none => simp [hk, hks] at h
      | some ks' =>
        simp [hk, hks] at h
        subst h
        intro x hx
        rcases List.mem_cons.mp hx with e | e
        · subst e; exact kindOf_some c x hk
        · exact ih ks' hks x e

/-! ## Byte 184 inside the block -/

theorem mem_range_of (l : List Nat) (a b i : Nat) (hab : a ≤ i) (hib : i < b)
    (hl : i < l.length) : l[i]! ∈ range l a b := by
  unfold range
  rw [List.mem_iff_getElem]
  refine ⟨i - a, by simp; omega, ?_⟩
  have e : a + (i - a) = i := by omega
  rw [getElem!_pos l i hl]
  simp only [List.getElem_take, List.getElem_drop, e]

/-- A zero block has a zero tag byte: on a 512-byte snapshot, an F1 or O1 tag at 184 means the
    block `156..188` is not zero. -/
theorem zero_block_tag (l : List Nat) (hl : l.length = 512)
    (hz : zero (range l 156 188) = true) : l[184]! = 0 := by
  unfold zero at hz
  rw [List.all_eq_true] at hz
  simpa using hz _ (mem_range_of l 156 188 184 (by omega) (by omega) (by omega))

/-! ## What a valid frontier guarantees to its readers -/

/-- On a snapshot that `validate_frontier` accepts and that has an F1 block (`has_f1`: 512
    bytes, source 5 or 6, tag `0x81`), `validate_f1` accepts. -/
theorem validateF1_of_valid (l : List Nat) (hv : validateFrontier l = .ok ())
    (hf : hasF1 l = true) : validateF1 l = .ok () := by
  unfold hasF1 at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hf
  obtain ⟨⟨hl, h56⟩, ht⟩ := hf
  have hz : zero (range l 156 188) = false := by
    cases e : zero (range l 156 188)
    · rfl
    · have := zero_block_tag l hl e; rw [ht] at this; exact absurd this (by decide)
  rw [validateFrontier_ok_iff] at hv
  obtain ⟨_, _, hv⟩ := hv
  rw [if_pos h56] at hv
  rcases hv with ⟨hz', _⟩ | ⟨_, _, h⟩
  · rw [hz] at hz'; cases hz'
  · exact h

/-- The F1 record of the specification for a snapshot `l` and the kinds `ks` of its codes: the
    fields at their offsets, the kinds then zeros up to five, `n` the count at 185, `eligible`
    when byte 186 is 1. -/
def f1Record (l : List Nat) (ks : List Nat) : F1 :=
  { support := (u32 l 156, u32 l 160), bindTag := range l 164 172, wireAge := u16 l 172,
    slotLag := u16 l 174, quietBps := u16 l 176, timeLag := l[178]!, band := l[179]!,
    close := l[180]!, kinds := ks ++ List.replicate (5 - l[185]!) 0, n := l[185]!,
    eligible := decide (l[186]! = 1) }

/-- What a valid F1 block guarantees to its readers, for the kinds `ks` of its `n` codes: there
    are `n` of them, `n` (byte 185) is 1 to 5 and equals byte 252, each kind is 0-7, 9, 10 or
    0x81-0x83, the eligibility code (186) is 0 or 1, the wire age (172) is positive, the slot lag
    (174) is below the slot at 116 and the slot minus the lag is at most the slots at 140 and 148,
    the support (156, 160) is not the point support, no kind is prepared (1-3) or no kind is an
    execution kind (0x81-0x83), a quiet basis (176) has a quiet kind (4-6), a band or close (179,
    180) has the sampled kind 9, a time lag (178) a quiet or sampled kind; on source 5 no kind is
    9 or 10 and some kind is not 0, on source 6 some kind is 9 and none is 10. -/
def F1Guarantees (l : List Nat) (ks : List Nat) : Prop :=
  ks.length = l[185]! ∧ 1 ≤ l[185]! ∧ l[185]! ≤ 5 ∧ l[185]! = l[252]! ∧
  (∀ k ∈ ks, k ≤ 7 ∨ k = 9 ∨ k = 10 ∨ (0x81 ≤ k ∧ k ≤ 0x83)) ∧
  l[186]! ≤ 1 ∧ 0 < u16 l 172 ∧ u16 l 174 < u64 l 116 ∧
  u64 l 116 - u16 l 174 ≤ min (u64 l 140) (u64 l 148) ∧
  (u32 l 156 ≠ U32_MAX ∨ u32 l 160 ≠ U32_MAX) ∧
  ((∀ k ∈ ks, ¬ (1 ≤ k ∧ k ≤ 3)) ∨ (∀ k ∈ ks, ¬ (0x81 ≤ k ∧ k ≤ 0x83))) ∧
  (u16 l 176 ≠ 0 → ∃ k ∈ ks, 4 ≤ k ∧ k ≤ 6) ∧
  ((l[179]! ≠ 0 ∨ l[180]! ≠ 0) → 9 ∈ ks) ∧
  (l[178]! ≠ 0 → (∃ k ∈ ks, 4 ≤ k ∧ k ≤ 6) ∨ 9 ∈ ks) ∧
  (l[107]! = 5 → (∀ k ∈ ks, k ≠ 9 ∧ k ≠ 10) ∧ ∃ k ∈ ks, k ≠ 0) ∧
  (l[107]! = 6 → 9 ∈ ks ∧ ∀ k ∈ ks, k ≠ 10)

/-- What a valid F1 block guarantees to its readers: on a snapshot that `validate_frontier`
    accepts and that has an F1 block, every code read has a kind, `decode_f1` returns the record
    of these kinds, and the guarantees above hold. -/
theorem f1_valid_decodes (l : List Nat) (hv : validateFrontier l = .ok ())
    (hf : hasF1 l = true) :
    ∃ ks, (codes l).mapM kindOf = some ks ∧ decodeF1 l = some (f1Record l ks) ∧
      F1Guarantees l ks := by
  have hv1 := validateF1_of_valid l hv hf
  unfold hasF1 at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hf
  obtain ⟨⟨hl, h56⟩, ht⟩ := hf
  rw [validateF1_ok_iff] at hv1
  obtain ⟨_, h186, ⟨⟨h1, h5⟩, h252⟩, _, hok, hpe, hwa, ⟨hsl, hsl'⟩, hq, hs, htl, hps, hsrc⟩ :=
    hv1
  obtain ⟨ks, hks⟩ := (scan_ok_iff (codes l)).mp hok
  have ha := scan_some (codes l) ks hks
  have hlen : ks.length = l[185]! := by
    rw [mapM_length _ _ hks]; unfold codes nibbles
    simp only [List.length_take, List.length_cons, List.length_nil]; omega
  unfold acc at hpe hq hs htl hsrc
  rw [ha] at hpe hq hs htl hsrc
  simp only [List.any_eq_true, List.any_eq_false, decide_eq_true_eq] at hpe hq hs htl hsrc
  refine ⟨ks, hks, ?_, hlen, h1, h5, h252, mapM_kinds _ _ hks, h186, hwa, hsl, hsl', hps, hpe,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold decodeF1 f1Record
    rw [if_pos ⟨hl, ht⟩, Nat.min_eq_left h5]
    have hc : (nibbles l).take l[185]! = codes l := rfl
    rw [hc, hks]
  · intro h
    rcases hq with e | e
    · exact absurd e h
    · exact e
  · intro h
    rcases hs with e | ⟨x, hx, ex⟩
    · exact absurd e (by omega)
    · subst ex; exact hx
  · intro h
    rcases htl with (e | e) | ⟨x, hx, ex⟩
    · exact absurd e h
    · exact Or.inl e
    · subst ex; exact Or.inr hx
  · intro h
    rw [if_pos h] at hsrc
    obtain ⟨⟨h9, h10⟩, hnz⟩ := hsrc
    exact ⟨fun k hk => ⟨h9 k hk, h10 k hk⟩, hnz⟩
  · intro h
    have h' : ¬ l[107]! = 5 := by omega
    rw [if_neg h'] at hsrc
    obtain ⟨⟨x, hx, ex⟩, h10⟩ := hsrc
    subst ex
    exact ⟨hx, h10⟩

set_option maxRecDepth 8000 in
/-- A mask below 32 with exactly one bit set is 1, 2, 4, 8 or 16. -/
theorem mask_one_bit (m : Nat) (h0 : m ≠ 0) (h1 : m &&& (m - 1) = 0) (h2 : m < 32) :
    m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 16 := by
  have key : ∀ v, v < 32 → v ≠ 0 → v &&& (v - 1) = 0 →
      v = 1 ∨ v = 2 ∨ v = 4 ∨ v = 8 ∨ v = 16 := by
    decide
  exact key m h2 h0 h1

/-- What a valid O1 block guarantees to its readers: on a snapshot that `validate_frontier`
    accepts, on source 1 with the O1 tag, `decode_o1` returns the bind tag at 164..172 and the
    wire age at 172, which is positive; the counts at 185, 252 and 429 are 1; the mask at 294 is
    one of the five bits 1, 2, 4, 8, 16. -/
theorem o1_valid_decodes (l : List Nat) (hv : validateFrontier l = .ok ()) (h1 : l[107]! = 1)
    (ht : l[184]! = TAG_O1) :
    decodeO1 l = some { bindTag := range l 164 172, wireAge := u16 l 172 } ∧ 0 < u16 l 172 ∧
      l[185]! = 1 ∧ l[252]! = 1 ∧ l[429]! = 1 ∧
      (u64 l 294 = 1 ∨ u64 l 294 = 2 ∨ u64 l 294 = 4 ∨ u64 l 294 = 8 ∨ u64 l 294 = 16) := by
  rw [validateFrontier_ok_iff] at hv
  obtain ⟨hl, _, hv⟩ := hv
  have hn : ¬ (l[107]! = 5 ∨ l[107]! = 6) := by omega
  rw [if_neg hn, if_pos h1] at hv
  have hz : zero (range l 156 188) = false := by
    cases e : zero (range l 156 188)
    · rfl
    · have := zero_block_tag l hl e; rw [ht] at this; exact absurd this (by decide)
  rcases hv with hz' | ⟨_, _, ho⟩
  · rw [hz] at hz'; cases hz'
  · rw [validateO1_ok_iff] at ho
    obtain ⟨_, _, _, _, c1, c2, c3, hw, m0, m1, m2⟩ := ho
    refine ⟨?_, hw, c1, c2, c3, mask_one_bit _ m0 m1 m2⟩
    unfold decodeO1
    rw [if_pos ⟨hl, ht⟩]

/-- A witness accepted against a snapshot whose O1 block `validate_o1` accepts has an index
    below 5: the mask `2^index` is below `32 = 2^5`, and `2^i` grows with `i`. -/
theorem witness_index_lt_five (w l : List Nat) (hw : validateWitness w l = .ok ())
    (ho : validateO1 l = .ok ()) : w[14]! < 5 ∧ u64 l 294 = 2 ^ w[14]! := by
  rw [validateWitness_ok_iff] at hw
  rw [validateO1_ok_iff] at ho
  obtain ⟨_, _, _, _, _, _, _, _, hi, hm, _⟩ := hw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, m2⟩ := ho
  refine ⟨Nat.lt_of_not_le fun h5 => ?_, hm⟩
  rw [hm] at m2
  have h32 : (2 : Nat) ^ 5 = 32 := rfl
  have := Nat.pow_le_pow_right (by decide : 0 < 2) h5
  omega

/-! ## The reader dispatch and the deep slots -/

/-- `deep_slots_ok` holds exactly on a fresh 512-byte snapshot of source 2 whose four u64 at
    156, 164, 172 and 180 are each not 0 and at most the slot at 116. -/
theorem deepSlotsOk_iff (l : List Nat) :
    deepSlotsOk l = true ↔
      l.length = 512 ∧ l[104]! = 0 ∧ l[107]! = 2 ∧
        ∀ i, i < 4 → u64 l (156 + 8 * i) ≠ 0 ∧ u64 l (156 + 8 * i) ≤ u64 l 116 := by
  unfold deepSlotsOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, and_assoc]

/-- `reader_block_ok` holds exactly on a 512-byte snapshot whose block 156..188 is zero, or whose
    deep slots are valid, or that has an F1 tag on source 5 or 6 or an O1 tag on source 1 and that
    `validate_frontier` accepts. -/
theorem readerBlockOk_iff (l : List Nat) :
    readerBlockOk l = true ↔
      l.length = 512 ∧ (zero (range l 156 188) = true ∨ deepSlotsOk l = true ∨
        ((((l[107]! = 5 ∨ l[107]! = 6) ∧ l[184]! = TAG_F1) ∨ (l[107]! = 1 ∧ l[184]! = TAG_O1)) ∧
          validateFrontier l = .ok ())) := by
  unfold readerBlockOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, isOk_iff, or_assoc]

/-- A block that `reader_block_ok` accepts and that has an F1 tag on source 5 or 6 is one that
    `validate_frontier` accepts: its readers get every guarantee of `f1_valid_decodes`. -/
theorem readerBlockOk_f1 (l : List Nat) (hr : readerBlockOk l = true) (hf : hasF1 l = true) :
    validateFrontier l = .ok () := by
  have hf' := hf
  unfold hasF1 at hf'
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hf'
  obtain ⟨⟨hl, h56⟩, ht⟩ := hf'
  rw [readerBlockOk_iff] at hr
  obtain ⟨_, hr⟩ := hr
  rcases hr with hz | hd | ⟨_, h⟩
  · have := zero_block_tag l hl hz; rw [ht] at this; exact absurd this (by decide)
  · rw [deepSlotsOk_iff] at hd
    obtain ⟨_, _, h2, _⟩ := hd
    omega
  · exact h

end RealSpec.OracleFrontier
