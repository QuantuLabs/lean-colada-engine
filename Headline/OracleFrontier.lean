/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleFrontier
public import Props.OracleFrontier

/-!
# Headline theorems on the extracted functions of `oracle/frontier.rs`

Headline theorems on the extracted functions of `oracle/frontier.rs`, from
`Interface.OracleFrontier` and `Props/OracleFrontier.lean`: each check answers the first rule
that fails in the order of the code, refuses with a rule exactly when it is that first failing
rule (the 25 rule names are distinct) and accepts exactly when its rules hold; what a block that
`validate_frontier` or `reader_block_ok` accepts guarantees to its readers (an F1 block decodes
and its facts carry the rules, an O1 block decodes and names one of five bits, the witness
index); the reader dispatch, the deep slots, `has_f1` and the kinds of a code.

The theorems take the `Refines` statements of `Interface.OracleFrontier` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleFrontier
open RealSpec.OracleFrontier Interface.OracleFrontier

/-- An answer of the specification is `Ok(())` in the extraction exactly when it is `ok`. -/
theorem toR_ok_iff (x : Except Rule Unit) : toR x = .Ok () ↔ x = .ok () := by
  cases x with
  | error r => simp [toR]
  | ok u => cases u; simp [toR]

theorem ok_toR_iff (x : Except Rule Unit) :
    (ok (toR x) : Result (core.result.Result Unit Str)) = ok (.Ok ()) ↔ x = .ok () := by
  rw [← toR_ok_iff]
  exact ⟨fun e => Result.ok_injective e, fun e => by rw [e]⟩

/-! ## The names of the rules are distinct -/

/-- The loop of `ByteArray.toList`: the reversed accumulator, then the bytes from `i` on. -/
theorem byteArray_toList_loop (bs : ByteArray) : ∀ (i : Nat) (r : List UInt8), i ≤ bs.size →
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  intro i r hi
  fun_induction ByteArray.toList.loop bs i r with
  | case1 i r h ih =>
    rw [ih (by omega)]
    have hi' : i < bs.data.size := h
    have hg : bs.get! i = bs.data[i] := by
      simp only [ByteArray.get!]
      exact getElem!_pos bs.data i hi'
    have hd : bs.data.toList.drop i = bs.get! i :: bs.data.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hi'), hg]
      simp
    rw [hd]; simp
  | case2 i r h =>
    have : i = bs.size := by omega
    subst this
    rw [List.drop_eq_nil_of_le (by simp)]
    simp

/-- `ByteArray.toList` lists the bytes in order. -/
theorem byteArray_toList (bs : ByteArray) : bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [byteArray_toList_loop bs 0 [] (Nat.zero_le _)]
  simp

/-- The byte values of a `&'static str` literal are the UTF-8 bytes of the string. -/
theorem toStr_bytes (s : String) (h) :
    (toStr s h).val.map (·.val) = s.toByteArray.data.toList.map UInt8.toNat := by
  simp only [toStr, Slice.from_val, byteArray_toList, List.map_map]
  exact List.map_congr_left (fun a _ => rfl)

/-- The 25 rules of `frontier.rs`. -/
def allRules : List Rule :=
  [.notFresh, .floorWithoutFrontier, .tag, .pointBlock, .reserved, .eligibilityCode, .count,
   .unusedNibble, .kindCode, .preparedExecution, .wireAge, .slotLag, .quietWithoutKind,
   .sampledWithoutKind, .timeWithoutKind, .pointSupport, .src5Kinds, .src6Kinds, .onlybMask,
   .witnessHeader, .witnessFormat, .witnessReserved, .witnessRevision, .witnessIndex,
   .witnessFields]

/-- The UTF-8 byte values of the name of a rule. -/
def nameBytes (r : Rule) : List Nat := r.name.toByteArray.data.toList.map UInt8.toNat

/-- The first rule whose name has the byte values `b`, if any. -/
def ruleOfBytes (b : List Nat) : Option Rule := allRules.find? (fun r => nameBytes r == b)

/-- Each rule is found back from the bytes of its name (decided by the kernel, over the 25
    names). -/
theorem ruleOfBytes_nameBytes (r : Rule) : ruleOfBytes (nameBytes r) = some r := by
  cases r <;> decide +kernel

/-- The `&'static str` of a rule has the bytes of its name. -/
theorem ruleStr_bytes (r : Rule) : (ruleStr r).val.map (·.val) = nameBytes r := by
  cases r <;> simp only [ruleStr, nameBytes, Rule.name, toStr_bytes]

/-- Two rules have the same `&'static str` exactly when they are the same rule. -/
theorem ruleStr_inj {r r' : Rule} : ruleStr r = ruleStr r' ↔ r = r' := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  have e1 : nameBytes r = nameBytes r' := by rw [← ruleStr_bytes, ← ruleStr_bytes, e]
  have e2 := congrArg ruleOfBytes e1
  rw [ruleOfBytes_nameBytes, ruleOfBytes_nameBytes] at e2
  exact Option.some.inj e2

/-- An answer of the specification is `Err` with the name of `r` exactly when it refuses with
    `r`. -/
theorem toR_err_iff (x : Except Rule Unit) (r : Rule) :
    toR x = .Err (ruleStr r) ↔ x = .error r := by
  cases x with
  | ok u => cases u; simp [toR]
  | error r' => simp [toR, ruleStr_inj]

theorem ok_toR_err_iff (x : Except Rule Unit) (r : Rule) :
    (ok (toR x) : Result (core.result.Result Unit Str)) = ok (.Err (ruleStr r)) ↔
      x = .error r := by
  rw [← toR_err_iff]
  exact ⟨fun e => Result.ok_injective e, fun e => by rw [e]⟩

/-! ## The checks, rule by rule -/

/-- `validate_f1` never panics on a snapshot of at least 253 bytes and answers the first rule of
    `f1Checks` (in the order of the code) whose condition is false, or `Ok(())`. -/
theorem validate_f1_rules {m : Model} (h : Refines m) (s : Slice Std.U8)
    (hs : 253 ≤ s.val.length) :
    m.validate_f1 s = ok (toR (firstFail (f1Checks (vals s.val)))) := by
  rw [h.validate_f1 s hs, validateF1_checks]

/-- `validate_f1` accepts exactly on the rules `F1Rules`. -/
theorem validate_f1_accepts {m : Model} (h : Refines m) (s : Slice Std.U8)
    (hs : 253 ≤ s.val.length) :
    m.validate_f1 s = ok (.Ok ()) ↔ F1Rules (vals s.val) := by
  rw [h.validate_f1 s hs, ok_toR_iff, validateF1_ok_iff]

/-- `validate_f1` refuses with a rule exactly when it is the first rule of `f1Checks` whose
    condition is false (`firstFail_error_iff`). -/
theorem validate_f1_refuses {m : Model} (h : Refines m) (s : Slice Std.U8)
    (hs : 253 ≤ s.val.length) (r : Rule) :
    m.validate_f1 s = ok (.Err (ruleStr r)) ↔ firstFail (f1Checks (vals s.val)) = .error r := by
  rw [validate_f1_rules h s hs, ok_toR_err_iff]

/-- `validate_o1` never panics on a snapshot of at least 430 bytes and answers the first rule of
    `o1Checks` whose condition is false, or `Ok(())`. -/
theorem validate_o1_rules {m : Model} (h : Refines m) (s : Slice Std.U8)
    (hs : 430 ≤ s.val.length) :
    m.validate_o1 s = ok (toR (firstFail (o1Checks (vals s.val)))) := by
  rw [h.validate_o1 s hs, validateO1_checks]

/-- `validate_o1` accepts exactly on the rules `O1Rules`. -/
theorem validate_o1_accepts {m : Model} (h : Refines m) (s : Slice Std.U8)
    (hs : 430 ≤ s.val.length) :
    m.validate_o1 s = ok (.Ok ()) ↔ O1Rules (vals s.val) := by
  rw [h.validate_o1 s hs, ok_toR_iff, validateO1_ok_iff]

/-- `validate_o1` refuses with a rule exactly when it is the first rule of `o1Checks` whose
    condition is false. -/
theorem validate_o1_refuses {m : Model} (h : Refines m) (s : Slice Std.U8)
    (hs : 430 ≤ s.val.length) (r : Rule) :
    m.validate_o1 s = ok (.Err (ruleStr r)) ↔ firstFail (o1Checks (vals s.val)) = .error r := by
  rw [validate_o1_rules h s hs, ok_toR_err_iff]

/-- `validate_witness` never panics on a snapshot of at least 302 bytes and answers the first
    rule of `witnessChecks` whose condition is false, or `Ok(())`. -/
theorem validate_witness_rules {m : Model} (h : Refines m) (w s : Slice Std.U8)
    (hs : 302 ≤ s.val.length) :
    m.validate_witness w s = ok (toR (firstFail (witnessChecks (vals w.val) (vals s.val)))) := by
  rw [h.validate_witness w s hs, validateWitness_checks]

/-- `validate_witness` accepts exactly on the rules `WitnessRules`. -/
theorem validate_witness_accepts {m : Model} (h : Refines m) (w s : Slice Std.U8)
    (hs : 302 ≤ s.val.length) :
    m.validate_witness w s = ok (.Ok ()) ↔ WitnessRules (vals w.val) (vals s.val) := by
  rw [h.validate_witness w s hs, ok_toR_iff, validateWitness_ok_iff]

/-- `validate_witness` refuses with a rule exactly when it is the first rule of `witnessChecks`
    whose condition is false. -/
theorem validate_witness_refuses {m : Model} (h : Refines m) (w s : Slice Std.U8)
    (hs : 302 ≤ s.val.length) (r : Rule) :
    m.validate_witness w s = ok (.Err (ruleStr r)) ↔
      firstFail (witnessChecks (vals w.val) (vals s.val)) = .error r := by
  rw [validate_witness_rules h w s hs, ok_toR_err_iff]

/-- `validate_frontier` never panics; it refuses `not-fresh` on a snapshot that is not 512
    bytes or whose byte 104 is not 0. -/
theorem validate_frontier_not_fresh {m : Model} (h : Refines m) (s : Slice Std.U8)
    (hn : ¬ ((vals s.val).length = 512 ∧ (vals s.val)[104]! = 0)) :
    m.validate_frontier s = ok (.Err (ruleStr .notFresh)) := by
  rw [h.validate_frontier, validateFrontier_notFresh _ hn]
  rfl

/-- `validate_frontier` never panics and answers the first rule of `frontierChecks` (freshness,
    then by source the floor, tag and `validate_f1` or `validate_o1` rules, or the point block)
    whose condition is false, or `Ok(())`. -/
theorem validate_frontier_rules {m : Model} (h : Refines m) (s : Slice Std.U8) :
    m.validate_frontier s = ok (toR (firstFail (frontierChecks (vals s.val)))) := by
  rw [h.validate_frontier, validateFrontier_checks]

/-- `validate_frontier` refuses with a rule exactly when it is the first rule of `frontierChecks`
    whose condition is false. -/
theorem validate_frontier_refuses {m : Model} (h : Refines m) (s : Slice Std.U8) (r : Rule) :
    m.validate_frontier s = ok (.Err (ruleStr r)) ↔
      firstFail (frontierChecks (vals s.val)) = .error r := by
  rw [validate_frontier_rules h s, ok_toR_err_iff]

/-- `validate_frontier` refuses `not-fresh` exactly on a snapshot that is not 512 bytes or whose
    byte 104 is not 0. -/
theorem validate_frontier_not_fresh_iff {m : Model} (h : Refines m) (s : Slice Std.U8) :
    m.validate_frontier s = ok (.Err (ruleStr .notFresh)) ↔
      ¬ ((vals s.val).length = 512 ∧ (vals s.val)[104]! = 0) := by
  rw [h.validate_frontier, ok_toR_err_iff, validateFrontier_notFresh_iff]

/-- `validate_frontier` accepts exactly a fresh 512-byte snapshot that, by source (byte 107), on
    sources 5 and 6 has a zero block (on source 6 with a zero floor at 456..472) or an F1 tag that
    `validate_f1` accepts, on source 1 a zero block or an O1 tag that `validate_o1` accepts, on
    source 7 a zero block; any other source is accepted. -/
theorem validate_frontier_accepts {m : Model} (h : Refines m) (s : Slice Std.U8) :
    m.validate_frontier s = ok (.Ok ()) ↔
      (vals s.val).length = 512 ∧ (vals s.val)[104]! = 0 ∧
      (if (vals s.val)[107]! = 5 ∨ (vals s.val)[107]! = 6 then
        (zero (range (vals s.val) 156 188) = true ∧
          ((vals s.val)[107]! ≠ 6 ∨ zero (range (vals s.val) 456 472) = true)) ∨
        (zero (range (vals s.val) 156 188) = false ∧ (vals s.val)[184]! = TAG_F1 ∧
          F1Rules (vals s.val))
      else if (vals s.val)[107]! = 1 then
        zero (range (vals s.val) 156 188) = true ∨
        (zero (range (vals s.val) 156 188) = false ∧ (vals s.val)[184]! = TAG_O1 ∧
          O1Rules (vals s.val))
      else if (vals s.val)[107]! = 7 then zero (range (vals s.val) 156 188) = true
      else True) := by
  rw [h.validate_frontier, ok_toR_iff, validateFrontier_ok_iff, validateF1_ok_iff,
    validateO1_ok_iff]

/-! ## What a valid frontier guarantees to its readers -/

/-- On a snapshot that `validate_frontier` accepts and that `has_f1` recognizes, `decode_f1`
    never panics and returns a record: its fields are those at their offsets, its kinds are the
    kinds `ks` of the `n` codes then zeros, and `F1Guarantees` holds (count 1 to 5 equal to byte
    252, each kind valid, eligibility code 0 or 1, positive wire age, slot lag inside the slots,
    support not the point support, never both a prepared and an execution kind, quiet basis, band,
    close and time lag backed by their kinds, the source 5 and 6 kind sets). -/
theorem f1_valid_decodes {m : Model} (h : Refines m) (s : Slice Std.U8)
    (hv : m.validate_frontier s = ok (.Ok ())) (hf : m.has_f1 s = ok true) :
    ∃ x ks, m.decode_f1 s = ok (some x) ∧ readF1 m x = f1Record (vals s.val) ks ∧
      F1Guarantees (vals s.val) ks := by
  rw [h.validate_frontier, ok_toR_iff] at hv
  rw [h.has_f1] at hf
  obtain ⟨ks, _, hd, hg⟩ :=
    RealSpec.OracleFrontier.f1_valid_decodes (vals s.val) hv (Result.ok_injective hf)
  obtain ⟨o, ho, hm⟩ := h.decode_f1 s
  rw [hd] at hm
  cases o with
  | none => cases hm
  | some x => exact ⟨x, ks, ho, by simpa using hm, hg⟩

/-- The same for a snapshot that the reader dispatch `reader_block_ok` accepts and that `has_f1`
    recognizes: `validate_frontier` accepts it, so `decode_f1` returns a record with every
    guarantee of `F1Guarantees`. -/
theorem reader_f1_decodes {m : Model} (h : Refines m) (s : Slice Std.U8)
    (hr : m.reader_block_ok s = ok true) (hf : m.has_f1 s = ok true) :
    m.validate_frontier s = ok (.Ok ()) ∧
    ∃ x ks, m.decode_f1 s = ok (some x) ∧ readF1 m x = f1Record (vals s.val) ks ∧
      F1Guarantees (vals s.val) ks := by
  have hv : m.validate_frontier s = ok (.Ok ()) := by
    have hr' := hr
    have hf' := hf
    rw [h.reader_block_ok] at hr'
    rw [h.has_f1] at hf'
    rw [h.validate_frontier, ok_toR_iff]
    exact readerBlockOk_f1 _ (Result.ok_injective hr') (Result.ok_injective hf')
  exact ⟨hv, f1_valid_decodes h s hv hf⟩

/-- On a snapshot that `validate_frontier` accepts, on source 1 with the O1 tag, `decode_o1`
    never panics and returns the bind tag at 164..172 and the wire age at 172, which is
    positive; the counts at 185, 252 and 429 are 1, and the mask at 294 is 1, 2, 4, 8 or 16. -/
theorem o1_valid_decodes {m : Model} (h : Refines m) (s : Slice Std.U8)
    (hv : m.validate_frontier s = ok (.Ok ())) (h1 : (vals s.val)[107]! = 1)
    (ht : (vals s.val)[184]! = TAG_O1) :
    ∃ x, m.decode_o1 s = ok (some x) ∧
      readO1 m x = { bindTag := range (vals s.val) 164 172, wireAge := u16 (vals s.val) 172 } ∧
      0 < (m.o1_wire_age x).val ∧
      (vals s.val)[185]! = 1 ∧ (vals s.val)[252]! = 1 ∧ (vals s.val)[429]! = 1 ∧
      (u64 (vals s.val) 294 = 1 ∨ u64 (vals s.val) 294 = 2 ∨ u64 (vals s.val) 294 = 4 ∨
        u64 (vals s.val) 294 = 8 ∨ u64 (vals s.val) 294 = 16) := by
  rw [h.validate_frontier, ok_toR_iff] at hv
  obtain ⟨hd, hw, c1, c2, c3, hm⟩ := RealSpec.OracleFrontier.o1_valid_decodes _ hv h1 ht
  obtain ⟨o, ho, hmo⟩ := h.decode_o1 s
  rw [hd] at hmo
  cases o with
  | none => cases hmo
  | some x =>
    have hx : readO1 m x =
        { bindTag := range (vals s.val) 164 172, wireAge := u16 (vals s.val) 172 } := by
      simpa using hmo
    refine ⟨x, ho, hx, ?_, c1, c2, c3, hm⟩
    have e : (readO1 m x).wireAge = u16 (vals s.val) 172 := by rw [hx]
    simp only [readO1] at e
    rw [e]; exact hw

/-- `decode_f1` never panics and returns no record exactly when the snapshot is not 512 bytes, its
    tag at 184 is not `0x81`, or one of its first `min n 5` codes has no kind. -/
theorem decode_f1_none {m : Model} (h : Refines m) (s : Slice Std.U8) :
    m.decode_f1 s = ok none ↔
      ¬ ((vals s.val).length = 512 ∧ (vals s.val)[184]! = TAG_F1) ∨
        ∃ c ∈ (nibbles (vals s.val)).take (min (vals s.val)[185]! 5), kindOf c = none := by
  obtain ⟨o, ho, hm⟩ := h.decode_f1 s
  rw [ho, ← decodeF1_none_iff, ← hm]
  cases o <;> simp

/-- `decode_o1` never panics and returns no record exactly when the snapshot is not 512 bytes or
    its tag at 184 is not `0x82`. -/
theorem decode_o1_none {m : Model} (h : Refines m) (s : Slice Std.U8) :
    m.decode_o1 s = ok none ↔ ¬ ((vals s.val).length = 512 ∧ (vals s.val)[184]! = TAG_O1) := by
  obtain ⟨o, ho, hm⟩ := h.decode_o1 s
  rw [ho, ← decodeO1_none_iff, ← hm]
  cases o <;> simp

/-- A witness that `validate_witness` accepts against a snapshot whose O1 block `validate_o1`
    accepts has an index (byte 14) below 5, and the snapshot's mask at 294 is `2^index`. -/
theorem witness_index_lt_five {m : Model} (h : Refines m) (w s : Slice Std.U8)
    (hs : 430 ≤ s.val.length) (hw : m.validate_witness w s = ok (.Ok ()))
    (ho : m.validate_o1 s = ok (.Ok ())) :
    (vals w.val)[14]! < 5 ∧ u64 (vals s.val) 294 = 2 ^ (vals w.val)[14]! := by
  rw [h.validate_witness w s (by omega), ok_toR_iff] at hw
  rw [h.validate_o1 s hs, ok_toR_iff] at ho
  exact RealSpec.OracleFrontier.witness_index_lt_five _ _ hw ho

/-! ## The reader dispatch, the deep slots, `has_f1`, the kinds -/

/-- `reader_block_ok` never panics and holds exactly on a 512-byte snapshot whose block
    156..188 is zero, or whose deep slots are valid, or that has an F1 tag on source 5 or 6 or an
    O1 tag on source 1 and that `validate_frontier` accepts. -/
theorem reader_block_ok_iff {m : Model} (h : Refines m) (s : Slice Std.U8) :
    m.reader_block_ok s = ok true ↔
      (vals s.val).length = 512 ∧ (zero (range (vals s.val) 156 188) = true ∨
        deepSlotsOk (vals s.val) = true ∨
        (((((vals s.val)[107]! = 5 ∨ (vals s.val)[107]! = 6) ∧ (vals s.val)[184]! = TAG_F1) ∨
          ((vals s.val)[107]! = 1 ∧ (vals s.val)[184]! = TAG_O1)) ∧
          validateFrontier (vals s.val) = .ok ())) := by
  rw [h.reader_block_ok, ← readerBlockOk_iff]
  exact ⟨fun e => Result.ok_injective e, fun e => by rw [e]⟩

/-- `deep_slots_ok` never panics and holds exactly on a fresh 512-byte snapshot of source 2 whose
    four u64 at 156, 164, 172 and 180 are each not 0 and at most the slot at 116. -/
theorem deep_slots_ok_iff {m : Model} (h : Refines m) (s : Slice Std.U8) :
    m.deep_slots_ok s = ok true ↔
      (vals s.val).length = 512 ∧ (vals s.val)[104]! = 0 ∧ (vals s.val)[107]! = 2 ∧
        ∀ i, i < 4 → u64 (vals s.val) (156 + 8 * i) ≠ 0 ∧
          u64 (vals s.val) (156 + 8 * i) ≤ u64 (vals s.val) 116 := by
  rw [h.deep_slots_ok, ← deepSlotsOk_iff]
  exact ⟨fun e => Result.ok_injective e, fun e => by rw [e]⟩

/-- `has_f1` never panics and holds exactly on a 512-byte snapshot of source 5 or 6 with the F1
    tag `0x81` at 184. -/
theorem has_f1_iff {m : Model} (h : Refines m) (s : Slice Std.U8) :
    m.has_f1 s = ok true ↔
      (vals s.val).length = 512 ∧ ((vals s.val)[107]! = 5 ∨ (vals s.val)[107]! = 6) ∧
        (vals s.val)[184]! = TAG_F1 := by
  rw [h.has_f1]
  unfold hasF1
  constructor
  · intro e
    have e' := Result.ok_injective e
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at e'
    exact ⟨e'.1.1, e'.1.2, e'.2⟩
  · rintro ⟨h1, h2, h3⟩
    have e : (decide ((vals s.val).length = 512) &&
        (decide ((vals s.val)[107]! = 5) || decide ((vals s.val)[107]! = 6)) &&
        decide ((vals s.val)[184]! = TAG_F1)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      exact ⟨⟨h1, h2⟩, h3⟩
    rw [e]

/-- `kind_of` never panics; a code has no kind exactly when it is 8 or above 13. -/
theorem kind_of_none {m : Model} (h : Refines m) (c : Std.U8) :
    m.kind_of c = ok none ↔ c.val = 8 ∨ 13 < c.val := by
  obtain ⟨o, ho, hm⟩ := h.kind_of c
  rw [ho, ← kindOf_none_iff, ← hm]
  cases o <;> simp

/-- A kind is 0-7, 9, 10 or an execution kind 0x81-0x83. -/
theorem kind_of_some {m : Model} (h : Refines m) (c k : Std.U8)
    (hk : m.kind_of c = ok (some k)) :
    k.val ≤ 7 ∨ k.val = 9 ∨ k.val = 10 ∨ (0x81 ≤ k.val ∧ k.val ≤ 0x83) := by
  obtain ⟨o, ho, hm⟩ := h.kind_of c
  rw [hk] at ho
  cases Result.ok_injective ho
  exact kindOf_some c.val k.val (by simpa using hm.symm)

end Headline.OracleFrontier
