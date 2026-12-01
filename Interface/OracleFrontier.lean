/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OracleFrontier
public import Aeneas.Std.Slice
public import Aeneas.Std.Array
public import Aeneas.Std.String
public import Aeneas.Std.Core.Result

/-!
# Interface of the extracted functions of `oracle/frontier.rs`

Interface of the extracted functions of `oracle/frontier.rs` (programs/engine, program candidate
edba36ea, engine tree d8a4d29f): the byte readers `u16a`, `u32a`, `u64a`, `zero`, the rule check
`need`, `kind_of`, the decoders `decode_f1` and `decode_o1`, the checks `validate_f1`,
`validate_o1`, `validate_frontier`, `deep_slots_ok`, `reader_block_ok`, `has_f1` and
`validate_witness`. A byte string is read as the list of its byte values; a rule (`&'static str`)
is read as the `Rule` of `Spec/OracleFrontier.lean` whose name it is; the `F1Facts` and
`O1Facts` records are read field by field.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleFrontier

/-- The byte values of a list of bytes. -/
def vals (l : List Std.U8) : List Nat := l.map (·.val)

/-- The `&'static str` of each rule of `frontier.rs`. -/
def ruleStr : RealSpec.OracleFrontier.Rule → Str
  | .notFresh => toStr "not-fresh"
  | .floorWithoutFrontier => toStr "floor-without-frontier"
  | .tag => toStr "tag"
  | .pointBlock => toStr "point-block"
  | .reserved => toStr "reserved"
  | .eligibilityCode => toStr "eligibility-code"
  | .count => toStr "count"
  | .unusedNibble => toStr "unused-nibble"
  | .kindCode => toStr "kind-code"
  | .preparedExecution => toStr "prepared+execution"
  | .wireAge => toStr "wire-age"
  | .slotLag => toStr "slot-lag"
  | .quietWithoutKind => toStr "quiet-without-kind"
  | .sampledWithoutKind => toStr "sampled-without-kind"
  | .timeWithoutKind => toStr "time-without-kind"
  | .pointSupport => toStr "point-support"
  | .src5Kinds => toStr "src5-kinds"
  | .src6Kinds => toStr "src6-kinds"
  | .onlybMask => toStr "onlyb-mask"
  | .witnessHeader => toStr "witness-header"
  | .witnessFormat => toStr "witness-format"
  | .witnessReserved => toStr "witness-reserved"
  | .witnessRevision => toStr "witness-revision"
  | .witnessIndex => toStr "witness-index"
  | .witnessFields => toStr "witness-fields"

/-- An answer of the specification as the Rust `Result<(), Rule>`: `Ok(())`, or `Err` with the
    name of the rule. -/
def toR : Except RealSpec.OracleFrontier.Rule Unit → core.result.Result Unit Str
  | .ok () => .Ok ()
  | .error r => .Err (ruleStr r)

/-- The extracted functions, with the two record types of the extraction and their fields. -/
structure Model where
  F1 : Type
  O1 : Type
  support : F1 → Std.U32 × Std.U32
  bind_tag : F1 → Array Std.U8 8#usize
  wire_age : F1 → Std.U16
  slot_lag : F1 → Std.U16
  quiet_bps : F1 → Std.U16
  time_lag : F1 → Std.U8
  band : F1 → Std.U8
  close : F1 → Std.U8
  kinds : F1 → Array Std.U8 5#usize
  n : F1 → Std.U8
  eligible : F1 → Bool
  o1_bind_tag : O1 → Array Std.U8 8#usize
  o1_wire_age : O1 → Std.U16
  u16a : Slice Std.U8 → Std.Usize → Result Std.U16
  u32a : Slice Std.U8 → Std.Usize → Result Std.U32
  u64a : Slice Std.U8 → Std.Usize → Result Std.U64
  zero : Slice Std.U8 → Result Bool
  need : Bool → Str → Result (core.result.Result Unit Str)
  kind_of : Std.U8 → Result (Option Std.U8)
  decode_f1 : Slice Std.U8 → Result (Option F1)
  decode_o1 : Slice Std.U8 → Result (Option O1)
  validate_f1 : Slice Std.U8 → Result (core.result.Result Unit Str)
  validate_o1 : Slice Std.U8 → Result (core.result.Result Unit Str)
  validate_frontier : Slice Std.U8 → Result (core.result.Result Unit Str)
  deep_slots_ok : Slice Std.U8 → Result Bool
  reader_block_ok : Slice Std.U8 → Result Bool
  has_f1 : Slice Std.U8 → Result Bool
  validate_witness : Slice Std.U8 → Slice Std.U8 → Result (core.result.Result Unit Str)

/-- An `F1Facts` record read field by field. -/
def readF1 (m : Model) (x : m.F1) : RealSpec.OracleFrontier.F1 where
  support := ((m.support x).1.val, (m.support x).2.val)
  bindTag := vals (m.bind_tag x).val
  wireAge := (m.wire_age x).val
  slotLag := (m.slot_lag x).val
  quietBps := (m.quiet_bps x).val
  timeLag := (m.time_lag x).val
  band := (m.band x).val
  close := (m.close x).val
  kinds := vals (m.kinds x).val
  n := (m.n x).val
  eligible := m.eligible x

/-- An `O1Facts` record read field by field. -/
def readO1 (m : Model) (x : m.O1) : RealSpec.OracleFrontier.O1 where
  bindTag := vals (m.o1_bind_tag x).val
  wireAge := (m.o1_wire_age x).val

/-- What each function returns: the specification of `Spec/OracleFrontier.lean` on the byte
    values. The readers return the little-endian value of their bytes inside the data; `zero`,
    `need`, `kind_of`, the two decoders, `validate_frontier`, `deep_slots_ok`, `reader_block_ok`
    and `has_f1` return on every input (they test the length before reading); `validate_f1`,
    `validate_o1` and `validate_witness` return on every snapshot of at least 253, 430 and 302
    bytes (the 512-byte snapshot `validate_frontier` passes to the first two). -/
structure Refines (m : Model) : Prop where
  u16a : ∀ (s : Slice Std.U8) (a : Std.Usize), a.val + 2 ≤ s.val.length →
    ∃ x, m.u16a s a = ok x ∧ x.val = RealSpec.OracleFrontier.u16 (vals s.val) a.val
  u32a : ∀ (s : Slice Std.U8) (a : Std.Usize), a.val + 4 ≤ s.val.length →
    ∃ x, m.u32a s a = ok x ∧ x.val = RealSpec.OracleFrontier.u32 (vals s.val) a.val
  u64a : ∀ (s : Slice Std.U8) (a : Std.Usize), a.val + 8 ≤ s.val.length →
    ∃ x, m.u64a s a = ok x ∧ x.val = RealSpec.OracleFrontier.u64 (vals s.val) a.val
  zero : ∀ s : Slice Std.U8, m.zero s = ok (RealSpec.OracleFrontier.zero (vals s.val))
  need : ∀ (b : Bool) (r : Str), m.need b r = ok (if b then .Ok () else .Err r)
  kind_of : ∀ c : Std.U8, ∃ o, m.kind_of c = ok o ∧
    o.map (·.val) = RealSpec.OracleFrontier.kindOf c.val
  decode_f1 : ∀ s : Slice Std.U8, ∃ o, m.decode_f1 s = ok o ∧
    o.map (readF1 m) = RealSpec.OracleFrontier.decodeF1 (vals s.val)
  decode_o1 : ∀ s : Slice Std.U8, ∃ o, m.decode_o1 s = ok o ∧
    o.map (readO1 m) = RealSpec.OracleFrontier.decodeO1 (vals s.val)
  validate_f1 : ∀ s : Slice Std.U8, 253 ≤ s.val.length →
    m.validate_f1 s = ok (toR (RealSpec.OracleFrontier.validateF1 (vals s.val)))
  validate_o1 : ∀ s : Slice Std.U8, 430 ≤ s.val.length →
    m.validate_o1 s = ok (toR (RealSpec.OracleFrontier.validateO1 (vals s.val)))
  validate_frontier : ∀ s : Slice Std.U8,
    m.validate_frontier s = ok (toR (RealSpec.OracleFrontier.validateFrontier (vals s.val)))
  deep_slots_ok : ∀ s : Slice Std.U8,
    m.deep_slots_ok s = ok (RealSpec.OracleFrontier.deepSlotsOk (vals s.val))
  reader_block_ok : ∀ s : Slice Std.U8,
    m.reader_block_ok s = ok (RealSpec.OracleFrontier.readerBlockOk (vals s.val))
  has_f1 : ∀ s : Slice Std.U8, m.has_f1 s = ok (RealSpec.OracleFrontier.hasF1 (vals s.val))
  validate_witness : ∀ w s : Slice Std.U8, 302 ≤ s.val.length →
    m.validate_witness w s =
      ok (toR (RealSpec.OracleFrontier.validateWitness (vals w.val) (vals s.val)))

end Interface.OracleFrontier
