/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Spec.OracleStored

/-!
# Interface of the extracted functions of `oracle/stored.rs`

Interface of the extracted functions of `oracle/stored.rs` (programs/engine, program candidate
edba36ea, engine tree d8a4d29f): the freshness mode and its flag byte, the age bounds and the age
test of an observation, the cells a route persists, the raw observation slot of a snapshot and
the five checked little-endian readers. `Spec/OracleStored.lean` holds the hand specification.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleStored
open RealSpec.OracleStored

/-- The byte values of a slice. -/
def bytes (s : Slice Std.U8) : List Nat := s.val.map (·.val)

/-- The extracted functions, with the error type of the extraction and its reading as a code, and
    the type of `FreshnessMode` of the extraction with its reading as a `Mode`; the extracted
    constants and the constant assertion of `stored.rs`. -/
structure Model where
  E : Type
  code : E → Nat
  M : Type
  mode : M → Mode
  flag : M → Result Std.U8
  from_authenticated_flag : Std.U8 → Result M
  age_bound_for : Std.U16 → M → Result Std.U64
  age_bound : Std.U16 → Result Std.U64
  live_age_bound : Std.U16 → Result Std.U64
  age_ok : Std.U64 → Std.U64 → Std.U64 → Std.U16 → M → Result Bool
  persisted_cells : Std.U8 → Std.U8 → Std.Usize →
    Result (core.result.Result (Array Bool 3#usize) E)
  raw_slot : Slice Std.U8 → Result (core.result.Result Std.U64 E)
  u16a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U16 E)
  u32a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U32 E)
  u64a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U64 E)
  i64a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.I64 E)
  u128a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U128 E)
  FLAG_QUIET : Std.U8
  FLAG_SAMPLED : Std.U8
  FLAG_FLOOR : Std.U8
  FLAG_SUPPORT : Std.U8
  FLAG_CONVERTER : Std.U8
  FLAG_POINT : Std.U8
  TOPOLOGY_STORED : Std.U8
  RETAINED_EXIT_TOPOLOGY : Std.U8
  EXTENDED_FRESHNESS_FLAG : Std.U8
  LIVE_MAX_AGE_SLOTS : Std.U16
  VOLUNTARY_STORED_MAX_AGE_SLOTS : Std.U16
  EVIDENCE_MASK_OFFSET : Std.Usize
  VERSION_V2 : Std.U8
  KIND_FUSED_CLASSIC : Std.U8
  SEED_V2 : Slice Std.U8
  MAGIC_V2 : Array Std.U8 8#usize
  /-- The constant assertion `assert!(VOLUNTARY_STORED_MAX_AGE_SLOTS <= 8)` (stored.rs:25). -/
  const_assert : Result Unit

/-- On every input: the mode type has exactly the two modes; `flag`, `from_authenticated_flag`,
    the three bounds and `age_ok` return (never panic) their specification; `persisted_cells`
    returns the persisted cells of `persistedCells`, or `InvalidInstructionData` when it refuses;
    `raw_slot` returns `rawSlot` of the snapshot bytes; the readers return the little-endian
    value of the bytes at the offset when they are inside the data (an `i64` read as its 64 bits),
    and `InvalidInstructionData` otherwise; the constants of `stored.rs` have the values of the
    specification, and the constant assertion holds. -/
structure Refines (m : Model) : Prop where
  mode_inj : ∀ x y, m.mode x = m.mode y → x = y
  mode_onto : ∀ d, ∃ x, m.mode x = d
  flag : ∀ x, ∃ b, m.flag x = ok b ∧ b.val = RealSpec.OracleStored.flag (m.mode x)
  from_authenticated_flag : ∀ f, ∃ x, m.from_authenticated_flag f = ok x ∧ m.mode x = fromFlag f.val
  age_bound_for : ∀ p x, ∃ v, m.age_bound_for p x = ok v ∧ v.val = ageBoundFor p.val (m.mode x)
  age_bound : ∀ p, ∃ v, m.age_bound p = ok v ∧ v.val = ageBound p.val
  live_age_bound : ∀ p, ∃ v, m.live_age_bound p = ok v ∧ v.val = liveAgeBound p.val
  age_ok : ∀ published oldest slot p x, m.age_ok published oldest slot p x =
    ok (ageOk published.val oldest.val slot.val p.val (m.mode x))
  persisted_cells : ∀ topology mask present,
    Interface.Refines m.code (m.persisted_cells topology mask present) (·.val)
      (match persistedCells topology.val mask.val present.val with
       | some l => .ok l
       | none => .error INVALID_INSTRUCTION_DATA)
  raw_slot : ∀ s, Interface.Refines m.code (m.raw_slot s) (·.val) (rawSlot (bytes s))
  u16a : ∀ x p, ReadsAt m.code (·.val) leNum 2 x p (m.u16a x p) INVALID_INSTRUCTION_DATA
  u32a : ∀ x p, ReadsAt m.code (·.val) leNum 4 x p (m.u32a x p) INVALID_INSTRUCTION_DATA
  u64a : ∀ x p, ReadsAt m.code (·.val) leNum 8 x p (m.u64a x p) INVALID_INSTRUCTION_DATA
  i64a : ∀ x p, ReadsAt m.code (·.bv.toNat) leNum 8 x p (m.i64a x p) INVALID_INSTRUCTION_DATA
  u128a : ∀ x p, ReadsAt m.code (·.val) leNum 16 x p (m.u128a x p) INVALID_INSTRUCTION_DATA
  evidence_flags : [m.FLAG_QUIET.val, m.FLAG_SAMPLED.val, m.FLAG_FLOOR.val, m.FLAG_SUPPORT.val,
    m.FLAG_CONVERTER.val, m.FLAG_POINT.val] = EVIDENCE_FLAGS
  topology_bits : m.TOPOLOGY_STORED.val = RealSpec.OracleStored.TOPOLOGY_STORED ∧
    m.RETAINED_EXIT_TOPOLOGY.val = RealSpec.OracleStored.RETAINED_EXIT_TOPOLOGY ∧
    m.EXTENDED_FRESHNESS_FLAG.val = RealSpec.OracleStored.EXTENDED_FRESHNESS_FLAG
  ages : m.LIVE_MAX_AGE_SLOTS.val = RealSpec.OracleStored.LIVE_MAX_AGE_SLOTS ∧
    m.VOLUNTARY_STORED_MAX_AGE_SLOTS.val = RealSpec.OracleStored.VOLUNTARY_STORED_MAX_AGE_SLOTS
  layout : m.EVIDENCE_MASK_OFFSET.val = RealSpec.OracleStored.EVIDENCE_MASK_OFFSET ∧
    m.VERSION_V2.val = RealSpec.OracleStored.VERSION_V2 ∧
    m.KIND_FUSED_CLASSIC.val = RealSpec.OracleStored.KIND_FUSED_CLASSIC ∧
    m.SEED_V2.val.map (·.val) = RealSpec.OracleStored.SEED_V2 ∧
    m.MAGIC_V2.val.map (·.val) = RealSpec.OracleStored.MAGIC_V2
  const_assert : m.const_assert = ok ()

end Interface.OracleStored
