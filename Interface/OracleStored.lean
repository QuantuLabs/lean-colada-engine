/-
  Interface of the extracted functions of `oracle/stored.rs` (programs/engine, program candidate
  edba36ea, engine tree d8a4d29f): the freshness mode and its flag byte, the age bounds and the age
  test of an observation, the cells a route persists, the raw observation slot of a snapshot and
  the five checked little-endian readers. `Spec/OracleStored.lean` holds the hand specification.
-/
module
public import Interface.Bytes
public import Spec.OracleStored
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleStored
open RealSpec.OracleStored

/-- The byte values of a slice. -/
def bytes (s : Slice Std.U8) : List Nat := s.val.map (·.val)

/-- The extracted functions, with the error type of the extraction and its reading as a code, and
    the type of `FreshnessMode` of the extraction with its reading as a `Mode`. -/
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

/-- On every input: the mode type has exactly the two modes; `flag`, `from_authenticated_flag`,
    the three bounds and `age_ok` return (never panic) their specification; `persisted_cells`
    returns the persisted cells of `persistedCells`, or `InvalidInstructionData` when it refuses;
    `raw_slot` returns `rawSlot` of the snapshot bytes; the readers return the little-endian
    value of the bytes at the offset when they are inside the data (an `i64` read as its 64 bits),
    and `InvalidInstructionData` otherwise. -/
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

end Interface.OracleStored
