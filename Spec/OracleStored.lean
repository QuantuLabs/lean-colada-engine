/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `oracle/stored.rs`

Hand specification of `oracle/stored.rs` (programs/engine, program candidate edba36ea, engine
tree d8a4d29f): the two freshness modes and their flag bit, the age bounds and the age test of an
observation, the cells a route persists, the raw observation slot of a snapshot, the checked
little-endian readers, and the other constants of the file (the six evidence flags, the retained
exit topology bit, the layout constants of stored evidence). Plain Lean on natural numbers; a byte
string is a list of byte values.

A hand-written model: `Interface.OracleStored` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.OracleStored

/-- `FreshnessMode` (stored.rs:28): `Live` or `VoluntaryStored`. -/
inductive Mode where
  | live
  | voluntaryStored
deriving DecidableEq, Repr

/-- `EXTENDED_FRESHNESS_FLAG` (stored.rs:24): bit 7 of the flag byte. -/
def EXTENDED_FRESHNESS_FLAG : Nat := 0x80
/-- `LIVE_MAX_AGE_SLOTS` (stored.rs:22). -/
def LIVE_MAX_AGE_SLOTS : Nat := 2
/-- `VOLUNTARY_STORED_MAX_AGE_SLOTS` (stored.rs:23). -/
def VOLUNTARY_STORED_MAX_AGE_SLOTS : Nat := 8
/-- `TOPOLOGY_STORED` (stored.rs:16): bit 6 of the topology byte. -/
def TOPOLOGY_STORED : Nat := 0x40

/-- `FreshnessMode::flag` (stored.rs:35): 0 for `Live`, `EXTENDED_FRESHNESS_FLAG` for
    `VoluntaryStored`. -/
def flag : Mode → Nat
  | .live => 0
  | .voluntaryStored => EXTENDED_FRESHNESS_FLAG

/-- `FreshnessMode::from_authenticated_flag` (stored.rs:43): `Live` when bit 7 of the flag byte is
    clear, `VoluntaryStored` when it is set. -/
def fromFlag (f : Nat) : Mode :=
  if f &&& EXTENDED_FRESHNESS_FLAG = 0 then .live else .voluntaryStored

/-- The age cap of a mode: `LIVE_MAX_AGE_SLOTS` or `VOLUNTARY_STORED_MAX_AGE_SLOTS`. -/
def cap : Mode → Nat
  | .live => LIVE_MAX_AGE_SLOTS
  | .voluntaryStored => VOLUNTARY_STORED_MAX_AGE_SLOTS

/-- `age_bound_for` (stored.rs:58): the policy age, capped by the mode's cap. -/
def ageBoundFor (policyAge : Nat) (m : Mode) : Nat := min policyAge (cap m)

/-- `age_bound` (stored.rs:53): the bound of `VoluntaryStored`. -/
def ageBound (policyAge : Nat) : Nat := ageBoundFor policyAge .voluntaryStored

/-- `live_age_bound` (stored.rs:66): the bound of `Live`. -/
def liveAgeBound (policyAge : Nat) : Nat := ageBoundFor policyAge .live

/-- `age_ok` (stored.rs:71): the oldest component slot is not 0, not after the publication slot,
    which is not after the current slot, and the current slot is at most the bound past the oldest
    component slot. -/
def ageOk (published oldest slot policyAge : Nat) (m : Mode) : Bool :=
  decide (oldest ≠ 0) && decide (oldest ≤ published) && decide (published ≤ slot) &&
    decide (slot - oldest ≤ ageBoundFor policyAge m)

/-- `all` in `persisted_cells` (stored.rs:88): the mask of the first `min present 3` cells. -/
def allMask (present : Nat) : Nat := 2 ^ min present 3 - 1

/-- Whether the topology byte has `TOPOLOGY_STORED`. -/
def storedBit (topology : Nat) : Bool := topology &&& TOPOLOGY_STORED != 0

/-- `persisted_cells` (stored.rs:87): refused (`none`) when no cell or more than 3 cells are
    present, when the mask names a cell outside the present ones (`mask & !all`, on a byte), when
    `TOPOLOGY_STORED` comes with a mask, or when the mask names every present cell; otherwise cell
    `c` (of 3) is persisted when it is present and either `TOPOLOGY_STORED` is set or bit `c` of the
    mask is. -/
def persistedCells (topology mask present : Nat) : Option (List Bool) :=
  if present = 0 ∨ 3 < present ∨ mask &&& (255 - allMask present) ≠ 0 ∨
      (storedBit topology ∧ mask ≠ 0) ∨ (mask ≠ 0 ∧ mask = allMask present) then none
  else some ((List.range 3).map fun c =>
    decide (c < present) && (storedBit topology || (mask >>> c) &&& 1 != 0))

/-- The little-endian value of a list of byte values, first byte least significant. -/
def leValue : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leValue bs

/-- The bytes `MIMIRCSP` that open a composite snapshot. -/
def CSP_MAGIC : List Nat := [77, 73, 77, 73, 82, 67, 83, 80]

/-- `composite::is_csp` (composite.rs:179): at least 8 bytes, the first 8 being `MIMIRCSP`. -/
def isCsp (l : List Nat) : Bool := decide (8 ≤ l.length) && decide (l.take 8 = CSP_MAGIC)

/-- A snapshot whose byte 107 (its source) is 1, 5, 6 or 7: OnlyB, mixed, sampled and point
    snapshots. -/
def spotSource (l : List Nat) : Bool :=
  decide (107 < l.length) && (l[107]! == 1 || l[107]! == 5 || l[107]! == 6 || l[107]! == 7)

/-- The offset `raw_slot` reads: 112 for a composite snapshot, 140 (the spot slot) for sources 1,
    5, 6 and 7, 116 (the publication slot) otherwise. -/
def rawSlotAt (l : List Nat) : Nat :=
  if isCsp l then 112 else if spotSource l then 140 else 116

/-- `InvalidInstructionData`, the refusal of the checked readers, read as `2^32 + 1`. -/
def INVALID_INSTRUCTION_DATA : Nat := 2 ^ 32 + 1

/-- A checked read of `n` bytes at `off`: their little-endian value when they are inside the data,
    `InvalidInstructionData` otherwise. -/
def readLE (l : List Nat) (off n : Nat) : Except Nat Nat :=
  if off + n ≤ l.length then .ok (leValue ((l.drop off).take n))
      else .error INVALID_INSTRUCTION_DATA

/-- `raw_slot` (stored.rs:99): the u64 at `rawSlotAt`. -/
def rawSlot (l : List Nat) : Except Nat Nat := readLE l (rawSlotAt l) 8

/-! ## The other constants of `stored.rs` -/

/-- The six evidence flags (stored.rs:5–8, 13–14): `FLAG_QUIET` 1, `FLAG_SAMPLED` 2, `FLAG_FLOOR`
    4, `FLAG_SUPPORT` 8, `FLAG_CONVERTER` 16, `FLAG_POINT` 32, in this order. -/
def EVIDENCE_FLAGS : List Nat := [1, 2, 4, 8, 16, 32]
/-- `RETAINED_EXIT_TOPOLOGY` (stored.rs:17): bit 5 of the topology byte. -/
def RETAINED_EXIT_TOPOLOGY : Nat := 0x20
/-- `EVIDENCE_MASK_OFFSET` (stored.rs:20): the payload byte of the persisted-cell mask. -/
def EVIDENCE_MASK_OFFSET : Nat := 147
/-- `VERSION_V2` (stored.rs:11). -/
def VERSION_V2 : Nat := 2
/-- `KIND_FUSED_CLASSIC` (stored.rs:12). -/
def KIND_FUSED_CLASSIC : Nat := 3
/-- `SEED_V2` (stored.rs:9): the 16 bytes `feed_evidence_v2`. -/
def SEED_V2 : List Nat := [102, 101, 101, 100, 95, 101, 118, 105, 100, 101,
    110, 99, 101, 95, 118, 50]
/-- `MAGIC_V2` (stored.rs:10): the 8 bytes `CLDFEV02`. -/
def MAGIC_V2 : List Nat := [67, 76, 68, 70, 69, 86, 48, 50]

end RealSpec.OracleStored
