/-
  Headline theorems on the extracted functions of `oracle/stored.rs`, from `Interface.OracleStored`
  and `Props/OracleStored.lean`: the age test of a stored observation, the freshness flag byte, the
  cells a route persists, the raw observation slot of a snapshot, and the five checked readers.
-/
module
public import Interface.OracleStored
public import Props.OracleStored
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleStored
open RealSpec.OracleStored

/-! ## The age test -/

/-- `age_ok` never panics, and accepts exactly when the oldest component slot is not 0, not after
    the publication slot, which is not after the current slot, and the current slot is at most the
    policy age and at most the cap of the mode (2 slots Live, 8 voluntary stored) past the oldest
    component slot. -/
theorem age_ok_accepts {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (published oldest slot : Std.U64) (p : Std.U16) (x : m.M) :
    (∃ b, m.age_ok published oldest slot p x = ok b) ∧
    (m.age_ok published oldest slot p x = ok true ↔
      oldest.val ≠ 0 ∧ oldest.val ≤ published.val ∧ published.val ≤ slot.val ∧
        slot.val ≤ oldest.val + p.val ∧ slot.val ≤ oldest.val + cap (m.mode x)) := by
  rw [h.age_ok]
  refine ⟨⟨_, rfl⟩, ?_⟩
  rw [← ageOk_iff]
  exact ⟨fun e => Result.ok_injective e, fun e => by rw [e]⟩

/-- An accepted Live observation is at most 2 slots old (current slot minus oldest component
    slot). -/
theorem age_ok_live_two {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (published oldest slot : Std.U64) (p : Std.U16) (x : m.M) (hx : m.mode x = .live)
    (ha : m.age_ok published oldest slot p x = ok true) : slot.val - oldest.val ≤ 2 := by
  have k := (age_ok_accepts h published oldest slot p x).2.mp ha
  rw [hx] at k
  simp only [cap, LIVE_MAX_AGE_SLOTS] at k
  omega

/-- An accepted voluntary stored observation is at most 8 slots old. -/
theorem age_ok_stored_eight {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (published oldest slot : Std.U64) (p : Std.U16) (x : m.M) (hx : m.mode x = .voluntaryStored)
    (ha : m.age_ok published oldest slot p x = ok true) : slot.val - oldest.val ≤ 8 := by
  have k := (age_ok_accepts h published oldest slot p x).2.mp ha
  rw [hx] at k
  simp only [cap, VOLUNTARY_STORED_MAX_AGE_SLOTS] at k
  omega

/-- What `age_ok` accepts in Live mode, it accepts in voluntary stored mode. -/
theorem age_ok_live_then_stored {m : Interface.OracleStored.Model}
    (h : Interface.OracleStored.Refines m) (published oldest slot : Std.U64) (p : Std.U16)
    (x y : m.M) (hx : m.mode x = .live) (hy : m.mode y = .voluntaryStored)
    (ha : m.age_ok published oldest slot p x = ok true) :
    m.age_ok published oldest slot p y = ok true := by
  rw [h.age_ok] at ha ⊢
  rw [hx] at ha
  rw [hy, ageOk_live_stored _ _ _ _ (Result.ok_injective ha)]

/-- The bounds never panic: `age_bound` is the policy age capped at 8 slots, `live_age_bound` the
    policy age capped at 2 slots. -/
theorem age_bounds {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (p : Std.U16) :
    (∃ v, m.age_bound p = ok v ∧ v.val = min p.val 8) ∧
    (∃ v, m.live_age_bound p = ok v ∧ v.val = min p.val 2) := by
  obtain ⟨v, hv, hvv⟩ := h.age_bound p
  obtain ⟨w, hw, hwv⟩ := h.live_age_bound p
  exact ⟨⟨v, hv, by rw [hvv]; rfl⟩, ⟨w, hw, by rw [hwv]; rfl⟩⟩

/-! ## The freshness flag -/

/-- The flag byte of a mode is 0 for Live and 128 (bit 7) for voluntary stored; it never panics. -/
theorem flag_values {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (x : m.M) :
    ∃ b, m.flag x = ok b ∧
      b.val = (match m.mode x with | .live => 0 | .voluntaryStored => 128) := by
  obtain ⟨b, hb, hbv⟩ := h.flag x
  refine ⟨b, hb, ?_⟩
  rw [hbv]
  generalize m.mode x = d
  cases d <;> rfl

/-- The flag byte of a mode reads back as that mode. -/
theorem flag_round_trip {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (x : m.M) (b : Std.U8) (hb : m.flag x = ok b) : m.from_authenticated_flag b = ok x := by
  obtain ⟨b', hb', hbv⟩ := h.flag x
  rw [hb] at hb'
  have e := Result.ok_injective hb'
  subst e
  obtain ⟨y, hy, hyv⟩ := h.from_authenticated_flag b
  rw [hbv, fromFlag_flag] at hyv
  rw [hy, h.mode_inj y x hyv]

/-- A flag byte reads as voluntary stored exactly when its bit 7 is set (the byte is at least
    128), whatever its other bits; it never panics. -/
theorem from_flag_bit7 {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (f : Std.U8) :
    ∃ x, m.from_authenticated_flag f = ok x ∧ (m.mode x = .voluntaryStored ↔ 128 ≤ f.val) := by
  obtain ⟨x, hx, hxv⟩ := h.from_authenticated_flag f
  refine ⟨x, hx, ?_⟩
  rw [hxv]
  exact fromFlag_stored_iff f.val (UScalar.hmax f)

/-! ## The persisted cells -/

/-- `persisted_cells` never panics; it refuses, with `InvalidInstructionData`, exactly when no cell
    is present, more than 3 are, the mask names a cell outside the present ones, the topology bit
    (0x40) is set with a non-zero mask, or the mask names every present cell. -/
theorem persisted_cells_refuses {m : Interface.OracleStored.Model}
    (h : Interface.OracleStored.Refines m) (t mask : Std.U8) (p : Std.Usize) :
    (∃ r, m.persisted_cells t mask p = ok r) ∧
    ((∃ e, m.persisted_cells t mask p = ok (.Err e)) ↔
      (p.val = 0 ∨ 3 < p.val ∨ mask.val &&& (255 - allMask p.val) ≠ 0 ∨
        (storedBit t.val = true ∧ mask.val ≠ 0) ∨ (mask.val ≠ 0 ∧ mask.val = allMask p.val))) ∧
    (∀ e, m.persisted_cells t mask p = ok (.Err e) → m.code e = INVALID_INSTRUCTION_DATA) := by
  obtain ⟨r, hr1, -⟩ := h.persisted_cells t mask p
  refine ⟨⟨r, hr1⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨e, he⟩
    have k := Interface.Refines.err_spec (h.persisted_cells t mask p) he
    cases hp : persistedCells t.val mask.val p.val with
    | none => exact (persistedCells_none_iff _ _ _).mp hp
    | some l => rw [hp] at k; cases k
  · intro hre
    have hn : persistedCells t.val mask.val p.val = none := (persistedCells_none_iff _ _ _).mpr hre
    obtain ⟨e, he, -⟩ := Interface.Refines.spec_err (h.persisted_cells t mask p)
      (c := INVALID_INSTRUCTION_DATA) (by simp only [hn])
    exact ⟨e, he⟩
  · intro e he
    have k := Interface.Refines.err_spec (h.persisted_cells t mask p) he
    cases hp : persistedCells t.val mask.val p.val with
    | none => rw [hp] at k; exact (Except.error.inj k).symm
    | some l => rw [hp] at k; cases k

/-- An accepted answer of `persisted_cells`, read as its specification. -/
theorem persisted_cells_some {m : Interface.OracleStored.Model}
    (h : Interface.OracleStored.Refines m) (t mask : Std.U8) (p : Std.Usize)
    (a : Aeneas.Std.Array Bool 3#usize) (ha : m.persisted_cells t mask p = ok (.Ok a)) :
    persistedCells t.val mask.val p.val = some a.val := by
  have k := Interface.Refines.ok_spec (h.persisted_cells t mask p) ha
  cases hp : persistedCells t.val mask.val p.val with
  | none => rw [hp] at k; cases k
  | some l => rw [hp] at k; rw [Except.ok.inj k]

/-- With the topology bit set, an accepted answer has a zero mask and persists every present cell
    and no other. -/
theorem persisted_cells_stored {m : Interface.OracleStored.Model}
    (h : Interface.OracleStored.Refines m) (t mask : Std.U8) (p : Std.Usize)
    (a : Aeneas.Std.Array Bool 3#usize) (hs : storedBit t.val = true)
    (ha : m.persisted_cells t mask p = ok (.Ok a)) :
    mask.val = 0 ∧ a.val = (List.range 3).map (fun c => decide (c < p.val)) :=
  persistedCells_stored _ _ _ _ hs (persisted_cells_some h t mask p a ha)

/-- Without the topology bit and with a zero mask, an accepted answer persists no cell. -/
theorem persisted_cells_live {m : Interface.OracleStored.Model}
    (h : Interface.OracleStored.Refines m) (t : Std.U8) (p : Std.Usize)
    (a : Aeneas.Std.Array Bool 3#usize) (hs : storedBit t.val = false)
    (ha : m.persisted_cells t 0#u8 p = ok (.Ok a)) : a.val = [false, false, false] := by
  have k := persisted_cells_some h t 0#u8 p a ha
  exact persistedCells_live _ _ _ hs k

/-- Without the topology bit and with a non-zero mask, an accepted answer persists some present
    cell and leaves some present cell live. -/
theorem persisted_cells_masked {m : Interface.OracleStored.Model}
    (h : Interface.OracleStored.Refines m) (t mask : Std.U8) (p : Std.Usize)
    (a : Aeneas.Std.Array Bool 3#usize) (hs : storedBit t.val = false) (hne : mask.val ≠ 0)
    (ha : m.persisted_cells t mask p = ok (.Ok a)) :
    (∃ c, c < p.val ∧ a.val[c]! = true) ∧ (∃ c, c < p.val ∧ a.val[c]! = false) :=
  persistedCells_masked _ _ _ _ (UScalar.hmax mask) hs hne (persisted_cells_some h t mask p a ha)

/-- One encoding for each answer: two accepted inputs with the same number of present cells and
    the same persisted cells have the same topology bit and the same mask. -/
theorem persisted_cells_canonical {m : Interface.OracleStored.Model}
    (h : Interface.OracleStored.Refines m) (t1 t2 m1 m2 : Std.U8) (p : Std.Usize)
    (a1 a2 : Aeneas.Std.Array Bool 3#usize)
    (h1 : m.persisted_cells t1 m1 p = ok (.Ok a1)) (h2 : m.persisted_cells t2 m2 p = ok (.Ok a2))
    (he : a1.val = a2.val) : storedBit t1.val = storedBit t2.val ∧ m1 = m2 := by
  have k1 := persisted_cells_some h t1 m1 p a1 h1
  have k2 := persisted_cells_some h t2 m2 p a2 h2
  rw [he] at k1
  obtain ⟨hs, hm⟩ := persistedCells_canonical _ _ _ _ _ (UScalar.hmax m1) (UScalar.hmax m2) _ k1 k2
  exact ⟨hs, UScalar.eq_of_val_eq hm⟩

/-! ## The raw observation slot -/

/-- `raw_slot` never panics; it returns the little-endian u64 at `rawSlotAt` (byte 112 of a snapshot
    that starts with the 8 bytes "MIMIRCSP", else byte 140 when byte 107 exists and is 1, 5, 6 or 7,
    else byte 116), and refuses, with `InvalidInstructionData`, exactly when the snapshot ends
    before those 8 bytes. -/
theorem raw_slot_reads {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (s : Slice Std.U8) :
    (∃ r, m.raw_slot s = ok r) ∧
    (∀ v, m.raw_slot s = ok (.Ok v) →
      v.val = leValue (((Interface.OracleStored.bytes s).drop
        (rawSlotAt (Interface.OracleStored.bytes s))).take 8)) ∧
    ((∃ e, m.raw_slot s = ok (.Err e)) ↔
      s.val.length < rawSlotAt (Interface.OracleStored.bytes s) + 8) ∧
    (∀ e, m.raw_slot s = ok (.Err e) → m.code e = INVALID_INSTRUCTION_DATA) := by
  have hR := h.raw_slot s
  have hlen : (Interface.OracleStored.bytes s).length = s.val.length := by
    simp [Interface.OracleStored.bytes]
  obtain ⟨r, hr1, -⟩ := h.raw_slot s
  refine ⟨⟨r, hr1⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    have k := Interface.Refines.ok_spec hR hv
    unfold rawSlot readLE at k
    split at k
    · exact (Except.ok.inj k).symm
    · cases k
  · rintro ⟨e, he⟩
    have k := Interface.Refines.err_spec hR he
    unfold rawSlot readLE at k
    split at k
    · cases k
    · omega
  · intro hs
    have k : rawSlot (Interface.OracleStored.bytes s) = .error INVALID_INSTRUCTION_DATA := by
      unfold rawSlot readLE
      rw [if_neg (show ¬ (rawSlotAt (Interface.OracleStored.bytes s) + 8 ≤
        (Interface.OracleStored.bytes s).length) by omega)]
    obtain ⟨e, he, -⟩ := Interface.Refines.spec_err hR k
    exact ⟨e, he⟩
  · intro e he
    have k := Interface.Refines.err_spec hR he
    unfold rawSlot readLE at k
    split at k
    · cases k
    · exact (Except.error.inj k).symm

/-- On a snapshot of at least 148 bytes, `raw_slot` is never refused. -/
theorem raw_slot_long {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (s : Slice Std.U8) (hl : 148 ≤ s.val.length) :
    ∃ v, m.raw_slot s = ok (.Ok v) ∧
      v.val = leValue (((Interface.OracleStored.bytes s).drop
        (rawSlotAt (Interface.OracleStored.bytes s))).take 8) := by
  have hlen : 148 ≤ (Interface.OracleStored.bytes s).length := by
    simp [Interface.OracleStored.bytes]; omega
  obtain ⟨v, hv, hvv⟩ := Interface.Refines.spec_ok (h.raw_slot s) (rawSlot_ok _ hlen)
  exact ⟨v, hv, hvv⟩

/-! ## The readers -/

/-- `u16a` returns the little-endian value of the 2 bytes at the offset when they are inside the
    data and `InvalidInstructionData` when they are not; it never panics. -/
theorem u16a_reads {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (x : Slice Std.U8) (off : Std.Usize) :
    (off.val + 2 ≤ x.val.length →
      ∃ v, m.u16a x off = ok (.Ok v) ∧ v.val = Interface.leNum (x.val.slice off.val (off.val + 2))) ∧
    (x.val.length < off.val + 2 →
      ∃ e, m.u16a x off = ok (.Err e) ∧ m.code e = INVALID_INSTRUCTION_DATA) :=
  ⟨(h.u16a x off).fits, (h.u16a x off).short⟩

/-- `u32a`: the same on 4 bytes. -/
theorem u32a_reads {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (x : Slice Std.U8) (off : Std.Usize) :
    (off.val + 4 ≤ x.val.length →
      ∃ v, m.u32a x off = ok (.Ok v) ∧ v.val = Interface.leNum (x.val.slice off.val (off.val + 4))) ∧
    (x.val.length < off.val + 4 →
      ∃ e, m.u32a x off = ok (.Err e) ∧ m.code e = INVALID_INSTRUCTION_DATA) :=
  ⟨(h.u32a x off).fits, (h.u32a x off).short⟩

/-- `u64a`: the same on 8 bytes. -/
theorem u64a_reads {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (x : Slice Std.U8) (off : Std.Usize) :
    (off.val + 8 ≤ x.val.length →
      ∃ v, m.u64a x off = ok (.Ok v) ∧ v.val = Interface.leNum (x.val.slice off.val (off.val + 8))) ∧
    (x.val.length < off.val + 8 →
      ∃ e, m.u64a x off = ok (.Err e) ∧ m.code e = INVALID_INSTRUCTION_DATA) :=
  ⟨(h.u64a x off).fits, (h.u64a x off).short⟩

/-- `i64a`: the `i64` whose 64 bits are the little-endian value of the 8 bytes at the offset, or
    `InvalidInstructionData`; it never panics. -/
theorem i64a_reads {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (x : Slice Std.U8) (off : Std.Usize) :
    (off.val + 8 ≤ x.val.length →
      ∃ v, m.i64a x off = ok (.Ok v) ∧
        v.bv.toNat = Interface.leNum (x.val.slice off.val (off.val + 8))) ∧
    (x.val.length < off.val + 8 →
      ∃ e, m.i64a x off = ok (.Err e) ∧ m.code e = INVALID_INSTRUCTION_DATA) :=
  ⟨(h.i64a x off).fits, (h.i64a x off).short⟩

/-- `u128a`: the same on 16 bytes. -/
theorem u128a_reads {m : Interface.OracleStored.Model} (h : Interface.OracleStored.Refines m)
    (x : Slice Std.U8) (off : Std.Usize) :
    (off.val + 16 ≤ x.val.length →
      ∃ v, m.u128a x off = ok (.Ok v) ∧
        v.val = Interface.leNum (x.val.slice off.val (off.val + 16))) ∧
    (x.val.length < off.val + 16 →
      ∃ e, m.u128a x off = ok (.Err e) ∧ m.code e = INVALID_INSTRUCTION_DATA) :=
  ⟨(h.u128a x off).fits, (h.u128a x off).short⟩

end Headline.OracleStored
