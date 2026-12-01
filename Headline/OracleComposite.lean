/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleComposite
public import Props.OracleComposite

/-!
# Headline theorems on the extracted functions of `oracle/composite.rs`

Headline theorems on the extracted functions of `oracle/composite.rs`, from
`Interface.OracleComposite` and `Props/OracleComposite.lean`: what `layout` accepts and refuses
and where the rows of an accepted layout lie, the degraded class, the component span as a test
on every component slot, the snapshot age in its three branches, the converter feed id, the
notice kind and the joint-observation facts copied byte for byte.

The theorems take the `Refines` statements of `Interface.OracleComposite` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleComposite
open RealSpec.OracleComposite Interface.OracleComposite

/-! ## Reading helpers -/

/-- `vals` keeps the length. -/
theorem vals_length (x : Slice Std.U8) : (vals x).length = x.val.length := by
  simp only [vals, List.length_map]

/-- The byte values of a slice are below 256. -/
theorem vals_lt (x : Slice Std.U8) : ∀ b ∈ vals x, b < 256 := by
  intro b hb
  simp only [vals, List.mem_map] at hb
  obtain ⟨a, -, rfl⟩ := hb
  have := a.hBounds
  simp only [UScalarTy.numBits] at this
  omega

/-- A refining function returns `Ok v` exactly when the specification answers `f v`, for a `v`
    that `f` tells apart from every other value. -/
theorem refines_ok_iff {T E V : Type} {code : E → Nat} {x : Result (core.result.Result T E)}
    {f : T → V} {s : Except Nat V} (hR : Interface.Refines code x f s) (v : T)
    (hf : ∀ a, f a = f v → a = v) : x = ok (.Ok v) ↔ s = .ok (f v) := by
  constructor
  · intro hx
    exact Interface.Refines.ok_spec hR hx
  · intro hs
    obtain ⟨a, ha, hfa⟩ := Interface.Refines.spec_ok hR hs
    rw [ha, hf a hfa]

/-! ## Layout and rows -/

/-- `layout` never panics; an account it accepts has a byte 109 (the component count `n`) of 1 to
    5, the 32 header bytes at `598 + 160n` inside it and the header's version byte (header byte 29)
    0 or 1, and the accepted layout reads as `mkLayout n s 1145 601` (version 0) or
    `mkLayout n s 1589 1045` (version 1), `s` the header's byte 27 (`mkLayout`: generation prefix
    at `320 + 80n`, CFC image at `369 + 80n`, header at `598 + 160n`, rows at `670 + 160n`,
    converter after the `n` rows). -/
theorem layout_accepts {m : Model} (h : Refines m) (x : Slice Std.U8) (l : m.L)
    (hl : m.layout x = ok (.Ok l)) :
    109 < x.val.length ∧ 1 ≤ byte (vals x) 109 ∧ byte (vals x) 109 ≤ 5 ∧
      598 + 160 * byte (vals x) 109 + 32 ≤ x.val.length ∧
      ((byte (vals x) (598 + 160 * byte (vals x) 109 + 29) = 0 ∧
          m.view l = mkLayout (byte (vals x) 109)
            (byte (vals x) (598 + 160 * byte (vals x) 109 + 27)) 1145 601) ∨
       (byte (vals x) (598 + 160 * byte (vals x) 109 + 29) = 1 ∧
          m.view l = mkLayout (byte (vals x) 109)
            (byte (vals x) (598 + 160 * byte (vals x) 109 + 27)) 1589 1045)) := by
  have hs := (layout_ok_iff (vals x) (m.view l)).mp (Interface.Refines.ok_spec (h.layout x) hl)
  rw [vals_length] at hs
  exact hs

/-- Every account that satisfies those conditions is accepted, with the layout they give. -/
theorem layout_accepted {m : Model} (h : Refines m) (x : Slice Std.U8) (L : Layout)
    (hc : 109 < x.val.length ∧ 1 ≤ byte (vals x) 109 ∧ byte (vals x) 109 ≤ 5 ∧
      598 + 160 * byte (vals x) 109 + 32 ≤ x.val.length ∧
      ((byte (vals x) (598 + 160 * byte (vals x) 109 + 29) = 0 ∧
          L = mkLayout (byte (vals x) 109)
            (byte (vals x) (598 + 160 * byte (vals x) 109 + 27)) 1145 601) ∨
       (byte (vals x) (598 + 160 * byte (vals x) 109 + 29) = 1 ∧
          L = mkLayout (byte (vals x) 109)
            (byte (vals x) (598 + 160 * byte (vals x) 109 + 27)) 1589 1045))) :
    ∃ l, m.layout x = ok (.Ok l) ∧ m.view l = L := by
  rw [← vals_length x] at hc
  exact Interface.Refines.spec_ok (h.layout x) ((layout_ok_iff (vals x) L).mpr hc)

/-- `layout` refuses, with `InvalidAccountData`, an account without a byte 109, with a component
    count (byte 109) outside 1 to 5, without the 32 header bytes at `598 + 160n`, or with a header
    version byte above 1. -/
theorem layout_refuses {m : Model} (h : Refines m) (x : Slice Std.U8)
    (hc : x.val.length ≤ 109 ∨ byte (vals x) 109 < 1 ∨ 5 < byte (vals x) 109 ∨
      x.val.length < 598 + 160 * byte (vals x) 109 + 32 ∨
      1 < byte (vals x) (598 + 160 * byte (vals x) 109 + 29)) :
    ∃ e, m.layout x = ok (.Err e) ∧ m.code e = BAD := by
  rw [← vals_length x] at hc
  apply Interface.Refines.spec_err (h.layout x)
  unfold layout
  by_cases h1 : (vals x).length ≤ 109
  · rw [if_pos h1]
  rw [if_neg h1]
  by_cases h2 : byte (vals x) 109 < 1 ∨ 5 < byte (vals x) 109
  · rw [if_pos h2]
  rw [if_neg h2]
  by_cases h3 : (vals x).length < 598 + 160 * byte (vals x) 109 + 32
  · rw [if_pos h3]
  have h4 : ¬ byte (vals x) (598 + 160 * byte (vals x) 109 + 29) = 0 := by omega
  have h5 : ¬ byte (vals x) (598 + 160 * byte (vals x) 109 + 29) = 1 := by omega
  rw [if_neg h3, if_neg h4, if_neg h5]

/-- Every refusal of `layout` is `InvalidAccountData`. -/
theorem layout_refusal_code {m : Model} (h : Refines m) (x : Slice Std.U8) (e : m.E)
    (he : m.layout x = ok (.Err e)) : m.code e = BAD :=
  layout_error (vals x) (m.code e) (Interface.Refines.err_spec (h.layout x) he)

/-- In a layout accepted by `layout`, with `n` components and the version-0 or version-1 geometry
    (row stride 1,145 and ring offset 601, or 1,589 and 1,045), component row `r < n` starts at
    `670 + 160n + stride·r` and its ring `ring` bytes later: `Layout::row` and `Layout::ring_at`
    return exactly these offsets (they never panic) when the ring offset fits a `usize`. The
    converter region starts at `670 + 160n + stride·n`, where the `n` component rows end. -/
theorem component_rows {m : Model} (h : Refines m) (x : Slice Std.U8) (l : m.L)
    (hl : m.layout x = ok (.Ok l)) (r : Std.Usize) (hr : r.val < (m.view l).n)
    (hfit : ringAt (m.view l) r.val ≤ Usize.max) :
    1 ≤ (m.view l).n ∧ (m.view l).n ≤ 5 ∧
      (((m.view l).stride = 1145 ∧ (m.view l).ring = 601) ∨
        ((m.view l).stride = 1589 ∧ (m.view l).ring = 1045)) ∧
      (m.view l).converter = 670 + 160 * (m.view l).n + (m.view l).stride * (m.view l).n ∧
      (∃ v, m.row l r = ok v ∧ v.val = 670 + 160 * (m.view l).n + (m.view l).stride * r.val) ∧
      (∃ v, m.ring_at l r = ok v ∧
        v.val = 670 + 160 * (m.view l).n + (m.view l).stride * r.val + (m.view l).ring) := by
  obtain ⟨h1, h2, hg, hrows, hconv, hrow⟩ :=
    layout_rows (vals x) (m.view l) (Interface.Refines.ok_spec (h.layout x) hl)
  obtain ⟨hr1, hr2⟩ := hrow r.val hr
  have hrowfit : row (m.view l) r.val ≤ Usize.max := by
    rw [hr2] at hfit
    omega
  obtain ⟨v, hv, hvv⟩ := h.row l r hrowfit
  obtain ⟨w, hw, hwv⟩ := h.ring_at l r hfit
  refine ⟨h1, h2, hg, by rw [hconv, hrows], ⟨v, hv, ?_⟩, ⟨w, hw, ?_⟩⟩
  · rw [hvv, hr1, hrows]
  · rw [hwv, hr2, hr1, hrows]

/-- Converter row `k` (row `n + k`, `n` the component count) starts `1,797 + 944k` bytes after the
    converter region and its ring 400 bytes after the row: `Layout::row` and `Layout::ring_at`
    return these offsets (they never panic) when the ring offset fits a `usize`. -/
theorem converter_rows {m : Model} (h : Refines m) (l : m.L) (r : Std.Usize)
    (hr : (m.view l).n ≤ r.val) (hfit : ringAt (m.view l) r.val ≤ Usize.max) :
    (∃ v, m.row l r = ok v ∧
      v.val = (m.view l).converter + 1797 + 944 * (r.val - (m.view l).n)) ∧
    (∃ v, m.ring_at l r = ok v ∧
      v.val = (m.view l).converter + 1797 + 944 * (r.val - (m.view l).n) + 400) := by
  have hrw : row (m.view l) r.val =
      (m.view l).converter + 1797 + 944 * (r.val - (m.view l).n) := by
    unfold row
    rw [if_neg (Nat.not_lt.mpr hr)]
  have hra : ringAt (m.view l) r.val = row (m.view l) r.val + 400 := by
    unfold ringAt
    rw [if_neg (Nat.not_lt.mpr hr)]
  have hrowfit : row (m.view l) r.val ≤ Usize.max := by
    rw [hra] at hfit
    omega
  obtain ⟨v, hv, hvv⟩ := h.row l r hrowfit
  obtain ⟨w, hw, hwv⟩ := h.ring_at l r hfit
  exact ⟨⟨v, hv, by rw [hvv, hrw]⟩, ⟨w, hw, by rw [hwv, hra, hrw]⟩⟩

/-! ## Degraded class -/

/-- `classify_degraded` panics (index out of bounds) on an account of at most 109 bytes that
    passes the header test (`MIMIRCSP`, the u16 0 at 8 and 720 at 10): it reads byte 109 before
    its length test. -/
theorem classify_degraded_short_panics {m : Model} (h : Refines m) (x : Slice Std.U8)
    (hl : x.val.length ≤ 109) (hh : cspHeader (vals x)) :
    m.classify_degraded x = fail .arrayOutOfBounds :=
  h.classify_degraded_panics x hl hh

/-- An answer `c` of `classify_degraded` is 0, 1 or 2, given to a header-valid account of at least
    `320 + 80n` bytes (`n` = byte 109): 0 when bytes 104 and 105 are 0 and 4 and bytes 314 to 319
    are zero; the carried class (1 or 2, `carryClass`) when bytes 104 and 105 are 1 and 5 and the
    carry condition holds (u16 at 316 inside the mask 0x039f, byte 318 non-zero, byte 319 0 or 2,
    bytes 216 to 247 zero). -/
theorem classify_degraded_answer {m : Model} (h : Refines m) (x : Slice Std.U8) (c : Std.U8)
    (hc : m.classify_degraded x = ok (.Ok c)) :
    cspHeader (vals x) ∧ 320 + 80 * byte (vals x) 109 ≤ x.val.length ∧
      ((c.val = 0 ∧ byte (vals x) 104 = 0 ∧ byte (vals x) 105 = 4 ∧
          bytes (vals x) 314 6 = List.replicate 6 0) ∨
       (c.val = carryClass (vals x) ∧ byte (vals x) 104 = 1 ∧ byte (vals x) 105 = 5 ∧
          carryOk (vals x))) ∧ c.val ≤ 2 := by
  have hd : ¬ (x.val.length ≤ 109 ∧ cspHeader (vals x)) := fun ⟨h1, h2⟩ => by
    rw [h.classify_degraded_panics x h1 h2] at hc
    exact absurd hc fail_not_ok
  have hs := classifyDegraded_ok (vals x) c.val
    (Interface.Refines.ok_spec (h.classify_degraded x hd) hc)
  rw [vals_length] at hs
  exact hs

/-- `classify_degraded` refuses (`InvalidAccountData`) every account outside the panic case that
    fails the header test, is shorter than `320 + 80n` bytes, or has neither the class-0 bytes nor
    the carried bytes with the carry condition; every refusal of it is `InvalidAccountData`. -/
theorem classify_degraded_refuses {m : Model} (h : Refines m) (x : Slice Std.U8)
    (hd : ¬ (x.val.length ≤ 109 ∧ cspHeader (vals x)))
    (hc : ¬ cspHeader (vals x) ∨ x.val.length < 320 + 80 * byte (vals x) 109 ∨
      (¬ (byte (vals x) 104 = 0 ∧ byte (vals x) 105 = 4 ∧
          bytes (vals x) 314 6 = List.replicate 6 0) ∧
       ¬ (byte (vals x) 104 = 1 ∧ byte (vals x) 105 = 5 ∧ carryOk (vals x)))) :
    ∃ e, m.classify_degraded x = ok (.Err e) ∧ m.code e = BAD := by
  rw [← vals_length x] at hc
  apply Interface.Refines.spec_err (h.classify_degraded x hd)
  unfold classifyDegraded
  by_cases h1 : cspHeader (vals x) ∧ 320 + 80 * byte (vals x) 109 ≤ (vals x).length
  · rw [if_neg (fun hn => hn h1)]
    have h2 : ¬ (byte (vals x) 104 = 0 ∧ byte (vals x) 105 = 4 ∧
        bytes (vals x) 314 6 = List.replicate 6 0) := by
      rcases hc with hc | hc | hc
      · exact absurd h1.1 hc
      · exact absurd h1.2 (Nat.not_le.mpr hc)
      · exact hc.1
    have h3 : ¬ (byte (vals x) 104 = 1 ∧ byte (vals x) 105 = 5 ∧ carryOk (vals x)) := by
      rcases hc with hc | hc | hc
      · exact absurd h1.1 hc
      · exact absurd h1.2 (Nat.not_le.mpr hc)
      · exact hc.2
    rw [if_neg h2, if_neg h3]
  · rw [if_pos h1]

/-- Every refusal of `classify_degraded` is `InvalidAccountData`. -/
theorem classify_degraded_refusal_code {m : Model} (h : Refines m) (x : Slice Std.U8) (e : m.E)
    (he : m.classify_degraded x = ok (.Err e)) : m.code e = BAD := by
  have hd : ¬ (x.val.length ≤ 109 ∧ cspHeader (vals x)) := fun ⟨h1, h2⟩ => by
    rw [h.classify_degraded_panics x h1 h2] at he
    exact absurd he fail_not_ok
  exact classifyDegraded_error (vals x) (m.code e)
    (Interface.Refines.err_spec (h.classify_degraded x hd) he)

/-! ## Component span -/

/-- `component_span_ok` never panics, and it answers `true` exactly when there is at least one
    component, every component slot (the u64 at `360 + 80j` of the snapshot, `j < count`) is
    inside the snapshot, non-zero and between `oldest` and `published`, and `published − oldest`
    is at most `max_span`. -/
theorem component_span_ok_true {m : Model} (h : Refines m) (csp : Slice Std.U8) (count : Std.U8)
    (oldest published maxSpan : Std.U64) :
    m.component_span_ok csp count oldest published maxSpan = ok (.Ok true) ↔
      count.val ≠ 0 ∧
      (∀ j, j < count.val → 360 + 80 * j + 8 ≤ csp.val.length ∧ slotAt (vals csp) j ≠ 0 ∧
        oldest.val ≤ slotAt (vals csp) j ∧ slotAt (vals csp) j ≤ published.val) ∧
      published.val - oldest.val ≤ maxSpan.val := by
  have ho : oldest.val ≤ 2 ^ 64 - 1 := by
    have := oldest.hBounds
    simp only [UScalarTy.numBits] at this
    omega
  rw [← vals_length csp]
  exact (refines_ok_iff (h.component_span_ok csp count oldest published maxSpan) true
    (fun _ ha => ha)).trans (componentSpanOk_true_iff _ _ _ _ _ ho)

/-- `component_span_ok` refuses exactly when, before any zero slot, a component slot (`j < count`)
    lies outside the snapshot. -/
theorem component_span_ok_refuses {m : Model} (h : Refines m) (csp : Slice Std.U8)
    (count : Std.U8) (oldest published maxSpan : Std.U64) :
    (∃ e, m.component_span_ok csp count oldest published maxSpan = ok (.Err e)) ↔
      ∃ j, j < count.val ∧ csp.val.length < 360 + 80 * j + 8 ∧
        ∀ j', j' < j → 360 + 80 * j' + 8 ≤ csp.val.length ∧ slotAt (vals csp) j' ≠ 0 := by
  have hR := h.component_span_ok csp count oldest published maxSpan
  rw [← vals_length csp]
  constructor
  · intro ⟨e, he⟩
    exact ((componentSpanOk_error_iff _ _ _ _ _ _).mp (Interface.Refines.err_spec hR he)).2
  · intro hc
    obtain ⟨e, he, -⟩ := Interface.Refines.spec_err hR
      ((componentSpanOk_error_iff _ _ _ _ _ BAD).mpr ⟨rfl, hc⟩)
    exact ⟨e, he⟩

/-- Every refusal of `component_span_ok` is `InvalidAccountData`. -/
theorem component_span_ok_refusal_code {m : Model} (h : Refines m) (csp : Slice Std.U8)
    (count : Std.U8) (oldest published maxSpan : Std.U64) (e : m.E)
    (he : m.component_span_ok csp count oldest published maxSpan = ok (.Err e)) :
    m.code e = BAD :=
  ((componentSpanOk_error_iff _ _ _ _ _ _).mp
    (Interface.Refines.err_spec (h.component_span_ok csp count oldest published maxSpan) he)).1

/-! ## Snapshot age

  `P` is the publication slot (u64 at 112 of the snapshot), `O` the oldest component slot (u64 at
  136), `A` the publication age and `C` the component age of the CFC image (u16 at 120 and 122). -/

/-- `snapshot_age_ok` refuses (`InvalidAccountData`) a snapshot of fewer than 144 bytes. -/
theorem snapshot_age_ok_short {m : Model} (h : Refines m) (csp cfc : Slice Std.U8)
    (count degraded : Std.U8) (slot : Std.U64) (policyAge : Std.U16) (fr : m.F) (carried : Bool)
    (hs : csp.val.length < 144) :
    ∃ e, m.snapshot_age_ok csp cfc count degraded slot policyAge fr carried = ok (.Err e) ∧
      m.code e = BAD :=
  Interface.Refines.spec_err (h.snapshot_age_ok csp cfc count degraded slot policyAge fr carried)
    (snapshotAgeOk_short _ _ _ _ _ _ _ _ (by rw [vals_length]; exact hs))

/-- Every refusal of `snapshot_age_ok` is `InvalidAccountData`. -/
theorem snapshot_age_ok_refusal_code {m : Model} (h : Refines m) (csp cfc : Slice Std.U8)
    (count degraded : Std.U8) (slot : Std.U64) (policyAge : Std.U16) (fr : m.F) (carried : Bool)
    (e : m.E)
    (he : m.snapshot_age_ok csp cfc count degraded slot policyAge fr carried = ok (.Err e)) :
    m.code e = BAD :=
  snapshotAgeOk_error _ _ _ _ _ _ _ _ _
    (Interface.Refines.err_spec (h.snapshot_age_ok csp cfc count degraded slot policyAge fr carried)
      he)

/-- Class 0, not carried, a snapshot of at least 144 bytes: `snapshot_age_ok` answers `true`
    exactly when `stored::age_ok` holds (`O ≠ 0`, `O ≤ P ≤ slot`, `slot − O` within the policy age
    and within 2 slots for a live read or 8 for a stored read), there is at least one component,
    every component slot is inside the snapshot, non-zero and between `O` and `P`, and
    `P − O ≤ 2` (`COMPOSITE_MAX_COMPONENT_SPAN_SLOTS`). -/
theorem snapshot_age_ok_fresh {m : Model} (h : Refines m) (csp cfc : Slice Std.U8)
    (count degraded : Std.U8) (slot : Std.U64) (policyAge : Std.U16) (fr : m.F)
    (hd : degraded.val = 0) (h144 : 144 ≤ csp.val.length) :
    m.snapshot_age_ok csp cfc count degraded slot policyAge fr false = ok (.Ok true) ↔
      ageOk (leValue (bytes (vals csp) 112 8)) (leValue (bytes (vals csp) 136 8)) slot.val
        (ageBound policyAge.val (m.live fr)) ∧
      count.val ≠ 0 ∧
      (∀ j, j < count.val → 360 + 80 * j + 8 ≤ csp.val.length ∧ slotAt (vals csp) j ≠ 0 ∧
        leValue (bytes (vals csp) 136 8) ≤ slotAt (vals csp) j ∧
        slotAt (vals csp) j ≤ leValue (bytes (vals csp) 112 8)) ∧
      leValue (bytes (vals csp) 112 8) - leValue (bytes (vals csp) 136 8) ≤ 2 := by
  have hR := h.snapshot_age_ok csp cfc count degraded slot policyAge fr false
  rw [hd] at hR
  rw [← vals_length csp] at h144 ⊢
  exact (refines_ok_iff hR true (fun _ ha => ha)).trans
    (snapshotAgeOk_fresh_true_iff _ _ _ _ _ _ h144 (leValue_bytes8_lt _ (vals_lt csp) 136))

/-- Another class, not carried, a snapshot of at least 144 bytes and a CFC image of at least 124:
    `snapshot_age_ok` answers `true` exactly when `A` and `C` are non-zero, the publication is live
    (`stored::age_ok(P, P, slot)` with the live bound) and at most `A` slots old, `O` is non-zero,
    not after `P` and at most `C` slots old, there is at least one component, every component slot
    is inside the snapshot, non-zero and between `O` and `P`, and `P − O ≤ C`. -/
theorem snapshot_age_ok_degraded {m : Model} (h : Refines m) (csp cfc : Slice Std.U8)
    (count degraded : Std.U8) (slot : Std.U64) (policyAge : Std.U16) (fr : m.F)
    (hd : degraded.val ≠ 0) (h144 : 144 ≤ csp.val.length) (h124 : 124 ≤ cfc.val.length) :
    m.snapshot_age_ok csp cfc count degraded slot policyAge fr false = ok (.Ok true) ↔
      leValue (bytes (vals cfc) 120 2) ≠ 0 ∧ leValue (bytes (vals cfc) 122 2) ≠ 0 ∧
      ageOk (leValue (bytes (vals csp) 112 8)) (leValue (bytes (vals csp) 112 8)) slot.val
        (ageBound policyAge.val true) ∧
      slot.val - leValue (bytes (vals csp) 112 8) ≤ leValue (bytes (vals cfc) 120 2) ∧
      leValue (bytes (vals csp) 136 8) ≠ 0 ∧
      leValue (bytes (vals csp) 136 8) ≤ leValue (bytes (vals csp) 112 8) ∧
      slot.val - leValue (bytes (vals csp) 136 8) ≤ leValue (bytes (vals cfc) 122 2) ∧
      count.val ≠ 0 ∧
      (∀ j, j < count.val → 360 + 80 * j + 8 ≤ csp.val.length ∧ slotAt (vals csp) j ≠ 0 ∧
        leValue (bytes (vals csp) 136 8) ≤ slotAt (vals csp) j ∧
        slotAt (vals csp) j ≤ leValue (bytes (vals csp) 112 8)) ∧
      leValue (bytes (vals csp) 112 8) - leValue (bytes (vals csp) 136 8) ≤
        leValue (bytes (vals cfc) 122 2) := by
  have hR := h.snapshot_age_ok csp cfc count degraded slot policyAge fr false
  rw [← vals_length csp] at h144 ⊢
  rw [← vals_length cfc] at h124
  exact (refines_ok_iff hR true (fun _ ha => ha)).trans
    (snapshotAgeOk_degraded_true_iff _ _ _ _ _ _ _ hd h144 h124
      (leValue_bytes8_lt _ (vals_lt csp) 136))

/-- Carried, a snapshot of at least 144 bytes and a CFC image of at least 124: `snapshot_age_ok`
    answers `true` exactly when the class is 1, `A` and `C` are non-zero, `0 < O ≤ P ≤ slot`, there
    is at least one component, and every component slot is inside the snapshot, non-zero and
    between `O` and `min(P, O + C)`. -/
theorem snapshot_age_ok_carried {m : Model} (h : Refines m) (csp cfc : Slice Std.U8)
    (count degraded : Std.U8) (slot : Std.U64) (policyAge : Std.U16) (fr : m.F)
    (h144 : 144 ≤ csp.val.length) (h124 : 124 ≤ cfc.val.length) :
    m.snapshot_age_ok csp cfc count degraded slot policyAge fr true = ok (.Ok true) ↔
      degraded.val = 1 ∧ leValue (bytes (vals cfc) 120 2) ≠ 0 ∧
      leValue (bytes (vals cfc) 122 2) ≠ 0 ∧
      leValue (bytes (vals csp) 136 8) ≠ 0 ∧
      leValue (bytes (vals csp) 136 8) ≤ leValue (bytes (vals csp) 112 8) ∧
      leValue (bytes (vals csp) 112 8) ≤ slot.val ∧
      count.val ≠ 0 ∧
      (∀ j, j < count.val → 360 + 80 * j + 8 ≤ csp.val.length ∧ slotAt (vals csp) j ≠ 0 ∧
        leValue (bytes (vals csp) 136 8) ≤ slotAt (vals csp) j ∧
        slotAt (vals csp) j ≤ min (leValue (bytes (vals csp) 112 8))
          (leValue (bytes (vals csp) 136 8) + leValue (bytes (vals cfc) 122 2))) := by
  have hR := h.snapshot_age_ok csp cfc count degraded slot policyAge fr true
  rw [← vals_length csp] at h144 ⊢
  rw [← vals_length cfc] at h124
  exact (refines_ok_iff hR true (fun _ ha => ha)).trans
    (snapshotAgeOk_carried_true_iff _ _ _ _ _ _ _ h144 h124
      (leValue_bytes8_lt _ (vals_lt csp) 136))

/-! ## Converter feed id, notice kind and facts -/

/-- On an accepted layout with no converter (`s = 0`), `conversion_feed_id` answers `none`. -/
theorem conversion_feed_id_none {m : Model} (h : Refines m) (x : Slice Std.U8) (l : m.L)
    (hl : m.layout x = ok (.Ok l)) (hs : (m.view l).s = 0) :
    m.conversion_feed_id x = ok (.Ok none) := by
  have hL := Interface.Refines.ok_spec (h.layout x) hl
  have hs' : conversionFeedId (vals x) = .ok none := by
    unfold conversionFeedId
    rw [hL]
    dsimp only
    rw [if_pos hs]
  obtain ⟨v, hv, hfv⟩ := Interface.Refines.spec_ok (h.conversion_feed_id x) hs'
  cases v with
  | none => exact hv
  | some a => cases hfv

/-- On an accepted layout with a converter (`s ≠ 0`), `conversion_feed_id` answers the 32 bytes at
    `converter + 16` when they are inside the account. -/
theorem conversion_feed_id_some {m : Model} (h : Refines m) (x : Slice Std.U8) (l : m.L)
    (hl : m.layout x = ok (.Ok l)) (hs : (m.view l).s ≠ 0)
    (hin : (m.view l).converter + 48 ≤ x.val.length) :
    ∃ a, m.conversion_feed_id x = ok (.Ok (some a)) ∧
      a.val.map (·.val) = bytes (vals x) ((m.view l).converter + 16) 32 := by
  have hL := Interface.Refines.ok_spec (h.layout x) hl
  have hin' : (m.view l).converter + 16 + 32 ≤ (vals x).length := by
    rw [vals_length]
    omega
  have hs' : conversionFeedId (vals x) =
      .ok (some (bytes (vals x) ((m.view l).converter + 16) 32)) := by
    unfold conversionFeedId
    rw [hL]
    dsimp only
    rw [if_neg hs, if_pos hin']
  obtain ⟨v, hv, hfv⟩ := Interface.Refines.spec_ok (h.conversion_feed_id x) hs'
  cases v with
  | none => cases hfv
  | some a => exact ⟨a, hv, Option.some.inj hfv⟩

/-- For a composite (`MIMIRCSP`) with a byte 109 (`n`), `notice_kind` returns the byte at
    `336 + 80n` (0 past the end); for any other account the byte at 528 (0 past the end). -/
theorem notice_kind_value {m : Model} (h : Refines m) (x : Slice Std.U8) :
    ∃ v, m.notice_kind x = ok v ∧
      v.val = (if isCsp (vals x) then
        (if 109 < x.val.length then byte (vals x) (336 + 80 * byte (vals x) 109) else 0)
        else byte (vals x) 528) := by
  obtain ⟨v, hv, hvv⟩ := h.notice_kind x
  refine ⟨v, hv, ?_⟩
  rw [hvv, ← vals_length x]
  rfl

/-- `facts` returns (never panics) the 11 joint-observation bytes of a snapshot that holds the bytes
    it reads (168 for a composite, 258 otherwise), copied byte for byte with nothing computed: for a
    composite, bytes 164 to 167 (confidence and dispersion, little-endian u16), two zeros, byte 109,
    two zeros, bytes 106 and 110; otherwise bytes 248 to 251, 255, 256, 252, 253, 254, 106 and 257.
    Every returned byte is 0 or a byte of the snapshot at an offset of at most 257. -/
theorem facts_copied {m : Model} (h : Refines m) (s : Slice Std.U8)
    (hs : factsLen (vals s) ≤ s.val.length) :
    ∃ a, m.facts s = ok a ∧ a.val.map (·.val) = facts (vals s) ∧
      ∀ v ∈ a.val, v.val = 0 ∨ ∃ i, i ≤ 257 ∧ v.val = byte (vals s) i := by
  obtain ⟨a, ha, hv⟩ := h.facts s hs
  obtain ⟨-, hall⟩ := facts_copies (vals s)
  refine ⟨a, ha, hv, fun v hmem => hall v.val ?_⟩
  rw [← hv]
  exact List.mem_map.mpr ⟨v, hmem, rfl⟩

end Headline.OracleComposite
