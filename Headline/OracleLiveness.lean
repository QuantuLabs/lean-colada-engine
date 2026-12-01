/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleLiveness

/-!
# Headline theorems on the extracted `carried_shape`

Headline theorems on the extracted `carried_shape`, `validate_degraded`, `classify` and `t2` of
`oracle::liveness`, from `Interface.OracleLiveness`: none of them panics or fails; `classify`
answers `Malformed(Header)` without a valid header, `Fresh` exactly on a valid header with status
byte 104 zero and zero liveness bytes 156..188, `Malformed(LivenessVersion)` when those bytes are
not zero, and otherwise the answer of `validate_degraded`, a refusal of which is
`Malformed(rule)`; a `Degraded` or `Cold` answer carries the fields it reads and the checks it
passed; `t2` holds exactly on a degraded snapshot without a price published at the current slot
and not after the current unix time.

The theorems take the `Refines` statements of `Interface.OracleLiveness` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleLiveness
open Interface.OracleLiveness Spec.OracleLiveness

/-- An answer of `classify` reads as the specification's classification of the byte values. -/
theorem classify_live {m : Model} (h : Refines m) {x : Slice Std.U8} {l : m.Liveness}
    (hl : m.classify x = ok l) : m.live l = classify (vals x) := by
  obtain ⟨l', h1, h2⟩ := h.classify x
  rw [hl] at h1
  rw [Result.ok_injective h1]; exact h2

/-- `classify` never panics or fails, on any slice. -/
theorem classify_never_fails {m : Model} (h : Refines m) (x : Slice Std.U8) :
    ∃ l, m.classify x = ok l :=
  let ⟨l, hl, _⟩ := h.classify x; ⟨l, hl⟩

/-- Without a valid header (length 512, magic `MIMIRSNP`, version 0, length field 512), `classify`
    answers `Malformed(Header)`. -/
theorem classify_bad_header {m : Model} (h : Refines m) {x : Slice Std.U8}
    (hh : headerOk (vals x) = false) {l : m.Liveness} (hl : m.classify x = ok l) :
    m.live l = .malformed .header := by
  rw [classify_live h hl]; exact Spec.OracleLiveness.classify_header hh

/-- `classify` answers `Fresh` exactly on a valid header, status byte 104 zero and zero liveness
    bytes 156..188. -/
theorem classify_fresh_iff {m : Model} (h : Refines m) {x : Slice Std.U8} {l : m.Liveness}
    (hl : m.classify x = ok l) :
    m.live l = .fresh ↔
      headerOk (vals x) = true ∧ b8 (vals x) 104 = 0 ∧ zeros (vals x) 156 188 = true := by
  rw [classify_live h hl]; exact Spec.OracleLiveness.classify_fresh_iff (vals x)

/-- Every `Malformed(r)` answer of `classify` is one of three refusals: no valid header (rule
    `Header`); status byte 104 zero with nonzero liveness bytes 156..188 (rule `LivenessVersion`);
    status byte 104 nonzero and the refusal `r` of `validate_degraded`, whose rules and conditions
    are the `need` checks of `Spec.OracleLiveness.validateDegraded` in their Rust order. -/
theorem classify_malformed {m : Model} (h : Refines m) {x : Slice Std.U8} {l : m.Liveness}
    (hl : m.classify x = ok l) {r : Spec.OracleLiveness.Rule} (hm : m.live l = .malformed r) :
    (headerOk (vals x) = false ∧ r = .header) ∨
      (headerOk (vals x) = true ∧ b8 (vals x) 104 = 0 ∧ zeros (vals x) 156 188 = false ∧
        r = .livenessVersion) ∨
      (headerOk (vals x) = true ∧ b8 (vals x) 104 ≠ 0 ∧ validateDegraded (vals x) = .error r) := by
  rw [classify_live h hl] at hm
  by_cases hh : headerOk (vals x) = true
  · right
    by_cases h0 : b8 (vals x) 104 = 0
    · left
      by_cases hz : zeros (vals x) 156 188 = true
      · simp [Spec.OracleLiveness.classify, hh, h0, hz] at hm
      · simp [Spec.OracleLiveness.classify, hh, h0, hz] at hm
        exact ⟨hh, h0, by simpa using hz, by first | exact hm.symm | exact hm⟩
    · right
      refine ⟨hh, h0, ?_⟩
      cases hv : validateDegraded (vals x) with
      | ok l' =>
        simp [Spec.OracleLiveness.classify, hh, h0, hv] at hm
        rcases validateDegraded_ok_shape hv with ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, e⟩ <;>
          simp [e] at hm
      | error r' =>
        simp [Spec.OracleLiveness.classify, hh, h0, hv] at hm
        rw [hm]
  · left
    simp [Spec.OracleLiveness.classify, hh] at hm
    exact ⟨by simpa using hh, by first | exact hm.symm | exact hm⟩

/-- With a valid header and status byte 104 nonzero, `classify` answers what `validate_degraded`
    answers, a refusal `r` as `Malformed(r)`. -/
theorem classify_validated {m : Model} (h : Refines m) {x : Slice Std.U8} {l : m.Liveness}
    (hl : m.classify x = ok l) (hh : headerOk (vals x) = true) (h0 : b8 (vals x) 104 ≠ 0) :
    m.live l = match validateDegraded (vals x) with
      | .ok l' => l'
      | .error r => .malformed r := by
  rw [classify_live h hl]
  simp [Spec.OracleLiveness.classify, hh, h0]
  cases validateDegraded (vals x) <;> rfl

/-- A `Degraded` answer comes with a valid header, status byte 104 equal to 1, a price state 1 or
    2 read at 185, a nonzero condition read at 180, `0 < since ≤ published slot`, a nonzero carried
    slot not after the published slot, a carried shape, and the carried interval
    `0 < lower ≤ price ≤ upper` read at 216, 200, 232. -/
theorem classify_degraded {m : Model} (h : Refines m) {x : Slice Std.U8} {l : m.Liveness}
    (hl : m.classify x = ok l) {ps cond since lo p hi : Nat}
    (hd : m.live l = .degraded ps cond since lo p hi) :
    headerOk (vals x) = true ∧ b8 (vals x) 104 = 1 ∧ (ps = 1 ∨ ps = 2) ∧ ps = b8 (vals x) 185 ∧
      cond = u16 (vals x) 180 ∧ cond ≠ 0 ∧ since = u64 (vals x) 172 ∧ 0 < since ∧
      since ≤ u64 (vals x) 156 ∧ u64 (vals x) 116 ≠ 0 ∧ u64 (vals x) 116 ≤ u64 (vals x) 156 ∧
      carriedShape (vals x) = true ∧ lo = u128 (vals x) 216 ∧ p = u128 (vals x) 200 ∧
      hi = u128 (vals x) 232 ∧ 0 < lo ∧ lo ≤ p ∧ p ≤ hi := by
  rw [classify_live h hl] at hd; exact Spec.OracleLiveness.classify_degraded hd

/-- A `Cold` answer comes with a valid header, status byte 104 equal to 1, a zero carried slot,
    no price (state 2), a zero freshness byte 108, a nonzero condition, `0 < since ≤ published
    slot` and a nonzero plan hash (bytes 262..294). -/
theorem classify_cold {m : Model} (h : Refines m) {x : Slice Std.U8} {l : m.Liveness}
    (hl : m.classify x = ok l) {cond since : Nat} (hc : m.live l = .cold cond since) :
    headerOk (vals x) = true ∧ b8 (vals x) 104 = 1 ∧ u64 (vals x) 116 = 0 ∧
      b8 (vals x) 185 = 2 ∧ b8 (vals x) 108 = 0 ∧ cond = u16 (vals x) 180 ∧ cond ≠ 0 ∧
      since = u64 (vals x) 172 ∧ 0 < since ∧ since ≤ u64 (vals x) 156 ∧
      zeros (vals x) 262 294 = false := by
  rw [classify_live h hl] at hc; exact Spec.OracleLiveness.classify_cold hc

/-- `t2` never panics or fails. -/
theorem t2_never_fails {m : Model} (h : Refines m) (x : Slice Std.U8) (nowSlot : Std.U64)
    (nowUnix : Std.I64) : ∃ b, m.t2 x nowSlot nowUnix = ok b :=
  ⟨_, h.t2 x nowSlot nowUnix⟩

/-- `t2` holds exactly when `classify` answers `Degraded` without a price (state 2), the published
    slot (bytes 156..164) is the current slot and the published unix time (bytes 164..172, signed)
    is not after the current one. -/
theorem t2_iff {m : Model} (h : Refines m) (x : Slice Std.U8) (nowSlot : Std.U64)
    (nowUnix : Std.I64) :
    m.t2 x nowSlot nowUnix = ok true ↔
      (∃ l cond since lo p hi, m.classify x = ok l ∧ m.live l = .degraded 2 cond since lo p hi) ∧
        u64 (vals x) 156 = nowSlot.val ∧ i64 (vals x) 164 ≤ nowUnix.val := by
  rw [h.t2]
  have e : (ok (t2 (vals x) nowSlot.val nowUnix.val) = ok true) ↔
      t2 (vals x) nowSlot.val nowUnix.val = true :=
    ⟨fun e => Result.ok_injective e, fun e => by rw [e]⟩
  rw [e, Spec.OracleLiveness.t2_iff]
  obtain ⟨l, hl, hlv⟩ := h.classify x
  constructor
  · rintro ⟨⟨cond, since, lo, p, hi, hc⟩, h1, h2⟩
    exact ⟨⟨l, cond, since, lo, p, hi, hl, hlv.trans hc⟩, h1, h2⟩
  · rintro ⟨⟨l', cond, since, lo, p, hi, hl', hc⟩, h1, h2⟩
    exact ⟨⟨cond, since, lo, p, hi, (classify_live h hl').symm.trans hc⟩, h1, h2⟩

/-- When `t2` holds the snapshot has a valid header, a carried shape and the carried interval
    `0 < lower ≤ price ≤ upper`. -/
theorem t2_degraded {m : Model} (h : Refines m) {x : Slice Std.U8} {nowSlot : Std.U64}
    {nowUnix : Std.I64} (ht : m.t2 x nowSlot nowUnix = ok true) :
    headerOk (vals x) = true ∧ carriedShape (vals x) = true ∧ 0 < u128 (vals x) 216 ∧
      u128 (vals x) 216 ≤ u128 (vals x) 200 ∧ u128 (vals x) 200 ≤ u128 (vals x) 232 := by
  rw [h.t2] at ht
  exact Spec.OracleLiveness.t2_degraded (Result.ok_injective ht)

/-- On a slice of at least 512 bytes, an accepted carried shape has its interval
    `0 < lower ≤ price ≤ upper`. -/
theorem carried_shape_interval {m : Model} (h : Refines m) {x : Slice Std.U8}
    (hx : 512 ≤ x.val.length) (hc : m.carried_shape x = ok true) :
    0 < u128 (vals x) 216 ∧ u128 (vals x) 216 ≤ u128 (vals x) 200 ∧
      u128 (vals x) 200 ≤ u128 (vals x) 232 := by
  rw [h.carried_shape x hx] at hc
  exact interval_of_carriedShape (Result.ok_injective hc)

/-- On a slice of at least 512 bytes, `validate_degraded` never panics or fails, and an accepted
    answer is `Degraded` or `Cold`, never `Fresh` nor `Malformed`. -/
theorem validate_degraded_accepts {m : Model} (h : Refines m) {x : Slice Std.U8}
    (hx : 512 ≤ x.val.length) :
    ∃ r, m.validate_degraded x = ok r ∧ ∀ l, r = .Ok l →
      (∃ ps cond since lo p hi, m.live l = .degraded ps cond since lo p hi) ∨
        ∃ cond since, m.live l = .cold cond since := by
  obtain ⟨r, h1, h2⟩ := h.validate_degraded x hx
  refine ⟨r, h1, fun l hr => ?_⟩
  subst hr
  exact validateDegraded_ok_shape h2.symm

/-- On a slice of at least 512 bytes, a refusal of `validate_degraded` is the specification's
    refusal with the same rule. -/
theorem validate_degraded_refusal {m : Model} (h : Refines m) {x : Slice Std.U8}
    (hx : 512 ≤ x.val.length) {e : m.Rule} (hv : m.validate_degraded x = ok (.Err e)) :
    validateDegraded (vals x) = .error (m.rule e) := by
  obtain ⟨r, h1, h2⟩ := h.validate_degraded x hx
  rw [hv] at h1
  rw [← Result.ok_injective h1] at h2
  exact h2.symm

/-- With a valid header and status byte 104 nonzero, `classify` answers `Malformed(r)` exactly when
    `r` is the rule of the first check of `validate_degraded` that fails, in the Rust order
    (`Spec.OracleLiveness.checks`: the nine common checks, then those of the cold branch or of the
    degraded branch, each with its condition). -/
theorem classify_refusal_first {m : Model} (h : Refines m) {x : Slice Std.U8} {l : m.Liveness}
    (hl : m.classify x = ok l) (hh : headerOk (vals x) = true) (h0 : b8 (vals x) 104 ≠ 0)
    (r : Spec.OracleLiveness.Rule) :
    m.live l = .malformed r ↔ firstFail (checks (vals x)) = some r := by
  rw [classify_live h hl]
  have e := validateDegraded_error_iff (vals x)
  simp only [Spec.OracleLiveness.classify, hh, h0, Bool.true_eq_false, ↓reduceIte]
  cases hv : validateDegraded (vals x) with
  | ok l' =>
    constructor
    · intro hm
      rcases validateDegraded_ok_shape hv with ⟨_, _, _, _, _, _, e1⟩ | ⟨_, _, e1⟩ <;>
        simp [e1] at hm
    · intro hf
      have h2 := (e r).mpr hf
      rw [hv] at h2; cases h2
  | error r' =>
    have hf := (e r').mp hv
    simp [hf]

end Headline.OracleLiveness
