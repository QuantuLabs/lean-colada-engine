/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OracleComposite

/-!
# Properties of the composite specification

Properties of the composite specification (`Spec/OracleComposite.lean`): what `layout` accepts
and where its rows lie, the degraded classes, the component span as a test on every component
slot, the snapshot age in its three branches, and the refusals with their conditions.

Rust source: `oracle/composite.rs` under `programs/engine/src` at commit edba36ea, as
`Spec.OracleComposite` gives it.

Proven on the specification only; `Headline.OracleComposite` states them on the extracted functions.
-/

@[expose] public section

namespace RealSpec.OracleComposite

/-! ## Byte values -/

/-- A little-endian value of bytes below 256 is below `256 ^ length`. -/
theorem leValue_lt : ∀ (l : List Nat), (∀ b ∈ l, b < 256) → leValue l < 256 ^ l.length
  | [], _ => by simp [leValue]
  | b :: bs, h => by
    have hb := h b List.mem_cons_self
    have ih := leValue_lt bs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [leValue, List.length_cons, Nat.pow_succ]
    omega

/-- Eight bytes below 256 read as a value below `2^64`. -/
theorem leValue_bytes8_lt (x : List Nat) (hx : ∀ b ∈ x, b < 256) (off : Nat) :
    leValue (bytes x off 8) ≤ 2 ^ 64 - 1 := by
  have h1 := leValue_lt (bytes x off 8)
    (fun b hb => hx b (List.mem_of_mem_drop (List.mem_of_mem_take hb)))
  have h2 : (bytes x off 8).length ≤ 8 := by
    simp only [bytes, List.length_take]; exact Nat.min_le_left _ _
  have h3 : 256 ^ (bytes x off 8).length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) h2
  have h4 : (256 : Nat) ^ 8 = 2 ^ 64 := by decide
  omega

/-! ## Layout -/

/-- `layout` accepts exactly an account with a byte 109 that is 1 to 5 (the component count `n`),
    with the 32 header bytes at `598 + 160n` inside it and the header's version byte 0 or 1; the
    layout is then `mkLayout n s 1145 601` (version 0) or `mkLayout n s 1589 1045` (version 1),
    `s` the header's byte 27. -/
theorem layout_ok_iff (x : List Nat) (L : Layout) :
    layout x = .ok L ↔
      109 < x.length ∧ 1 ≤ byte x 109 ∧ byte x 109 ≤ 5 ∧
      598 + 160 * byte x 109 + 32 ≤ x.length ∧
      ((byte x (598 + 160 * byte x 109 + 29) = 0 ∧
          L = mkLayout (byte x 109) (byte x (598 + 160 * byte x 109 + 27)) 1145 601) ∨
       (byte x (598 + 160 * byte x 109 + 29) = 1 ∧
          L = mkLayout (byte x 109) (byte x (598 + 160 * byte x 109 + 27)) 1589 1045)) := by
  unfold layout
  by_cases h1 : x.length ≤ 109
  · rw [if_pos h1]
    exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => by omega⟩
  rw [if_neg h1]
  by_cases h2 : byte x 109 < 1 ∨ 5 < byte x 109
  · rw [if_pos h2]
    exact ⟨fun h => (by cases h), fun ⟨_, ha, hb, _⟩ => by omega⟩
  rw [if_neg h2]
  by_cases h3 : x.length < 598 + 160 * byte x 109 + 32
  · rw [if_pos h3]
    exact ⟨fun h => (by cases h), fun ⟨_, _, _, hc, _⟩ => by omega⟩
  rw [if_neg h3]
  by_cases h4 : byte x (598 + 160 * byte x 109 + 29) = 0
  · rw [if_pos h4]
    constructor
    · intro h
      cases h
      exact ⟨by omega, by omega, by omega, by omega, Or.inl ⟨h4, rfl⟩⟩
    · rintro ⟨-, -, -, -, ⟨-, hL⟩ | ⟨hv, -⟩⟩
      · rw [hL]
      · omega
  rw [if_neg h4]
  by_cases h5 : byte x (598 + 160 * byte x 109 + 29) = 1
  · rw [if_pos h5]
    constructor
    · intro h
      cases h
      exact ⟨by omega, by omega, by omega, by omega, Or.inr ⟨h5, rfl⟩⟩
    · rintro ⟨-, -, -, -, ⟨hv, -⟩ | ⟨-, hL⟩⟩
      · exact absurd hv h4
      · rw [hL]
  rw [if_neg h5]
  exact ⟨fun h => (by cases h), fun ⟨_, _, _, _, h⟩ => by
    rcases h with ⟨hv, _⟩ | ⟨hv, _⟩ <;> omega⟩

/-- Every refusal of `layout` is `InvalidAccountData`. -/
theorem layout_error (x : List Nat) (e : Nat) (h : layout x = .error e) : e = BAD := by
  unfold layout at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h
  split at h
  · cases h
  cases h; rfl

/-- In an accepted layout, component row `r < n` starts `stride·r` after the rows, its ring at
    `ring` after its row; the converter region starts where the `n` component rows end; the row
    stride and ring offset are those of version 0 or of version 1. -/
theorem layout_rows (x : List Nat) (L : Layout) (h : layout x = .ok L) :
    1 ≤ L.n ∧ L.n ≤ 5 ∧ ((L.stride = 1145 ∧ L.ring = 601) ∨ (L.stride = 1589 ∧ L.ring = 1045)) ∧
    L.rows = 670 + 160 * L.n ∧ L.converter = L.rows + L.stride * L.n ∧
    ∀ r, r < L.n → row L r = L.rows + L.stride * r ∧ ringAt L r = row L r + L.ring := by
  obtain ⟨-, h1, h2, -, hv⟩ := (layout_ok_iff x L).mp h
  have hrow : ∀ r, r < L.n → row L r = L.rows + L.stride * r ∧ ringAt L r = row L r + L.ring :=
    fun r hr => by
      unfold ringAt row
      rw [if_pos hr, if_pos hr]
      exact ⟨rfl, rfl⟩
  rcases hv with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact ⟨h1, h2, Or.inl ⟨rfl, rfl⟩, rfl, rfl, hrow⟩
  · exact ⟨h1, h2, Or.inr ⟨rfl, rfl⟩, rfl, rfl, hrow⟩

/-! ## Degraded class -/

/-- The carried class is 1 or 2. -/
theorem carryClass_cases (d : List Nat) : carryClass d = 1 ∨ carryClass d = 2 := by
  unfold carryClass
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- `classify_degraded` answers 0, 1 or 2: 0 for a header-valid account with bytes 104 and 105
    equal to 0 and 4 and bytes 314 to 319 zero; the carried class (1 or 2) for bytes 104 and 105
    equal to 1 and 5 and the carry test passed. -/
theorem classifyDegraded_ok (d : List Nat) (c : Nat) (h : classifyDegraded d = .ok c) :
    cspHeader d ∧ 320 + 80 * byte d 109 ≤ d.length ∧
    ((c = 0 ∧ byte d 104 = 0 ∧ byte d 105 = 4 ∧ bytes d 314 6 = List.replicate 6 0) ∨
     (c = carryClass d ∧ byte d 104 = 1 ∧ byte d 105 = 5 ∧ carryOk d)) ∧ c ≤ 2 := by
  unfold classifyDegraded at h
  by_cases h1 : cspHeader d ∧ 320 + 80 * byte d 109 ≤ d.length
  · rw [if_neg (fun hn => hn h1)] at h
    by_cases h2 : byte d 104 = 0 ∧ byte d 105 = 4 ∧ bytes d 314 6 = List.replicate 6 0
    · rw [if_pos h2] at h
      cases h
      exact ⟨h1.1, h1.2, Or.inl ⟨rfl, h2⟩, by omega⟩
    · rw [if_neg h2] at h
      by_cases h3 : byte d 104 = 1 ∧ byte d 105 = 5 ∧ carryOk d
      · rw [if_pos h3] at h
        cases h
        refine ⟨h1.1, h1.2, Or.inr ⟨rfl, h3⟩, ?_⟩
        rcases carryClass_cases d with h4 | h4 <;> omega
      · rw [if_neg h3] at h
        cases h
  · rw [if_pos h1] at h
    cases h

/-- Every refusal of `classify_degraded` is `InvalidAccountData`. -/
theorem classifyDegraded_error (d : List Nat) (e : Nat) (h : classifyDegraded d = .error e) :
    e = BAD := by
  unfold classifyDegraded at h
  split at h
  · cases h; rfl
  split at h
  · cases h
  split at h
  · cases h
  cases h; rfl

/-! ## Component span -/

/-- The scan refuses only at a component slot outside the account reached before any zero slot. -/
theorem slotScan_error (csp : List Nat) : ∀ (k i mn mx e : Nat),
    slotScan csp i k mn mx = .error e →
    e = BAD ∧ ∃ j, i ≤ j ∧ j < i + k ∧ csp.length < 360 + 80 * j + 8 ∧
      ∀ j', i ≤ j' → j' < j → 360 + 80 * j' + 8 ≤ csp.length ∧ slotAt csp j' ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro i mn mx e h
    rw [slotScan] at h
    cases h
  | succ k ih =>
    intro i mn mx e h
    rw [slotScan] at h
    by_cases h1 : csp.length < 360 + 80 * i + 8
    · rw [if_pos h1] at h
      cases h
      exact ⟨rfl, i, Nat.le_refl _, by omega, h1, fun j' a b => absurd b (by omega)⟩
    rw [if_neg h1] at h
    by_cases h2 : slotAt csp i = 0
    · rw [if_pos h2] at h
      cases h
    rw [if_neg h2] at h
    obtain ⟨he, j, hj1, hj2, hj3, hj4⟩ := ih (i + 1) _ _ e h
    refine ⟨he, j, by omega, by omega, hj3, fun j' a b => ?_⟩
    by_cases hj' : j' = i
    · subst hj'
      exact ⟨by omega, h2⟩
    · exact hj4 j' (by omega) b

/-- The scan refuses at the first component slot outside the account when no zero slot comes
    before it. -/
theorem slotScan_error_of (csp : List Nat) : ∀ (k i mn mx j : Nat), i ≤ j → j < i + k →
    csp.length < 360 + 80 * j + 8 →
    (∀ j', i ≤ j' → j' < j → 360 + 80 * j' + 8 ≤ csp.length ∧ slotAt csp j' ≠ 0) →
    slotScan csp i k mn mx = .error BAD := by
  intro k
  induction k with
  | zero =>
    intro i mn mx j h1 h2 _ _
    omega
  | succ k ih =>
    intro i mn mx j h1 h2 h3 h4
    rw [slotScan]
    by_cases hij : i = j
    · subst hij
      rw [if_pos h3]
    · obtain ⟨hin, hnz⟩ := h4 i (Nat.le_refl _) (by omega)
      rw [if_neg (by omega), if_neg hnz]
      exact ih (i + 1) _ _ j (by omega) (by omega) h3 (fun j' a b => h4 j' (by omega) b)

/-- A completed scan has read every slot of the range inside the account and non-zero; its
    minimum is at most every slot and at most the start minimum, and is the start minimum or one
    of the slots; the same for the maximum. -/
theorem slotScan_some (csp : List Nat) : ∀ (k i mn mx a b : Nat),
    slotScan csp i k mn mx = .ok (some (a, b)) →
    (∀ j, i ≤ j → j < i + k → 360 + 80 * j + 8 ≤ csp.length ∧ slotAt csp j ≠ 0 ∧
      a ≤ slotAt csp j ∧ slotAt csp j ≤ b) ∧
    a ≤ mn ∧ mx ≤ b ∧ (a = mn ∨ ∃ j, i ≤ j ∧ j < i + k ∧ a = slotAt csp j) ∧
    (b = mx ∨ ∃ j, i ≤ j ∧ j < i + k ∧ b = slotAt csp j) := by
  intro k
  induction k with
  | zero =>
    intro i mn mx a b h
    rw [slotScan] at h
    cases h
    exact ⟨fun j h1 h2 => absurd h2 (by omega), Nat.le_refl _, Nat.le_refl _, Or.inl rfl,
      Or.inl rfl⟩
  | succ k ih =>
    intro i mn mx a b h
    rw [slotScan] at h
    by_cases h1 : csp.length < 360 + 80 * i + 8
    · rw [if_pos h1] at h
      cases h
    rw [if_neg h1] at h
    by_cases h2 : slotAt csp i = 0
    · rw [if_pos h2] at h
      cases h
    rw [if_neg h2] at h
    obtain ⟨hall, ha, hb, hae, hbe⟩ := ih (i + 1) _ _ a b h
    refine ⟨fun j hj1 hj2 => ?_, Nat.le_trans ha (Nat.min_le_left _ _),
      Nat.le_trans (Nat.le_max_left _ _) hb, ?_, ?_⟩
    · by_cases hj : j = i
      · subst hj
        exact ⟨by omega, h2, Nat.le_trans ha (Nat.min_le_right _ _),
          Nat.le_trans (Nat.le_max_right _ _) hb⟩
      · exact hall j (by omega) (by omega)
    · rcases hae with hae | ⟨j, hj1, hj2, hj3⟩
      · rcases Nat.le_total mn (slotAt csp i) with hm | hm
        · exact Or.inl (by rw [hae]; exact Nat.min_eq_left hm)
        · exact Or.inr ⟨i, Nat.le_refl _, by omega, by rw [hae]; exact Nat.min_eq_right hm⟩
      · exact Or.inr ⟨j, by omega, by omega, hj3⟩
    · rcases hbe with hbe | ⟨j, hj1, hj2, hj3⟩
      · rcases Nat.le_total mx (slotAt csp i) with hm | hm
        · exact Or.inr ⟨i, Nat.le_refl _, by omega, by rw [hbe]; exact Nat.max_eq_right hm⟩
        · exact Or.inl (by rw [hbe]; exact Nat.max_eq_left hm)
      · exact Or.inr ⟨j, by omega, by omega, hj3⟩

/-- When every slot of the range is inside the account and non-zero, the scan completes. -/
theorem slotScan_complete (csp : List Nat) : ∀ (k i mn mx : Nat),
    (∀ j, i ≤ j → j < i + k → 360 + 80 * j + 8 ≤ csp.length ∧ slotAt csp j ≠ 0) →
    ∃ a b, slotScan csp i k mn mx = .ok (some (a, b)) := by
  intro k
  induction k with
  | zero =>
    intro i mn mx _
    exact ⟨mn, mx, by rw [slotScan]⟩
  | succ k ih =>
    intro i mn mx h
    obtain ⟨hin, hnz⟩ := h i (Nat.le_refl _) (by omega)
    rw [slotScan, if_neg (by omega), if_neg hnz]
    exact ih (i + 1) _ _ (fun j h1 h2 => h j (by omega) (by omega))

/-- `component_span_ok` answers `true` exactly when there is at least one component, every
    component slot is inside the account, non-zero and between `oldest` and `published`, and
    `published − oldest` is at most `max_span`. (Its test `maximum − minimum ≤ max_span` then
    holds as well.) -/
theorem componentSpanOk_true_iff (csp : List Nat) (count oldest published maxSpan : Nat)
    (ho : oldest ≤ 2 ^ 64 - 1) :
    componentSpanOk csp count oldest published maxSpan = .ok true ↔
      count ≠ 0 ∧
      (∀ j, j < count → 360 + 80 * j + 8 ≤ csp.length ∧ slotAt csp j ≠ 0 ∧
        oldest ≤ slotAt csp j ∧ slotAt csp j ≤ published) ∧
      published - oldest ≤ maxSpan := by
  unfold componentSpanOk
  constructor
  · intro h
    cases hs : slotScan csp 0 count (2 ^ 64 - 1) 0 with
    | error e =>
      rw [hs] at h
      cases h
    | ok o =>
      rw [hs] at h
      cases o with
      | none => cases h
      | some p =>
        obtain ⟨a, b⟩ := p
        have hd := of_decide_eq_true (Except.ok.inj h)
        obtain ⟨hc, h1, h2, -, -, h5⟩ := hd
        obtain ⟨hall, -, -, -, -⟩ := slotScan_some csp count 0 _ _ a b hs
        refine ⟨hc, fun j hj => ?_, h5⟩
        obtain ⟨q1, q2, q3, q4⟩ := hall j (Nat.zero_le _) (by omega)
        exact ⟨q1, q2, by omega, by omega⟩
  · rintro ⟨hc, hall, hspan⟩
    obtain ⟨a, b, hs⟩ := slotScan_complete csp count 0 (2 ^ 64 - 1) 0
      (fun j _ h2 => ⟨(hall j (by omega)).1, (hall j (by omega)).2.1⟩)
    rw [hs]
    obtain ⟨hall', ha, hb, hae, hbe⟩ := slotScan_some csp count 0 _ _ a b hs
    have h0 := hall' 0 (Nat.le_refl _) (by omega)
    have h0' := hall 0 (by omega)
    have hoa : oldest ≤ a := by
      rcases hae with hae | ⟨j, -, hj2, hj3⟩
      · omega
      · rw [hj3]; exact (hall j (by omega)).2.2.1
    have hbp : b ≤ published := by
      rcases hbe with hbe | ⟨j, -, hj2, hj3⟩
      · omega
      · rw [hj3]; exact (hall j (by omega)).2.2.2
    show Except.ok (decide _) = _
    rw [decide_eq_true ⟨hc, hoa, hbp, by omega, by omega, hspan⟩]

/-- `component_span_ok` refuses exactly at the first component slot outside the account, when no
    zero slot comes before it; the refusal is `InvalidAccountData`. -/
theorem componentSpanOk_error_iff (csp : List Nat) (count oldest published maxSpan e : Nat) :
    componentSpanOk csp count oldest published maxSpan = .error e ↔
      e = BAD ∧ ∃ j, j < count ∧ csp.length < 360 + 80 * j + 8 ∧
        ∀ j', j' < j → 360 + 80 * j' + 8 ≤ csp.length ∧ slotAt csp j' ≠ 0 := by
  unfold componentSpanOk
  constructor
  · intro h
    cases hs : slotScan csp 0 count (2 ^ 64 - 1) 0 with
    | error e' =>
      rw [hs] at h
      have he : e' = e := Except.error.inj h
      subst he
      obtain ⟨he, j, -, hj2, hj3, hj4⟩ := slotScan_error csp count 0 _ _ e' hs
      exact ⟨he, j, by omega, hj3, fun j' h' => hj4 j' (Nat.zero_le _) h'⟩
    | ok o =>
      rw [hs] at h
      cases o with
      | none => cases h
      | some p => obtain ⟨a, b⟩ := p; cases h
  · rintro ⟨rfl, j, hj, hj3, hj4⟩
    rw [slotScan_error_of csp count 0 _ _ j (Nat.zero_le _) (by omega) hj3
      (fun j' _ h' => hj4 j' h')]

/-! ## Snapshot age -/

/-- A snapshot of fewer than 144 bytes is refused. -/
theorem snapshotAgeOk_short (csp cfc : List Nat) (count degraded slot policyAge : Nat)
    (live carried : Bool) (h : csp.length < 144) :
    snapshotAgeOk csp cfc count degraded slot policyAge live carried = .error BAD := by
  unfold snapshotAgeOk
  rw [if_pos h]

/-- Every refusal of `snapshot_age_ok` is `InvalidAccountData`. -/
theorem snapshotAgeOk_error (csp cfc : List Nat) (count degraded slot policyAge : Nat)
    (live carried : Bool) (e : Nat)
    (h : snapshotAgeOk csp cfc count degraded slot policyAge live carried = .error e) :
    e = BAD := by
  unfold snapshotAgeOk at h
  split at h
  · cases h; rfl
  split at h
  · split at h
    · cases h; rfl
    split at h
    · exact ((componentSpanOk_error_iff _ _ _ _ _ _).mp h).1
    · cases h
  split at h
  · split at h
    · exact ((componentSpanOk_error_iff _ _ _ _ _ _).mp h).1
    · cases h
  split at h
  · cases h; rfl
  split at h
  · exact ((componentSpanOk_error_iff _ _ _ _ _ _).mp h).1
  · cases h

/-- Class 0, not carried: `true` exactly when the publication passes `stored::age_ok` with the
    bound of the mode (oldest component slot `O` non-zero, `O ≤ published ≤ slot`, `slot − O`
    within the policy age and 2 slots live or 8 stored) and the component span holds within
    2 slots. -/
theorem snapshotAgeOk_fresh_true_iff (csp cfc : List Nat) (count slot policyAge : Nat)
    (live : Bool) (h144 : 144 ≤ csp.length) (ho : leValue (bytes csp 136 8) ≤ 2 ^ 64 - 1) :
    snapshotAgeOk csp cfc count 0 slot policyAge live false = .ok true ↔
      ageOk (leValue (bytes csp 112 8)) (leValue (bytes csp 136 8)) slot
        (ageBound policyAge live) ∧
      count ≠ 0 ∧
      (∀ j, j < count → 360 + 80 * j + 8 ≤ csp.length ∧ slotAt csp j ≠ 0 ∧
        leValue (bytes csp 136 8) ≤ slotAt csp j ∧ slotAt csp j ≤ leValue (bytes csp 112 8)) ∧
      leValue (bytes csp 112 8) - leValue (bytes csp 136 8) ≤ 2 := by
  unfold snapshotAgeOk
  rw [if_neg (by omega), if_neg Bool.false_ne_true, if_pos rfl]
  by_cases hage : ageOk (leValue (bytes csp 112 8)) (leValue (bytes csp 136 8)) slot
      (ageBound policyAge live)
  · rw [if_pos hage, componentSpanOk_true_iff _ _ _ _ _ ho]
    exact ⟨fun h => ⟨hage, h⟩, fun h => h.2⟩
  · rw [if_neg hage]
    exact ⟨fun h => (by cases h), fun h => absurd h.1 hage⟩

/-- Another class, not carried, with a CFC image of at least 124 bytes: `true` exactly when both
    CFC bounds (publication age `A`, u16 at 120; component age `C`, u16 at 122) are non-zero, the
    publication is live (`age_ok(published, published, slot)` with the live bound) and at most `A`
    slots old, the oldest component slot `O` is non-zero, not after the publication, at most `C`
    slots old, and the component span holds within `C`. -/
theorem snapshotAgeOk_degraded_true_iff (csp cfc : List Nat) (count degraded slot policyAge : Nat)
    (live : Bool) (hd : degraded ≠ 0) (h144 : 144 ≤ csp.length) (h124 : 124 ≤ cfc.length)
    (ho : leValue (bytes csp 136 8) ≤ 2 ^ 64 - 1) :
    snapshotAgeOk csp cfc count degraded slot policyAge live false = .ok true ↔
      leValue (bytes cfc 120 2) ≠ 0 ∧ leValue (bytes cfc 122 2) ≠ 0 ∧
      ageOk (leValue (bytes csp 112 8)) (leValue (bytes csp 112 8)) slot (ageBound policyAge true) ∧
      slot - leValue (bytes csp 112 8) ≤ leValue (bytes cfc 120 2) ∧
      leValue (bytes csp 136 8) ≠ 0 ∧ leValue (bytes csp 136 8) ≤ leValue (bytes csp 112 8) ∧
      slot - leValue (bytes csp 136 8) ≤ leValue (bytes cfc 122 2) ∧
      count ≠ 0 ∧
      (∀ j, j < count → 360 + 80 * j + 8 ≤ csp.length ∧ slotAt csp j ≠ 0 ∧
        leValue (bytes csp 136 8) ≤ slotAt csp j ∧ slotAt csp j ≤ leValue (bytes csp 112 8)) ∧
      leValue (bytes csp 112 8) - leValue (bytes csp 136 8) ≤ leValue (bytes cfc 122 2) := by
  unfold snapshotAgeOk
  rw [if_neg (by omega), if_neg Bool.false_ne_true, if_neg hd, if_neg (by omega)]
  by_cases hc : leValue (bytes cfc 120 2) ≠ 0 ∧ leValue (bytes cfc 122 2) ≠ 0 ∧
      ageOk (leValue (bytes csp 112 8)) (leValue (bytes csp 112 8)) slot (ageBound policyAge true) ∧
      slot - leValue (bytes csp 112 8) ≤ leValue (bytes cfc 120 2) ∧
      leValue (bytes csp 136 8) ≠ 0 ∧ leValue (bytes csp 136 8) ≤ leValue (bytes csp 112 8) ∧
      slot - leValue (bytes csp 136 8) ≤ leValue (bytes cfc 122 2)
  · rw [if_pos hc, componentSpanOk_true_iff _ _ _ _ _ ho]
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hc
    exact ⟨fun h => ⟨c1, c2, c3, c4, c5, c6, c7, h⟩,
      fun ⟨_, _, _, _, _, _, _, h⟩ => h⟩
  · rw [if_neg hc]
    exact ⟨fun h => (by cases h), fun ⟨c1, c2, c3, c4, c5, c6, c7, _⟩ =>
      absurd ⟨c1, c2, c3, c4, c5, c6, c7⟩ hc⟩

/-- Carried, with a CFC image of at least 124 bytes: `true` exactly when the class is 1, both CFC
    bounds are non-zero, `0 < O ≤ published ≤ slot`, and every component slot is inside the
    account, non-zero and between `O` and `min(published, O + C)` (the span bound is the
    component age `C`). -/
theorem snapshotAgeOk_carried_true_iff (csp cfc : List Nat) (count degraded slot policyAge : Nat)
    (live : Bool) (h144 : 144 ≤ csp.length) (h124 : 124 ≤ cfc.length)
    (ho : leValue (bytes csp 136 8) ≤ 2 ^ 64 - 1) :
    snapshotAgeOk csp cfc count degraded slot policyAge live true = .ok true ↔
      degraded = 1 ∧ leValue (bytes cfc 120 2) ≠ 0 ∧ leValue (bytes cfc 122 2) ≠ 0 ∧
      leValue (bytes csp 136 8) ≠ 0 ∧ leValue (bytes csp 136 8) ≤ leValue (bytes csp 112 8) ∧
      leValue (bytes csp 112 8) ≤ slot ∧
      count ≠ 0 ∧
      (∀ j, j < count → 360 + 80 * j + 8 ≤ csp.length ∧ slotAt csp j ≠ 0 ∧
        leValue (bytes csp 136 8) ≤ slotAt csp j ∧
        slotAt csp j ≤ min (leValue (bytes csp 112 8))
          (leValue (bytes csp 136 8) + leValue (bytes cfc 122 2))) := by
  unfold snapshotAgeOk
  rw [if_neg (by omega), if_pos rfl, if_neg (by omega)]
  by_cases hc : degraded = 1 ∧ leValue (bytes cfc 120 2) ≠ 0 ∧ leValue (bytes cfc 122 2) ≠ 0 ∧
      leValue (bytes csp 136 8) ≠ 0 ∧ leValue (bytes csp 136 8) ≤ leValue (bytes csp 112 8) ∧
      leValue (bytes csp 112 8) ≤ slot
  · rw [if_pos hc, componentSpanOk_true_iff _ _ _ _ _ ho]
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨c1, c2, c3, c4, c5, c6, h1, h2⟩
    · rintro ⟨-, -, -, -, -, -, h1, h2⟩
      exact ⟨h1, h2, by omega⟩
  · rw [if_neg hc]
    exact ⟨fun h => (by cases h), fun ⟨c1, c2, c3, c4, c5, c6, _⟩ =>
      absurd ⟨c1, c2, c3, c4, c5, c6⟩ hc⟩

/-! ## Facts -/

/-- `facts` has 11 bytes, each a byte of the account or 0: it copies, it computes nothing. -/
theorem facts_copies (s : List Nat) :
    (facts s).length = 11 ∧ ∀ v ∈ facts s, v = 0 ∨ ∃ i, i ≤ 257 ∧ v = byte s i := by
  unfold facts
  split
  · refine ⟨rfl, ?_⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      first | exact Or.inl rfl | exact Or.inr ⟨_, by decide, rfl⟩
  · refine ⟨rfl, ?_⟩
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      exact Or.inr ⟨_, by decide, rfl⟩

end RealSpec.OracleComposite
