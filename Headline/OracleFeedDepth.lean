/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleFeedDepth

/-!
# Headline theorems on the extracted `feed_depth_usd` and `live_cap` of `oracle::admission`

Headline theorems on the extracted `feed_depth_usd` and `live_cap` of `oracle::admission`, from
`Interface.OracleFeedDepth`, for every answer of `classic_live_depth`: its error is passed on;
for a model whose `classic_live_depth` answers on data of at most 650 bytes, that data is refused
(`feed_depth_short`; the program's three functions fail on such data, oracle/evidence.rs:398 and
:399 reading bytes 649 and 650: `Interface.OracleFeedDepthDomain.FailsOutside`, and the census
row of `feed_depth_usd` cites `DC2.FeedDepthTotal.feed_depth_usd_total`, which states that failure
for every input); an accepted 6-decimal depth is at most the live depth and at most the
completed depth of every counted row; a counted row whose window is not ready refuses; a
9-decimal depth is the conversion of the rows' depth through the snapshot's lower bound; every
refusal of `feed_depth_usd` is one of its refusals with their codes (short data, the first
refusing row, then a missing configuration, a quotation in neither 6 nor 9 decimals, a missing
lower bound, a conversion that refuses), each of which refuses; an
accepted live cap is the budget of that depth and never passes the FeedOI cap; `live_cap` refuses
exactly on a refusal of that feed depth (same code) or on a budget product that leaves 128 bits
(`InvalidAccountData`).

The theorems take the `Refines` statements of `Interface.OracleFeedDepth` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleFeedDepth
open Interface Interface.OracleFeedDepth Spec.OracleFeedDepth

/-- An error of the live depth is the answer of `feed_depth_usd`; it never panics. -/
theorem feed_depth_live_error {m : Model} (h : Refines m) (x : Slice Std.U8) (minEnd : Std.U64)
    {e : m.E} (hl : m.classic_live_depth x = ok (.Err e)) :
    ∃ e', m.feed_depth_usd x minEnd = ok (.Err e') ∧ m.code e' = m.code e :=
  (h.feed_depth_usd x minEnd _ hl).spec_err rfl

/-- On data of at most 650 bytes (no snapshot flag byte), a live depth gives `InvalidAccountData`;
    it never panics.

    For the program's `classic_live_depth`, which fails on at most 650 bytes, the two premises
    `hl` and `hs` never hold together: the theorem states nothing about the program, whose three
    functions fail on such data (`Interface.OracleFeedDepthDomain.FailsOutside`). -/
theorem feed_depth_short {m : Model} (h : Refines m) (x : Slice Std.U8) (minEnd : Std.U64)
    {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live)) (hs : x.val.length ≤ 650) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have hv : (vals x).length ≤ H_S := by unfold vals H_S; rw [List.length_map]; exact hs
  exact (h.feed_depth_usd x minEnd _ hl).spec_err (feedDepthUsd_short live.val minEnd.val hv)

theorem okE {m : Model} (h : Refines m) {x : Slice Std.U8} {minEnd : Std.U64} {live : Std.U128}
    (hl : m.classic_live_depth x = ok (.Ok live)) {d : Std.U128} {k : Std.Usize}
    (hx : m.feed_depth_usd x minEnd = ok (.Ok (d, k))) :
    feedDepthUsd (.ok live.val) (vals x) minEnd.val = .ok (d.val, k.val) :=
  (h.feed_depth_usd x minEnd _ hl).ok_spec hx

/-- An accepted feed depth `d` quoted in 6 decimals (byte 119 of the configuration is 6) is at most
    the live depth and at most the completed depth of every counted row `r < n`; every row `r < n`
    was accepted, and the count `k` is at most `n`. -/
theorem feed_depth_six {m : Model} (h : Refines m) {x : Slice Std.U8} {minEnd : Std.U64}
    {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live))
    (h6 : (vals x)[CONFIG_IMAGE + 119]! = 6) {d : Std.U128} {k : Std.Usize}
    (hx : m.feed_depth_usd x minEnd = ok (.Ok (d, k))) :
    d.val ≤ live.val ∧ k.val ≤ (vals x)[H_N]! ∧
      ∀ r < (vals x)[H_N]!, row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r = .ok none ∨
        ∃ c, row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r = .ok (some c) ∧
          d.val ≤ c :=
  feedDepthUsd_six h6 (okE h hl hx)

/-- A counted row `r < n` (inside the data, its mask bit set) whose completed window is not ready
    (version not 1, end slot 0 or before `minEnd`, or completed depth 0) makes `feed_depth_usd`
    refuse; it never panics. -/
theorem feed_depth_not_ready {m : Model} (h : Refines m) (x : Slice Std.U8) (minEnd : Std.U64)
    {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live)) (hs : 650 < x.val.length)
    {r : Nat} (hr : r < (vals x)[H_N]!) (hin : ringAt r + RING_LEN ≤ (vals x).length)
    (hm : le (bytes (vals x) MASK_AT 8) &&& maskBit (bytes (vals x) (ringAt r) RING_LEN)[48]! ≠ 0)
    (hn : le (bytes (bytes (vals x) (ringAt r) RING_LEN) 50 2) ≠ 1 ∨
      le (bytes (bytes (vals x) (ringAt r) RING_LEN) 448 8) = 0 ∨
      le (bytes (bytes (vals x) (ringAt r) RING_LEN) 448 8) < minEnd.val ∨
      le (bytes (bytes (vals x) (ringAt r) RING_LEN) 480 16) = 0) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) := by
  have hv : H_S < (vals x).length := by unfold vals H_S; rw [List.length_map]; exact hs
  obtain ⟨e', he'⟩ := feedDepthUsd_row_error (depth := live.val) hv hr (row_not_ready hin hm hn)
  obtain ⟨e, hx, -⟩ := (h.feed_depth_usd x minEnd _ hl).spec_err he'
  exact ⟨e, hx⟩

/-- An accepted feed depth quoted in 9 decimals (SOL) with the snapshot flag set is
    `sampledFloorUsdc d L 9` (that is `⌊d · L · 10^6 / (10^9 · 2^64)⌋`) of the depth `d` of the
    rows and the lower bound `L` of the converter snapshot, with the count of the rows. -/
theorem feed_depth_nine {m : Model} (h : Refines m) {x : Slice Std.U8} {minEnd : Std.U64}
    {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live))
    (h9 : (vals x)[CONFIG_IMAGE + 119]! = 9) (hs : 0 < (vals x)[H_S]!) {u : Std.U128}
    {k : Std.Usize} (hx : m.feed_depth_usd x minEnd = ok (.Ok (u, k))) :
    ∃ d, rows (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val (List.range (vals x)[H_N]!)
        live.val 0 = .ok (d, k.val) ∧
      Spec.OracleCaps.sampledFloorUsdc d
        (le (bytes (vals x) (ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 =
          some u.val :=
  feedDepthUsd_nine h9 hs (okE h hl hx)

/-! ## Refusals of `feed_depth_usd`, on the specification -/

/-- Row `r` refuses exactly when its ring is not inside the data (`InvalidAccountData`), or when it
    counts (mask bit of its byte 48 set) and its completed window is not ready (`WINDOW_NOT_READY`).
    -/
theorem row_refusal_iff {x : List Nat} {mask minEnd r c : Nat} :
    row x mask minEnd r = .error c ↔
      (x.length < ringAt r + RING_LEN ∧ c = INVALID_ACCOUNT_DATA) ∨
      (ringAt r + RING_LEN ≤ x.length ∧ mask &&& maskBit (bytes x (ringAt r) RING_LEN)[48]! ≠ 0 ∧
        (le (bytes (bytes x (ringAt r) RING_LEN) 50 2) ≠ 1 ∨
          le (bytes (bytes x (ringAt r) RING_LEN) 448 8) = 0 ∨
          le (bytes (bytes x (ringAt r) RING_LEN) 448 8) < minEnd ∨
          le (bytes (bytes x (ringAt r) RING_LEN) 480 16) = 0) ∧
        c = WINDOW_NOT_READY) := by
  unfold row
  by_cases h1 : x.length < ringAt r + RING_LEN
  · rw [if_pos h1]
    constructor
    · intro h
      simp only [Except.error.injEq] at h
      exact Or.inl ⟨h1, h.symm⟩
    · rintro (⟨-, rfl⟩ | ⟨h2, -⟩)
      · rfl
      · exact absurd h1 (Nat.not_lt.mpr h2)
  · rw [if_neg h1]
    simp only
    by_cases h2 : mask &&& maskBit (bytes x (ringAt r) RING_LEN)[48]! = 0
    · rw [if_pos h2]
      constructor
      · intro h; cases h
      · rintro (⟨h3, -⟩ | ⟨-, h3, -⟩)
        · exact absurd h3 h1
        · exact absurd h2 h3
    · rw [if_neg h2]
      by_cases h3 : le (bytes (bytes x (ringAt r) RING_LEN) 50 2) ≠ 1 ∨
          le (bytes (bytes x (ringAt r) RING_LEN) 448 8) = 0 ∨
          le (bytes (bytes x (ringAt r) RING_LEN) 448 8) < minEnd ∨
          le (bytes (bytes x (ringAt r) RING_LEN) 480 16) = 0
      · rw [if_pos h3]
        constructor
        · intro h
          simp only [Except.error.injEq] at h
          exact Or.inr ⟨Nat.le_of_not_lt h1, h2, h3, h.symm⟩
        · rintro (⟨h4, -⟩ | ⟨-, -, -, rfl⟩)
          · exact absurd h4 h1
          · rfl
      · rw [if_neg h3]
        constructor
        · intro h; cases h
        · rintro (⟨h4, -⟩ | ⟨-, -, h4, -⟩)
          · exact absurd h4 h1
          · exact absurd h4 h3

/-- Over the rows `a, …, a + m - 1`: the first refusing row `r` (every row from `a` to `r - 1`
    accepted) gives the refusal of the run, with its code. -/
theorem rows_first_refusal {x : List Nat} {mask minEnd : Nat} :
    ∀ (m a d k r c : Nat), a ≤ r → r < a + m →
      (∀ r', a ≤ r' → r' < r → ∃ o, row x mask minEnd r' = .ok o) →
      row x mask minEnd r = .error c → rows x mask minEnd (List.range' a m) d k = .error c := by
  intro m
  induction m with
  | zero => intro a d k r c h1 h2; exact absurd h1 (by omega)
  | succ m ih =>
    intro a d k r c h1 h2 hpre hr
    rw [List.range'_succ]
    simp only [rows]
    by_cases hra : r = a
    · subst hra
      simp only [hr]
    · obtain ⟨o, ho⟩ := hpre a (Nat.le_refl a) (by omega)
      have hpre' : ∀ r', a + 1 ≤ r' → r' < r → ∃ o, row x mask minEnd r' = .ok o :=
        fun r' h1' h2' => hpre r' (by omega) h2'
      cases o with
      | none => rw [ho]; exact ih (a + 1) d k r c (by omega) (by omega) hpre' hr
      | some c' => rw [ho]; exact ih (a + 1) (min d c') (k + 1) r c (by omega) (by omega) hpre' hr

/-- Every refusal of the run over the rows `a, …, a + m - 1` is the refusal of its first refusing
    row `r`, every row from `a` to `r - 1` being accepted. -/
theorem rows_refusal_first {x : List Nat} {mask minEnd : Nat} :
    ∀ (m a d k c : Nat), rows x mask minEnd (List.range' a m) d k = .error c →
      ∃ r, a ≤ r ∧ r < a + m ∧ (∀ r', a ≤ r' → r' < r → ∃ o, row x mask minEnd r' = .ok o) ∧
        row x mask minEnd r = .error c := by
  intro m
  induction m with
  | zero => intro a d k c h; simp [rows] at h
  | succ m ih =>
    intro a d k c h
    rw [List.range'_succ] at h
    simp only [rows] at h
    cases hr : row x mask minEnd a with
    | error e =>
      rw [hr] at h
      simp only [Except.error.injEq] at h
      subst h
      exact ⟨a, Nat.le_refl a, by omega, fun r' h1 h2 => absurd h2 (by omega), hr⟩
    | ok o =>
      rw [hr] at h
      have step : ∀ d' k', rows x mask minEnd (List.range' (a + 1) m) d' k' = .error c →
          ∃ r, a ≤ r ∧ r < a + (m + 1) ∧
            (∀ r', a ≤ r' → r' < r → ∃ o, row x mask minEnd r' = .ok o) ∧
            row x mask minEnd r = .error c := by
        intro d' k' h'
        obtain ⟨r, h1, h2, h3, h4⟩ := ih (a + 1) d' k' c h'
        refine ⟨r, by omega, by omega, fun r' h1' h2' => ?_, h4⟩
        by_cases hra : r' = a
        · subst hra; exact ⟨o, hr⟩
        · exact h3 r' (by omega) h2'
      cases o with
      | none => exact step d k h
      | some c' => exact step (min d c') (k + 1) h

/-- On a live depth with the snapshot flag present, the first refusing row `r < n` (every row
    before it accepted) gives the refusal of `feed_depth_usd`, with its code. -/
theorem feedDepthUsd_first_row {depth : Nat} {x : List Nat} {minEnd r c : Nat}
    (hs : H_S < x.length) (hr : r < x[H_N]!)
    (hpre : ∀ r' < r, ∃ o, row x (le (bytes x MASK_AT 8)) minEnd r' = .ok o)
    (hc : row x (le (bytes x MASK_AT 8)) minEnd r = .error c) :
    feedDepthUsd (.ok depth) x minEnd = .error c := by
  have h := rows_first_refusal (x := x) (mask := le (bytes x MASK_AT 8)) (minEnd := minEnd)
    x[H_N]! 0 depth 0 r c (Nat.zero_le r) (by omega) (fun r' _ h2 => hpre r' h2) hc
  rw [← List.range_eq_range'] at h
  simp only [feedDepthUsd, if_neg (Nat.not_le.mpr hs), h]

/-- After accepted rows, a configuration not inside the data gives `InvalidAccountData`. -/
theorem feedDepthUsd_config_missing {depth : Nat} {x : List Nat} {minEnd d k : Nat}
    (hs : H_S < x.length)
    (hr : rows x (le (bytes x MASK_AT 8)) minEnd (List.range x[H_N]!) depth 0 = .ok (d, k))
    (hc : x.length < CONFIG_IMAGE + CONFIG_LEN) :
    feedDepthUsd (.ok depth) x minEnd = .error INVALID_ACCOUNT_DATA := by
  simp only [feedDepthUsd, if_neg (Nat.not_le.mpr hs), hr, if_pos hc]

/-- After accepted rows, a configuration quoted neither in 6 decimals nor in 9 decimals with the
    snapshot flag set gives `InvalidAccountData`. -/
theorem feedDepthUsd_decimals {depth : Nat} {x : List Nat} {minEnd d k : Nat}
    (hs : H_S < x.length)
    (hr : rows x (le (bytes x MASK_AT 8)) minEnd (List.range x[H_N]!) depth 0 = .ok (d, k))
    (hc : CONFIG_IMAGE + CONFIG_LEN ≤ x.length) (h6 : x[CONFIG_IMAGE + 119]! ≠ 6)
    (h9 : ¬ (x[CONFIG_IMAGE + 119]! = 9 ∧ 0 < x[H_S]!)) :
    feedDepthUsd (.ok depth) x minEnd = .error INVALID_ACCOUNT_DATA := by
  simp only [feedDepthUsd, if_neg (Nat.not_le.mpr hs), hr, if_neg (Nat.not_lt.mpr hc), if_neg h6,
    if_neg h9]

/-- After accepted rows, in 9 decimals with the snapshot flag set, a lower bound not inside the
    data gives `InvalidInstructionData`. -/
theorem feedDepthUsd_lower_missing {depth : Nat} {x : List Nat} {minEnd d k : Nat}
    (hs : H_S < x.length)
    (hr : rows x (le (bytes x MASK_AT 8)) minEnd (List.range x[H_N]!) depth 0 = .ok (d, k))
    (hc : CONFIG_IMAGE + CONFIG_LEN ≤ x.length) (h9 : x[CONFIG_IMAGE + 119]! = 9)
    (hs0 : 0 < x[H_S]!) (hl : x.length < ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER + 16) :
    feedDepthUsd (.ok depth) x minEnd = .error INVALID_INSTRUCTION_DATA := by
  simp only [feedDepthUsd, if_neg (Nat.not_le.mpr hs), hr, if_neg (Nat.not_lt.mpr hc),
    if_neg (show ¬ x[CONFIG_IMAGE + 119]! = 6 by rw [h9]; omega), if_pos (And.intro h9 hs0),
    if_pos hl]

/-- After accepted rows `(d, k)`, in 9 decimals with the snapshot flag set and the lower bound `L`
    inside the data, a conversion `sampledFloorUsdc d L 9` that refuses gives `InvalidAccountData`.
    -/
theorem feedDepthUsd_conversion {depth : Nat} {x : List Nat} {minEnd d k : Nat}
    (hs : H_S < x.length)
    (hr : rows x (le (bytes x MASK_AT 8)) minEnd (List.range x[H_N]!) depth 0 = .ok (d, k))
    (hc : CONFIG_IMAGE + CONFIG_LEN ≤ x.length) (h9 : x[CONFIG_IMAGE + 119]! = 9)
    (hs0 : 0 < x[H_S]!) (hl : ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER + 16 ≤ x.length)
    (hn : Spec.OracleCaps.sampledFloorUsdc d
      (le (bytes x (ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 = none) :
    feedDepthUsd (.ok depth) x minEnd = .error INVALID_ACCOUNT_DATA := by
  simp only [feedDepthUsd, if_neg (Nat.not_le.mpr hs), hr, if_neg (Nat.not_lt.mpr hc),
    if_neg (show ¬ x[CONFIG_IMAGE + 119]! = 6 by rw [h9]; omega), if_pos (And.intro h9 hs0),
    if_neg (Nat.not_lt.mpr hl), hn]

/-- Every refusal of `feed_depth_usd` on a live depth is one of the above: data of at most `H_S`
    bytes; the first refusing row; or, after accepted rows `(d, k)`, a missing configuration, a
    quotation in neither 6 nor 9 decimals with the snapshot flag, a missing lower bound, or a
    conversion that refuses. -/
theorem feedDepthUsd_refusal {depth : Nat} {x : List Nat} {minEnd c : Nat}
    (h : feedDepthUsd (.ok depth) x minEnd = .error c) :
    (x.length ≤ H_S ∧ c = INVALID_ACCOUNT_DATA) ∨
    (H_S < x.length ∧ ∃ r < x[H_N]!,
      (∀ r' < r, ∃ o, row x (le (bytes x MASK_AT 8)) minEnd r' = .ok o) ∧
      row x (le (bytes x MASK_AT 8)) minEnd r = .error c) ∨
    (H_S < x.length ∧ ∃ d k,
      rows x (le (bytes x MASK_AT 8)) minEnd (List.range x[H_N]!) depth 0 = .ok (d, k) ∧
      ((x.length < CONFIG_IMAGE + CONFIG_LEN ∧ c = INVALID_ACCOUNT_DATA) ∨
       (CONFIG_IMAGE + CONFIG_LEN ≤ x.length ∧ x[CONFIG_IMAGE + 119]! ≠ 6 ∧
         ¬ (x[CONFIG_IMAGE + 119]! = 9 ∧ 0 < x[H_S]!) ∧ c = INVALID_ACCOUNT_DATA) ∨
       (CONFIG_IMAGE + CONFIG_LEN ≤ x.length ∧ x[CONFIG_IMAGE + 119]! = 9 ∧ 0 < x[H_S]! ∧
         x.length < ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER + 16 ∧
         c = INVALID_INSTRUCTION_DATA) ∨
       (CONFIG_IMAGE + CONFIG_LEN ≤ x.length ∧ x[CONFIG_IMAGE + 119]! = 9 ∧ 0 < x[H_S]! ∧
         ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER + 16 ≤ x.length ∧
         Spec.OracleCaps.sampledFloorUsdc d
           (le (bytes x (ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 = none ∧
         c = INVALID_ACCOUNT_DATA))) := by
  simp only [feedDepthUsd] at h
  by_cases hs : x.length ≤ H_S
  · rw [if_pos hs] at h
    simp only [Except.error.injEq] at h
    exact Or.inl ⟨hs, h.symm⟩
  rw [if_neg hs] at h
  have hs' : H_S < x.length := Nat.lt_of_not_le hs
  cases hr : rows x (le (bytes x MASK_AT 8)) minEnd (List.range x[H_N]!) depth 0 with
  | error e =>
    rw [hr] at h
    simp only [Except.error.injEq] at h
    subst h
    rw [List.range_eq_range'] at hr
    obtain ⟨r, -, h2, h3, h4⟩ := rows_refusal_first _ _ _ _ _ hr
    exact Or.inr (Or.inl ⟨hs', r, by omega, fun r' h' => h3 r' (Nat.zero_le r') h', h4⟩)
  | ok p =>
    obtain ⟨d, k⟩ := p
    rw [hr] at h
    simp only at h
    refine Or.inr (Or.inr ⟨hs', d, k, rfl, ?_⟩)
    by_cases hc : x.length < CONFIG_IMAGE + CONFIG_LEN
    · rw [if_pos hc] at h
      simp only [Except.error.injEq] at h
      exact Or.inl ⟨hc, h.symm⟩
    rw [if_neg hc] at h
    have hc' := Nat.le_of_not_lt hc
    by_cases h6 : x[CONFIG_IMAGE + 119]! = 6
    · rw [if_pos h6] at h; cases h
    rw [if_neg h6] at h
    by_cases h9 : x[CONFIG_IMAGE + 119]! = 9 ∧ 0 < x[H_S]!
    · rw [if_pos h9] at h
      by_cases hl : x.length < ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER + 16
      · rw [if_pos hl] at h
        simp only [Except.error.injEq] at h
        exact Or.inr (Or.inr (Or.inl ⟨hc', h9.1, h9.2, hl, h.symm⟩))
      · rw [if_neg hl] at h
        cases hsf : Spec.OracleCaps.sampledFloorUsdc d
            (le (bytes x (ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 with
        | some v => rw [hsf] at h; cases h
        | none =>
          rw [hsf] at h
          simp only [Except.error.injEq] at h
          exact Or.inr (Or.inr (Or.inr ⟨hc', h9.1, h9.2, Nat.le_of_not_lt hl,
            rfl, h.symm⟩))
    · rw [if_neg h9] at h
      simp only [Except.error.injEq] at h
      exact Or.inr (Or.inl ⟨hc', h6, h9, h.symm⟩)

/-! ## Refusals of `feed_depth_usd`, on the extraction -/

/-- The first refusing row `r < n` (every row before it accepted) gives the refusal of
    `feed_depth_usd`, with its code: `InvalidAccountData` when its ring is not inside the data,
    `WINDOW_NOT_READY` when it counts and its completed window is not ready (`row_refusal_iff`);
    it never panics. -/
theorem feed_depth_first_row {m : Model} (h : Refines m) (x : Slice Std.U8) (minEnd : Std.U64)
    {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live)) (hs : 650 < x.val.length)
    {r : Nat} (hr : r < (vals x)[H_N]!)
    (hpre : ∀ r' < r, ∃ o, row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r' = .ok o)
    {c : Nat} (hc : row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r = .error c) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) ∧ m.code e = c := by
  have hv : H_S < (vals x).length := by unfold vals H_S; rw [List.length_map]; exact hs
  exact (h.feed_depth_usd x minEnd _ hl).spec_err
    (feedDepthUsd_first_row (depth := live.val) hv hr hpre hc)

/-- After accepted rows `(d, k)` from the live depth, a configuration not inside the data (fewer
    than 1,238 bytes) makes `feed_depth_usd` refuse with `InvalidAccountData`; it never panics.

    For the program's `classic_live_depth`, an answer `Ok` puts the configuration inside the data
    (`Headline.OracleFeedDepthDomain.config_inside_of_answer`): the premises `hl` and `hc` never
    hold together, and the theorem states nothing about the program. -/
theorem feed_depth_config_missing {m : Model} (h : Refines m) (x : Slice Std.U8)
    (minEnd : Std.U64) {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live))
    (hs : 650 < x.val.length) {d k : Nat}
    (hr : rows (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val (List.range (vals x)[H_N]!)
      live.val 0 = .ok (d, k))
    (hc : (vals x).length < CONFIG_IMAGE + CONFIG_LEN) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have hv : H_S < (vals x).length := by unfold vals H_S; rw [List.length_map]; exact hs
  exact (h.feed_depth_usd x minEnd _ hl).spec_err (feedDepthUsd_config_missing hv hr hc)

/-- After accepted rows, a configuration quoted neither in 6 decimals nor in 9 decimals with the
    snapshot flag set makes `feed_depth_usd` refuse with `InvalidAccountData`; it never panics. -/
theorem feed_depth_decimals {m : Model} (h : Refines m) (x : Slice Std.U8) (minEnd : Std.U64)
    {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live)) (hs : 650 < x.val.length)
    {d k : Nat}
    (hr : rows (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val (List.range (vals x)[H_N]!)
      live.val 0 = .ok (d, k))
    (hc : CONFIG_IMAGE + CONFIG_LEN ≤ (vals x).length) (h6 : (vals x)[CONFIG_IMAGE + 119]! ≠ 6)
    (h9 : ¬ ((vals x)[CONFIG_IMAGE + 119]! = 9 ∧ 0 < (vals x)[H_S]!)) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have hv : H_S < (vals x).length := by unfold vals H_S; rw [List.length_map]; exact hs
  exact (h.feed_depth_usd x minEnd _ hl).spec_err (feedDepthUsd_decimals hv hr hc h6 h9)

/-- After accepted rows, in 9 decimals with the snapshot flag set, a lower bound not inside the
    data makes `feed_depth_usd` refuse with `InvalidInstructionData`; it never panics.

    For the program's `classic_live_depth`, an answer `Ok` with the snapshot flag set puts the
    lower bound inside the data (`Headline.OracleFeedDepthDomain.lower_inside_of_answer`): the
    premises `hl`, `hs0` and `hlo` never hold together, and the theorem states nothing about the
    program. -/
theorem feed_depth_lower_missing {m : Model} (h : Refines m) (x : Slice Std.U8)
    (minEnd : Std.U64) {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live))
    (hs : 650 < x.val.length) {d k : Nat}
    (hr : rows (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val (List.range (vals x)[H_N]!)
      live.val 0 = .ok (d, k))
    (hc : CONFIG_IMAGE + CONFIG_LEN ≤ (vals x).length) (h9 : (vals x)[CONFIG_IMAGE + 119]! = 9)
    (hs0 : 0 < (vals x)[H_S]!)
    (hlo : (vals x).length < ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER + 16) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) ∧ m.code e = INVALID_INSTRUCTION_DATA := by
  have hv : H_S < (vals x).length := by unfold vals H_S; rw [List.length_map]; exact hs
  exact (h.feed_depth_usd x minEnd _ hl).spec_err (feedDepthUsd_lower_missing hv hr hc h9 hs0 hlo)

/-- After accepted rows `(d, k)`, in 9 decimals with the snapshot flag set and the lower bound `L`
    inside the data, a conversion `sampledFloorUsdc d L 9` that refuses makes `feed_depth_usd`
    refuse with `InvalidAccountData`; it never panics. -/
theorem feed_depth_conversion {m : Model} (h : Refines m) (x : Slice Std.U8) (minEnd : Std.U64)
    {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live)) (hs : 650 < x.val.length)
    {d k : Nat}
    (hr : rows (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val (List.range (vals x)[H_N]!)
      live.val 0 = .ok (d, k))
    (hc : CONFIG_IMAGE + CONFIG_LEN ≤ (vals x).length) (h9 : (vals x)[CONFIG_IMAGE + 119]! = 9)
    (hs0 : 0 < (vals x)[H_S]!)
    (hlo : ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER + 16 ≤ (vals x).length)
    (hn : Spec.OracleCaps.sampledFloorUsdc d
      (le (bytes (vals x) (ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 = none) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have hv : H_S < (vals x).length := by unfold vals H_S; rw [List.length_map]; exact hs
  exact (h.feed_depth_usd x minEnd _ hl).spec_err
    (feedDepthUsd_conversion hv hr hc h9 hs0 hlo hn)

/-- Every refusal of `feed_depth_usd` after a live depth is one of the above, with its code: data
    of at most 650 bytes; the first refusing row; or, after accepted rows `(d, k)`, a missing
    configuration, a quotation in neither 6 nor 9 decimals with the snapshot flag, a missing lower
    bound, or a conversion that refuses. -/
theorem feed_depth_refusal {m : Model} (h : Refines m) (x : Slice Std.U8) (minEnd : Std.U64)
    {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live)) {e : m.E}
    (hx : m.feed_depth_usd x minEnd = ok (.Err e)) :
    ((vals x).length ≤ H_S ∧ m.code e = INVALID_ACCOUNT_DATA) ∨
    (H_S < (vals x).length ∧ ∃ r < (vals x)[H_N]!,
      (∀ r' < r, ∃ o, row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r' = .ok o) ∧
      row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r = .error (m.code e)) ∨
    (H_S < (vals x).length ∧ ∃ d k,
      rows (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val (List.range (vals x)[H_N]!)
        live.val 0 = .ok (d, k) ∧
      (((vals x).length < CONFIG_IMAGE + CONFIG_LEN ∧ m.code e = INVALID_ACCOUNT_DATA) ∨
       (CONFIG_IMAGE + CONFIG_LEN ≤ (vals x).length ∧ (vals x)[CONFIG_IMAGE + 119]! ≠ 6 ∧
         ¬ ((vals x)[CONFIG_IMAGE + 119]! = 9 ∧ 0 < (vals x)[H_S]!) ∧
         m.code e = INVALID_ACCOUNT_DATA) ∨
       (CONFIG_IMAGE + CONFIG_LEN ≤ (vals x).length ∧ (vals x)[CONFIG_IMAGE + 119]! = 9 ∧
         0 < (vals x)[H_S]! ∧
         (vals x).length < ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER + 16 ∧
         m.code e = INVALID_INSTRUCTION_DATA) ∨
       (CONFIG_IMAGE + CONFIG_LEN ≤ (vals x).length ∧ (vals x)[CONFIG_IMAGE + 119]! = 9 ∧
         0 < (vals x)[H_S]! ∧
         ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER + 16 ≤ (vals x).length ∧
         Spec.OracleCaps.sampledFloorUsdc d
           (le (bytes (vals x) (ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 =
             none ∧
         m.code e = INVALID_ACCOUNT_DATA))) :=
  feedDepthUsd_refusal (depth := live.val) ((h.feed_depth_usd x minEnd _ hl).err_spec hx)

/-- An accepted live cap is at most the FeedOI cap of 5 · 10^10 (quote e6). -/
theorem live_cap_le_cap {m : Model} (h : Refines m) {x : Slice Std.U8}
    {r : core.result.Result Std.U128 m.E} (hl : m.classic_live_depth x = ok r) {b : Std.U128}
    (hx : m.live_cap x = ok (.Ok b)) : b.val ≤ RealSpec.OracleBudget.feedOiCap :=
  liveCap_le_cap ((h.live_cap x r hl).ok_spec hx)

/-- An accepted live cap is `min(d · multiple(k) / 10^4, 5 · 10^10)` for the accepted feed depth
    `(d, k)` of `feed_depth_usd x 0`, the multiple being 2,500 bps for one counted row and 10,000
    otherwise; it never panics. -/
theorem live_cap_budget {m : Model} (h : Refines m) {x : Slice Std.U8}
    {r : core.result.Result Std.U128 m.E} (hl : m.classic_live_depth x = ok r) {b : Std.U128}
    (hx : m.live_cap x = ok (.Ok b)) :
    ∃ d k, m.feed_depth_usd x 0#u64 = ok (.Ok (d, k)) ∧
      d.val * RealSpec.OracleBudget.multiple k.val < 2 ^ 128 ∧
      b.val = min (d.val * RealSpec.OracleBudget.multiple k.val / 10000)
        RealSpec.OracleBudget.feedOiCap := by
  obtain ⟨d, k, hf, hlt, hb⟩ := liveCap_ok ((h.live_cap x r hl).ok_spec hx)
  obtain ⟨v, hv, hvv⟩ := (h.feed_depth_usd x 0#u64 r hl).spec_ok hf
  obtain ⟨dv, kv⟩ := v
  simp only [Prod.mk.injEq] at hvv
  obtain ⟨rfl, rfl⟩ := hvv
  exact ⟨dv, kv, hv, hlt, hb⟩

/-- A refusal of `feed_depth_usd x 0` is the answer of `live_cap` (same code); it never panics. -/
theorem live_cap_depth_error {m : Model} (h : Refines m) {x : Slice Std.U8}
    {r : core.result.Result Std.U128 m.E} (hl : m.classic_live_depth x = ok r) {e' : m.E}
    (hf : m.feed_depth_usd x 0#u64 = ok (.Err e')) :
    ∃ e, m.live_cap x = ok (.Err e) ∧ m.code e = m.code e' := by
  have hs : feedDepthUsd (Interface.readR m.code (·.val) r) (vals x) 0 = .error (m.code e') :=
    (h.feed_depth_usd x 0#u64 r hl).err_spec hf
  refine (h.live_cap x r hl).spec_err ?_
  simp only [liveCap, hs]

/-- An accepted feed depth `(d, k)` of `feed_depth_usd x 0` whose budget product `d · multiple(k)`
    leaves 128 bits makes `live_cap` refuse with `InvalidAccountData`; it never panics. -/
theorem live_cap_overflow {m : Model} (h : Refines m) {x : Slice Std.U8}
    {r : core.result.Result Std.U128 m.E} (hl : m.classic_live_depth x = ok r) {d : Std.U128}
    {k : Std.Usize} (hf : m.feed_depth_usd x 0#u64 = ok (.Ok (d, k)))
    (ho : 2 ^ 128 ≤ d.val * RealSpec.OracleBudget.multiple k.val) :
    ∃ e, m.live_cap x = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have hs : feedDepthUsd (Interface.readR m.code (·.val) r) (vals x) 0 = .ok (d.val, k.val) :=
    (h.feed_depth_usd x 0#u64 r hl).ok_spec hf
  refine (h.live_cap x r hl).spec_err ?_
  have hb : RealSpec.OracleBudget.budget d.val (RealSpec.OracleBudget.multiple k.val) = none := by
    unfold RealSpec.OracleBudget.budget
    rw [if_neg (Nat.not_lt.mpr ho)]
  simp only [liveCap, hs, hb]

/-- Every refusal of `live_cap` is one of the two above: a refusal of `feed_depth_usd x 0` with
    its code, or `InvalidAccountData` after an accepted feed depth `(d, k)` whose product
    `d · multiple(k)` leaves 128 bits. -/
theorem live_cap_refusal {m : Model} (h : Refines m) {x : Slice Std.U8}
    {r : core.result.Result Std.U128 m.E} (hl : m.classic_live_depth x = ok r) {e : m.E}
    (hx : m.live_cap x = ok (.Err e)) :
    (∃ e', m.feed_depth_usd x 0#u64 = ok (.Err e') ∧ m.code e' = m.code e) ∨
    ∃ d k, m.feed_depth_usd x 0#u64 = ok (.Ok (d, k)) ∧
      2 ^ 128 ≤ d.val * RealSpec.OracleBudget.multiple k.val ∧
      m.code e = INVALID_ACCOUNT_DATA := by
  have hs := (h.live_cap x r hl).err_spec hx
  unfold liveCap at hs
  have hF := h.feed_depth_usd x 0#u64 r hl
  cases hf : feedDepthUsd (Interface.readR m.code (·.val) r) (vals x) 0 with
  | error c =>
    rw [hf] at hs
    simp only [Except.error.injEq] at hs
    obtain ⟨e', he', hc⟩ := hF.spec_err (c := c) hf
    exact Or.inl ⟨e', he', hc.trans hs⟩
  | ok p =>
    obtain ⟨d', k'⟩ := p
    rw [hf] at hs
    simp only at hs
    obtain ⟨⟨d, k⟩, hv, hvv⟩ := hF.spec_ok hf
    simp only [Prod.mk.injEq] at hvv
    obtain ⟨rfl, rfl⟩ := hvv
    unfold RealSpec.OracleBudget.budget at hs
    by_cases hc : d.val * RealSpec.OracleBudget.multiple k.val < 2 ^ 128
    · rw [if_pos hc] at hs; cases hs
    · rw [if_neg hc] at hs
      simp only [Except.error.injEq] at hs
      exact Or.inr ⟨d, k, hv, Nat.le_of_not_lt hc, hs.symm⟩

end Headline.OracleFeedDepth
