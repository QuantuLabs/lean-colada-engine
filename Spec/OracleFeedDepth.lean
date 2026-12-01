/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OracleCaps
public import Spec.OracleBudget

/-!
# Hand specification of `feed_depth_usd` and `live_cap` of `oracle::admission`

Hand specification of the USD depth of a classic feed and of the live trade-time cap of a
quality-admitted FeedOI (programs/engine/src/oracle/admission.rs:59-93, engine tree d8a4d29f):
`feed_depth_usd` and `live_cap`, as a Lean `module`. Integers and byte lists only, nothing
extracted. The answer of `oracle::evidence::classic_live_depth` (the live depth, or its error
code) is an input.

A hand-written model: `Interface.OracleFeedDepth` states the equality of the extracted functions
with it.
-/

@[expose] public section

namespace Spec.OracleFeedDepth

/-- `EngineError::InvalidInstructionData`, a built-in variant, read as `2^32 + 1`. -/
def INVALID_INSTRUCTION_DATA : Nat := 2 ^ 32 + 1
/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2
/-- `WINDOW_NOT_READY` (admission.rs:24): `EngineError::UninitializedAccount`, read as `2^32 + 4`.
    -/
def WINDOW_NOT_READY : Nat := 2 ^ 32 + 4

/-- `a2::H_N` (evidence.rs:32): the byte of the row count, `HEADER + 56`. -/
def H_N : Nat := 649
/-- `a2::H_S` (evidence.rs:33): the byte of the snapshot flag, `HEADER + 57`. -/
def H_S : Nat := 650
/-- The offset of the contributor mask, 8 bytes (admission.rs:65). -/
def MASK_AT : Nat := 294
/-- `a2::ROWS`, the offset of the first row. -/
def ROWS : Nat := 1558
/-- `a2::ROW_LEN`, the length of a row. -/
def ROW_LEN : Nat := 944
/-- `a2::RING_AT`, the offset of the ring in a row. -/
def RING_AT : Nat := 400
/-- `a2::RING_LEN`, the length of a ring. -/
def RING_LEN : Nat := 544
/-- `a2::CONFIG_IMAGE`, the offset of the embedded converter configuration. -/
def CONFIG_IMAGE : Nat := 913
/-- `a2::CONFIG_LEN`, its length. -/
def CONFIG_LEN : Nat := 325
/-- `a2::C_SNAPSHOT`, the offset of the converter snapshot after the rows. -/
def C_SNAPSHOT : Nat := 1285
/-- `a2::S_LOWER`, the offset of the lower bound in that snapshot. -/
def S_LOWER : Nat := 216

/-- The little-endian value of a list of byte values, first byte least significant. -/
def le : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * le bs

/-- The `n` byte values at offset `a`: `x[a..a + n]` when they are inside `x`. -/
def bytes (x : List Nat) (a n : Nat) : List Nat := (x.drop a).take n

/-- The offset of the ring of row `r`: `ROWS + ROW_LEN · r + RING_AT`. -/
def ringAt (r : Nat) : Nat := ROWS + ROW_LEN * r + RING_AT

/-- The bit of the contributor mask tested for a ring whose byte 48 is `sh`:
    `1u64.checked_shl(sh).unwrap_or(0)`, that is `2^sh` below 64 and no bit from 64 on. -/
def maskBit (sh : Nat) : Nat := if sh < 64 then 2 ^ sh else 0

/-- `RING_VERSION` (admission.rs:13): the offset of the ring version (2 bytes) in a ring. -/
def RING_VERSION : Nat := 50
/-- `RING_VERSION_WINDOWED` (admission.rs:14): the ring version of a windowed ring. -/
def RING_VERSION_WINDOWED : Nat := 1
/-- `RING_COMPLETED_END_SLOT` (admission.rs:15): the offset of the completed end slot (8 bytes). -/
def RING_COMPLETED_END_SLOT : Nat := 448
/-- `RING_COMPLETED_MIN_DEPTH` (admission.rs:16): the offset of the completed depth (16 bytes). -/
def RING_COMPLETED_MIN_DEPTH : Nat := 480

/-- Row `r` (admission.rs:67-78): its ring is the 544 bytes at `ringAt r` (`InvalidAccountData`
    when they are not inside the data). The row counts when `mask` has the bit of its byte 48;
    a counted row needs a ring version (2 bytes at 50) of 1, a completed end slot (8 bytes at 448)
    nonzero and at least `minEnd`, and a completed depth (16 bytes at 480) nonzero, else
    `WINDOW_NOT_READY`. `none`: the row does not count; `some c`: it counts with depth `c`. The
    offsets and the version are `RING_VERSION`, `RING_VERSION_WINDOWED`, `RING_COMPLETED_END_SLOT`
    and `RING_COMPLETED_MIN_DEPTH` (`row_eq_named`). -/
def row (x : List Nat) (mask minEnd r : Nat) : Except Nat (Option Nat) :=
  if x.length < ringAt r + RING_LEN then .error INVALID_ACCOUNT_DATA
  else
    let ring := bytes x (ringAt r) RING_LEN
    if mask &&& maskBit ring[48]! = 0 then .ok none
    else if le (bytes ring 50 2) ≠ 1 ∨ le (bytes ring 448 8) = 0 ∨
        le (bytes ring 448 8) < minEnd ∨ le (bytes ring 480 16) = 0 then .error WINDOW_NOT_READY
    else .ok (some (le (bytes ring 480 16)))

/-- `row` with the Rust names of the ring offsets and of the windowed version. -/
theorem row_eq_named (x : List Nat) (mask minEnd r : Nat) :
    row x mask minEnd r =
      if x.length < ringAt r + RING_LEN then .error INVALID_ACCOUNT_DATA
      else
        let ring := bytes x (ringAt r) RING_LEN
        if mask &&& maskBit ring[48]! = 0 then .ok none
        else if le (bytes ring RING_VERSION 2) ≠ RING_VERSION_WINDOWED ∨
            le (bytes ring RING_COMPLETED_END_SLOT 8) = 0 ∨
            le (bytes ring RING_COMPLETED_END_SLOT 8) < minEnd ∨
            le (bytes ring RING_COMPLETED_MIN_DEPTH 16) = 0 then .error WINDOW_NOT_READY
        else .ok (some (le (bytes ring RING_COMPLETED_MIN_DEPTH 16))) :=
  rfl

/-- The rows `rs` in order (the loop of `feed_depth_usd`, admission.rs:66-79), from the depth `d`
    and the count `k`: each counted row lowers the depth to its completed depth when smaller and
    adds one to the count; the first refusal stops. -/
def rows (x : List Nat) (mask minEnd : Nat) : List Nat → Nat → Nat → Except Nat (Nat × Nat)
  | [], d, k => .ok (d, k)
  | r :: rs, d, k =>
    match row x mask minEnd r with
    | .error e => .error e
    | .ok none => rows x mask minEnd rs d k
    | .ok (some c) => rows x mask minEnd rs (min d c) (k + 1)

/-- `feed_depth_usd` (admission.rs:59): from the answer `live` of `classic_live_depth` (its error
    stops), the row count `n` (byte `H_N`) and the snapshot flag `s` (byte `H_S`), both
    `InvalidAccountData` when missing; the mask is the 8 bytes at 294. The rows `0 .. n` give the
    depth `d` and the count `k`. With the configuration (325 bytes at 913, `InvalidAccountData`
    when missing) quoted in 6 decimals (its byte 119), the answer is `(d, k)`; in 9 decimals with
    `s > 0`, `(sampledFloorUsdc d L 9, k)` for the lower bound `L` (16 bytes at
    `ROWS + ROW_LEN · n + C_SNAPSHOT + S_LOWER`, `InvalidInstructionData` when missing) and
    `InvalidAccountData` when that conversion refuses; otherwise `InvalidAccountData`. -/
def feedDepthUsd (live : Except Nat Nat) (x : List Nat) (minEnd : Nat) : Except Nat (Nat × Nat) :=
  match live with
  | .error e => .error e
  | .ok depth =>
    if x.length ≤ H_S then .error INVALID_ACCOUNT_DATA
    else
      match rows x (le (bytes x MASK_AT 8)) minEnd (List.range x[H_N]!) depth 0 with
      | .error e => .error e
      | .ok (d, k) =>
        if x.length < CONFIG_IMAGE + CONFIG_LEN then .error INVALID_ACCOUNT_DATA
        else if x[CONFIG_IMAGE + 119]! = 6 then .ok (d, k)
        else if x[CONFIG_IMAGE + 119]! = 9 ∧ 0 < x[H_S]! then
          if x.length < ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER + 16 then
            .error INVALID_INSTRUCTION_DATA
          else
            match Spec.OracleCaps.sampledFloorUsdc d
                (le (bytes x (ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 with
            | some v => .ok (v, k)
            | none => .error INVALID_ACCOUNT_DATA
        else .error INVALID_ACCOUNT_DATA

/-- `live_cap` (admission.rs:90): the feed depth at `minEnd = 0`, then `depth_budget` of that depth
    with the multiple of its row count (`InvalidAccountData` when the product leaves u128). -/
def liveCap (live : Except Nat Nat) (x : List Nat) : Except Nat Nat :=
  match feedDepthUsd live x 0 with
  | .error e => .error e
  | .ok (d, k) =>
    match RealSpec.OracleBudget.budget d (RealSpec.OracleBudget.multiple k) with
    | some b => .ok b
    | none => .error INVALID_ACCOUNT_DATA

/-! ## Properties -/

/-- An accepted run of rows never raises the depth, and the count grows by at most the number of
    rows; every row was accepted, and a counted row has a completed depth at least the result. -/
theorem rows_ok {x : List Nat} {mask minEnd : Nat} :
    ∀ (rs : List Nat) (d k d' k' : Nat), rows x mask minEnd rs d k = .ok (d', k') →
      d' ≤ d ∧ k ≤ k' ∧ k' ≤ k + rs.length ∧
      ∀ r ∈ rs, row x mask minEnd r = .ok none ∨
        ∃ c, row x mask minEnd r = .ok (some c) ∧ d' ≤ c := by
  intro rs
  induction rs with
  | nil =>
    intro d k d' k' h
    simp only [rows, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | cons r rs ih =>
    intro d k d' k' h
    simp only [rows] at h
    cases hr : row x mask minEnd r with
    | error e => rw [hr] at h; cases h
    | ok o =>
      cases o with
      | none =>
        rw [hr] at h
        obtain ⟨h1, h2, h3, h4⟩ := ih d k d' k' h
        refine ⟨h1, h2, by simp; omega, ?_⟩
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hm
        · exact Or.inl hr
        · exact h4 r' hm
      | some c =>
        rw [hr] at h
        obtain ⟨h1, h2, h3, h4⟩ := ih (min d c) (k + 1) d' k' h
        refine ⟨by omega, by omega, by simp; omega, ?_⟩
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hm
        · exact Or.inr ⟨c, hr, by omega⟩
        · exact h4 r' hm

/-- A row that refuses makes the run of rows refuse. -/
theorem rows_error {x : List Nat} {mask minEnd : Nat} :
    ∀ (rs : List Nat) (d k : Nat) (r e : Nat), r ∈ rs → row x mask minEnd r = .error e →
      ∃ e', rows x mask minEnd rs d k = .error e' := by
  intro rs
  induction rs with
  | nil => intro d k r e h; cases h
  | cons r0 rs ih =>
    intro d k r e hm he
    simp only [rows]
    cases hr : row x mask minEnd r0 with
    | error e0 => exact ⟨e0, rfl⟩
    | ok o =>
      rcases List.mem_cons.mp hm with rfl | hm'
      · rw [he] at hr; cases hr
      · cases o with
        | none => exact ih d k r e hm' he
        | some c => exact ih (min d c) (k + 1) r e hm' he

/-- A live-depth error is the answer of `feed_depth_usd`. -/
theorem feedDepthUsd_live_error (e : Nat) (x : List Nat) (minEnd : Nat) :
    feedDepthUsd (.error e) x minEnd = .error e := rfl

/-- On data of at most `H_S` bytes (no snapshot flag), `feed_depth_usd` is `InvalidAccountData`. -/
theorem feedDepthUsd_short (depth : Nat) {x : List Nat} (minEnd : Nat) (h : x.length ≤ H_S) :
    feedDepthUsd (.ok depth) x minEnd = .error INVALID_ACCOUNT_DATA := by
  simp only [feedDepthUsd, if_pos h]

/-- An accepted 6-decimal feed depth is at most the live depth and at most the completed depth of
    every counted row `r < n`, and every row `r < n` was accepted; the count is at most `n`. -/
theorem feedDepthUsd_six {depth : Nat} {x : List Nat} {minEnd d k : Nat}
    (h6 : x[CONFIG_IMAGE + 119]! = 6) (h : feedDepthUsd (.ok depth) x minEnd = .ok (d, k)) :
    d ≤ depth ∧ k ≤ x[H_N]! ∧
      ∀ r < x[H_N]!, row x (le (bytes x MASK_AT 8)) minEnd r = .ok none ∨
        ∃ c, row x (le (bytes x MASK_AT 8)) minEnd r = .ok (some c) ∧ d ≤ c := by
  simp only [feedDepthUsd] at h
  by_cases hs : x.length ≤ H_S
  · rw [if_pos hs] at h; cases h
  rw [if_neg hs] at h
  cases hr : rows x (le (bytes x MASK_AT 8)) minEnd (List.range x[H_N]!) depth 0 with
  | error e => rw [hr] at h; cases h
  | ok p =>
    obtain ⟨d0, k0⟩ := p
    rw [hr] at h
    simp only at h
    by_cases hc : x.length < CONFIG_IMAGE + CONFIG_LEN
    · rw [if_pos hc] at h; cases h
    rw [if_neg hc, if_pos h6] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, -, h3, h4⟩ := rows_ok _ _ _ _ _ hr
    refine ⟨h1, by simpa using h3, fun r hr' => h4 r (List.mem_range.mpr hr')⟩

/-- An accepted feed depth quoted in 9 decimals (SOL) with the snapshot flag set is the conversion
    `sampledFloorUsdc d L 9` of the depth `d` of the rows through the lower bound `L` of the
    converter snapshot, with the count of the rows. -/
theorem feedDepthUsd_nine {depth : Nat} {x : List Nat} {minEnd u k : Nat}
    (h9 : x[CONFIG_IMAGE + 119]! = 9) (hs : 0 < x[H_S]!)
    (h : feedDepthUsd (.ok depth) x minEnd = .ok (u, k)) :
    ∃ d, rows x (le (bytes x MASK_AT 8)) minEnd (List.range x[H_N]!) depth 0 = .ok (d, k) ∧
      Spec.OracleCaps.sampledFloorUsdc d
        (le (bytes x (ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 = some u := by
  simp only [feedDepthUsd] at h
  by_cases hsh : x.length ≤ H_S
  · rw [if_pos hsh] at h; cases h
  rw [if_neg hsh] at h
  cases hr : rows x (le (bytes x MASK_AT 8)) minEnd (List.range x[H_N]!) depth 0 with
  | error e => rw [hr] at h; cases h
  | ok p =>
    obtain ⟨d0, k0⟩ := p
    rw [hr] at h
    simp only at h
    by_cases hc : x.length < CONFIG_IMAGE + CONFIG_LEN
    · rw [if_pos hc] at h; cases h
    rw [if_neg hc, if_neg (show ¬ x[CONFIG_IMAGE + 119]! = 6 by rw [h9]; omega),
      if_pos (show x[CONFIG_IMAGE + 119]! = 9 ∧ 0 < x[H_S]! from ⟨h9, hs⟩)] at h
    by_cases hl : x.length < ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER + 16
    · rw [if_pos hl] at h; cases h
    rw [if_neg hl] at h
    cases hsf : Spec.OracleCaps.sampledFloorUsdc d0
        (le (bytes x (ROWS + ROW_LEN * x[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 with
    | none => rw [hsf] at h; cases h
    | some v =>
      rw [hsf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨d0, rfl, hsf⟩

/-- A row `r < n` that refuses makes `feed_depth_usd` refuse (on a live depth, with the snapshot
    flag present). -/
theorem feedDepthUsd_row_error {depth : Nat} {x : List Nat} {minEnd r e : Nat}
    (hs : H_S < x.length) (hr : r < x[H_N]!)
    (he : row x (le (bytes x MASK_AT 8)) minEnd r = .error e) :
    ∃ e', feedDepthUsd (.ok depth) x minEnd = .error e' := by
  simp only [feedDepthUsd, if_neg (Nat.not_le.mpr hs)]
  obtain ⟨e', he'⟩ := rows_error (List.range x[H_N]!) depth 0 r e (List.mem_range.mpr hr) he
  rw [he']
  exact ⟨e', rfl⟩

/-- A counted row whose window is not ready (version not 1, end slot 0 or before `minEnd`, or
    completed depth 0) refuses with `WINDOW_NOT_READY`. -/
theorem row_not_ready {x : List Nat} {mask minEnd r : Nat} (hin : ringAt r + RING_LEN ≤ x.length)
    (hm : mask &&& maskBit (bytes x (ringAt r) RING_LEN)[48]! ≠ 0)
    (hn : le (bytes (bytes x (ringAt r) RING_LEN) 50 2) ≠ 1 ∨
      le (bytes (bytes x (ringAt r) RING_LEN) 448 8) = 0 ∨
      le (bytes (bytes x (ringAt r) RING_LEN) 448 8) < minEnd ∨
      le (bytes (bytes x (ringAt r) RING_LEN) 480 16) = 0) :
    row x mask minEnd r = .error WINDOW_NOT_READY := by
  unfold row
  rw [if_neg (by omega)]
  simp only
  rw [if_neg hm, if_pos hn]

/-- An accepted live cap is at most the FeedOI cap of 5 · 10^10 (quote e6). -/
theorem liveCap_le_cap {live : Except Nat Nat} {x : List Nat} {b : Nat}
    (h : liveCap live x = .ok b) : b ≤ RealSpec.OracleBudget.feedOiCap := by
  unfold liveCap at h
  cases hf : feedDepthUsd live x 0 with
  | error e => rw [hf] at h; cases h
  | ok p =>
    obtain ⟨d, k⟩ := p
    rw [hf] at h
    simp only at h
    cases hb : RealSpec.OracleBudget.budget d (RealSpec.OracleBudget.multiple k) with
    | none => rw [hb] at h; cases h
    | some b' =>
      rw [hb] at h
      simp only [Except.ok.injEq] at h
      subst h
      exact RealSpec.OracleBudget.budget_le_cap hb

/-- An accepted live cap is `min(d · multiple(k) / 10^4, 5 · 10^10)` for the accepted feed depth
    `(d, k)` at `minEnd = 0`; the multiple is 2,500 bps for one counted row and 10,000 otherwise. -/
theorem liveCap_ok {live : Except Nat Nat} {x : List Nat} {b : Nat} (h : liveCap live x = .ok b) :
    ∃ d k, feedDepthUsd live x 0 = .ok (d, k) ∧
      d * RealSpec.OracleBudget.multiple k < 2 ^ 128 ∧
      b = min (d * RealSpec.OracleBudget.multiple k / 10000) RealSpec.OracleBudget.feedOiCap := by
  unfold liveCap at h
  cases hf : feedDepthUsd live x 0 with
  | error e => rw [hf] at h; cases h
  | ok p =>
    obtain ⟨d, k⟩ := p
    rw [hf] at h
    simp only at h
    refine ⟨d, k, rfl, ?_⟩
    unfold RealSpec.OracleBudget.budget at h
    by_cases hc : d * RealSpec.OracleBudget.multiple k < 2 ^ 128
    · rw [if_pos hc] at h
      simp only [Except.ok.injEq] at h
      exact ⟨hc, h.symm⟩
    · rw [if_neg hc] at h; cases h

end Spec.OracleFeedDepth
