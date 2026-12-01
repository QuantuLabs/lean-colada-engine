/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OracleFeedDepth

/-!
# Hand specification of the liveness classification of a Mimir snapshot

Hand specification of the liveness classification of a Mimir snapshot
(programs/engine/src/oracle/liveness.rs:87-209, engine tree d8a4d29f): `carried_shape`,
`validate_degraded`, `classify` and `t2`, as a Lean `module`. Byte lists as lists of byte values,
integers only, nothing extracted. The readers read past the end as 0: the snapshots `classify`
reads are 512 bytes long, every offset below is inside them.

A hand-written model: `Interface.OracleLiveness` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace Spec.OracleLiveness
open Spec.OracleFeedDepth (le bytes)

/-! ## Readers -/

/-- The byte at `i`. -/
def b8 (x : List Nat) (i : Nat) : Nat := x[i]!

/-- `u16_at`: the little-endian `u16` at `o`. -/
def u16 (x : List Nat) (o : Nat) : Nat := b8 x o + 256 * b8 x (o + 1)

/-- `u64_at`: the little-endian `u64` at `o`. -/
def u64 (x : List Nat) (o : Nat) : Nat := le (bytes x o 8)

/-- `u128_at`: the little-endian `u128` at `o`. -/
def u128 (x : List Nat) (o : Nat) : Nat := le (bytes x o 16)

/-- A `u64` bit pattern read as an `i64` (two's complement). -/
def toI64 (n : Nat) : Int := if 2 * n < 2 ^ 64 then (n : Int) else (n : Int) - 2 ^ 64

/-- `i64_at`: the little-endian `i64` at `o`. -/
def i64 (x : List Nat) (o : Nat) : Int := toI64 (u64 x o)

/-- `zero(s, a, b)`: the bytes `a..b` are all zero. -/
def zeros (x : List Nat) (a b : Nat) : Bool := (bytes x a (b - a)).all (· == 0)

/-- `b"MIMIRSNP"`. -/
def MAGIC : List Nat := [77, 73, 77, 73, 82, 83, 78, 80]

/-- `header_valid` (liveness.rs:82): 512 bytes, `MIMIRSNP`, then the `u16` values 0 at 8 and 512
    at 10. -/
def headerOk (x : List Nat) : Bool :=
  decide (x.length = 512) && decide (bytes x 0 8 = MAGIC) && decide (u16 x 8 = 0) &&
    decide (u16 x 10 = 512)

/-- `CAP_MODEL_HASH_V2` (liveness.rs:9): `b"MIMIR_CAP_MODEL_V2_FINAL_2026062"`. -/
def CAP_MODEL_HASH_V2 : List Nat :=
  [77, 73, 77, 73, 82, 95, 67, 65, 80, 95, 77, 79, 68, 69, 76, 95, 86, 50, 95, 70, 73, 78, 65, 76,
    95, 50, 48, 50, 54, 48, 54, 50]

/-- `POINT_MODEL_HASH` (liveness.rs:10). -/
def POINT_MODEL_HASH : List Nat :=
  [171, 33, 186, 209, 97, 41, 17, 145, 115, 25, 24, 242, 110, 116, 89, 80, 51, 48, 172, 94, 13,
    118, 117, 189, 28, 84, 191, 226, 131, 6, 83, 255]

/-- `SAMPLED_MODEL_HASH` (liveness.rs:14). -/
def SAMPLED_MODEL_HASH : List Nat :=
  [226, 89, 87, 141, 194, 102, 171, 234, 132, 214, 43, 200, 175, 159, 102, 96, 177, 128, 51, 100,
    168, 252, 175, 149, 232, 52, 41, 113, 91, 217, 182, 30]

/-! ## `carried_shape` -/

/-- The carried interval: `0 < lower ≤ price ≤ upper` for the `u128` values at 216, 200, 232. -/
def interval (x : List Nat) : Bool :=
  decide (0 < u128 x 216) && (decide (u128 x 216 ≤ u128 x 200) && decide (u128 x 200 ≤ u128 x 232))

/-- The shape of a carried point (`point`, byte 107 = 7) or sampled (byte 107 = 6) snapshot
    (liveness.rs:91-110). -/
def sampledShape (x : List Nat) (point : Bool) : Bool :=
  zeros x 12 16 && (decide (b8 x 106 = 0) && (zeros x 110 116 &&
  (decide (u64 x 140 = u64 x 148) && (interval x && (decide (u16 x 255 = 10000) &&
  (decide (b8 x 257 = 0) && (decide (b8 x 334 = 0) && (decide (b8 x 335 = 1) &&
  (zeros x 336 356 && (decide (u16 x 420 = if point then 2 else 0) && (zeros x 422 429 &&
  (decide (0 < b8 x 429) && (decide (b8 x 429 ≤ 5) && (decide (b8 x 429 ≤ b8 x 252) &&
  (zeros x 430 456 &&
  (decide (bytes x 472 32 = if point then POINT_MODEL_HASH else SAMPLED_MODEL_HASH) &&
  zeros x 504 512))))))))))))))))

/-- The shape of a carried capacity-model snapshot (liveness.rs:113-122). -/
def capShape (x : List Nat) : Bool :=
  decide (u16 x 420 = 2) && (decide (u16 x 424 = 50) && (decide (5000 ≤ u16 x 426) &&
  (decide (0 < b8 x 428) && (decide (b8 x 428 ≤ b8 x 429) && (decide (b8 x 429 ≤ 5) &&
  (decide (u16 x 430 = 6 ∨ u16 x 430 = 8 ∨ u16 x 430 = 10) && (decide (u64 x 432 ≠ 0) &&
  (decide (bytes x 472 32 = CAP_MODEL_HASH_V2) && interval x))))))))

/-- `carried_shape` (liveness.rs:87): by byte 107, a sampled (6) or point (7) shape, otherwise the
    capacity-model shape. -/
def carriedShape (x : List Nat) : Bool :=
  if b8 x 107 = 6 then sampledShape x false
  else if b8 x 107 = 7 then sampledShape x true
  else capShape x

/-! ## `validate_degraded`, `classify`, `t2` -/

/-- `Rule` (liveness.rs:20): the rule a malformed snapshot breaks. -/
inductive Rule where
  | header | statusRouteSource | livenessVersion | flags | clocks | priceState
  | increaseCapacity | revision | conditionedSources | coldPrice | coldFreshness | coldZero
  | planHash | carriedClocks | freshShape | fStar
  deriving DecidableEq, Repr

/-- `Liveness` (liveness.rs:40). -/
inductive Liveness where
  | fresh
  | degraded (priceState cond since lower price upper : Nat)
  | cold (cond since : Nat)
  | malformed (r : Rule)
  deriving DecidableEq, Repr

/-- `need` (liveness.rs:77). -/
def need (p : Prop) [Decidable p] (r : Rule) : Except Rule Unit := if p then .ok () else .error r

/-- `!V1_COND_MASK` as a `u16`: the condition bits outside `V1_COND_MASK = 0x07AF`. -/
def NOT_COND_MASK : Nat := 65535 - 1967
/-- `!V1_POWERS_MASK` as a `u16`: the power bits outside `V1_POWERS_MASK = 0x039F`. -/
def NOT_POWERS_MASK : Nat := 65535 - 927

/-- `validate_degraded` (liveness.rs:128): the checks in order, each with its rule; a zero carried
    slot (u64 at 116) is a cold snapshot, otherwise a degraded one with its carried interval. -/
def validateDegraded (x : List Nat) : Except Rule Liveness := do
  need (b8 x 106 ≤ 3 ∧ b8 x 108 ≤ 5 ∧ b8 x 109 ≤ 4 ∧ b8 x 257 ≤ 2 ∧ b8 x 334 ≤ 4 ∧
    b8 x 335 ≤ 5) .header
  need (b8 x 104 = 1 ∧ b8 x 105 = 5 ∧ 5 ≤ b8 x 107 ∧ b8 x 107 ≤ 7) .statusRouteSource
  need (b8 x 184 = 1 ∧ b8 x 187 = 0) .livenessVersion
  need (u16 x 180 ≠ 0 ∧ u16 x 180 &&& NOT_COND_MASK = 0 ∧ u16 x 182 &&& NOT_POWERS_MASK = 0) .flags
  need (0 < u64 x 172 ∧ u64 x 172 ≤ u64 x 156 ∧ 0 < i64 x 164) .clocks
  need (b8 x 185 = 1 ∨ b8 x 185 = 2) .priceState
  need (zeros x 302 334 = true ∧ zeros x 440 472 = true) .increaseCapacity
  need (1 ≤ u64 x 96) .revision
  need (1 ≤ b8 x 252 ∧ b8 x 252 ≤ 5 ∧ 0 < b8 x 186 ∧ b8 x 186 < 2 ^ b8 x 252)
    .conditionedSources
  if u64 x 116 = 0 then
    need (b8 x 185 = 2) .coldPrice
    need (b8 x 108 = 0) .coldFreshness
    need (zeros x 12 16 = true ∧ zeros x 110 156 = true ∧ zeros x 188 196 = true ∧
      zeros x 200 252 = true ∧ zeros x 253 258 = true ∧ zeros x 294 356 = true ∧
      zeros x 420 512 = true) .coldZero
    need (zeros x 262 294 = false) .planHash
    pure (.cold (u16 x 180) (u64 x 172))
  else
    need (u64 x 116 ≤ u64 x 156 ∧ 0 < i64 x 132 ∧ i64 x 132 ≤ i64 x 164) .carriedClocks
    need (carriedShape x = true) .freshShape
    need (b8 x 107 ≠ 7 ∨ u128 x 456 = 0) .fStar
    pure (.degraded (b8 x 185) (u16 x 180) (u64 x 172) (u128 x 216) (u128 x 200) (u128 x 232))

/-- `classify` (liveness.rs:167): `Malformed(Header)` without a valid header; with status byte 104
    zero, `Fresh` when the liveness bytes 156..188 are zero and `Malformed(LivenessVersion)`
    otherwise; else `validate_degraded`, a broken rule read as `Malformed` of it. -/
def classify (x : List Nat) : Liveness :=
  if headerOk x = false then .malformed .header
  else if b8 x 104 = 0 then (if zeros x 156 188 then .fresh else .malformed .livenessVersion)
  else match validateDegraded x with
    | .ok l => l
    | .error r => .malformed r

/-- A degraded classification without a price (`price_state == NO_PRICE`). -/
def degradedNoPrice : Liveness → Bool
  | .degraded 2 _ _ _ _ _ => true
  | _ => false

/-- `t2` (liveness.rs:205): a degraded snapshot without a price, published at the current slot
    (u64 at 156) and not after the current unix time (i64 at 164). -/
def t2 (x : List Nat) (nowSlot : Nat) (nowUnix : Int) : Bool :=
  degradedNoPrice (classify x) && (decide (u64 x 156 = nowSlot) && decide (i64 x 164 ≤ nowUnix))

/-! ## Properties -/

theorem need_ok {p : Prop} [Decidable p] {r : Rule} {u : Unit} (h : need p r = .ok u) : p := by
  unfold need at h; split at h
  · assumption
  · cases h

theorem need_error {p : Prop} [Decidable p] {r r' : Rule} (h : need p r = .error r') :
    ¬ p ∧ r' = r := by
  unfold need at h; split at h
  · cases h
  · exact ⟨by assumption, (Except.error.inj h).symm⟩

theorem interval_of_sampledShape {x : List Nat} {point : Bool} (h : sampledShape x point = true) :
    interval x = true := by
  unfold sampledShape at h
  simp only [Bool.and_eq_true] at h
  exact h.2.2.2.2.1

theorem interval_of_capShape {x : List Nat} (h : capShape x = true) : interval x = true := by
  unfold capShape at h
  simp only [Bool.and_eq_true] at h
  exact h.2.2.2.2.2.2.2.2.2

/-- A carried shape has its interval: `0 < lower ≤ price ≤ upper`. -/
theorem interval_of_carriedShape {x : List Nat} (h : carriedShape x = true) :
    0 < u128 x 216 ∧ u128 x 216 ≤ u128 x 200 ∧ u128 x 200 ≤ u128 x 232 := by
  have hi : interval x = true := by
    unfold carriedShape at h
    split at h
    · exact interval_of_sampledShape h
    · split at h
      · exact interval_of_sampledShape h
      · exact interval_of_capShape h
  unfold interval at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  exact hi

/-- What a `Degraded` answer of `validate_degraded` says of the snapshot. -/
theorem validateDegraded_degraded {x : List Nat} {ps cond since lo p hi : Nat}
    (h : validateDegraded x = .ok (.degraded ps cond since lo p hi)) :
    b8 x 104 = 1 ∧ (ps = 1 ∨ ps = 2) ∧ ps = b8 x 185 ∧ cond = u16 x 180 ∧ cond ≠ 0 ∧
      since = u64 x 172 ∧ 0 < since ∧ since ≤ u64 x 156 ∧ u64 x 116 ≠ 0 ∧
      u64 x 116 ≤ u64 x 156 ∧ carriedShape x = true ∧ lo = u128 x 216 ∧ p = u128 x 200 ∧
      hi = u128 x 232 ∧ 0 < lo ∧ lo ≤ p ∧ p ≤ hi := by
  unfold validateDegraded at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  rename_i hHeader; have hHeader := need_ok hHeader
  split at h; · cases h
  rename_i hRoute; have hRoute := need_ok hRoute
  split at h; · cases h
  split at h; · cases h
  rename_i hFlags; have hFlags := need_ok hFlags
  split at h; · cases h
  rename_i hClocks; have hClocks := need_ok hClocks
  split at h; · cases h
  rename_i hPrice; have hPrice := need_ok hPrice
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    cases h
  · rename_i hCarried
    split at h; · cases h
    rename_i hCarriedClocks; have hCarriedClocks := need_ok hCarriedClocks
    split at h; · cases h
    rename_i hShape; have hShape := need_ok hShape
    split at h; · cases h
    simp only [pure, Except.pure, Except.ok.injEq, Liveness.degraded.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    have hiv := interval_of_carriedShape hShape
    refine ⟨hRoute.1, hPrice, rfl, rfl, hFlags.1, rfl, hClocks.1, hClocks.2.1, hCarried,
      hCarriedClocks.1, hShape, rfl, rfl, rfl, hiv⟩

/-- What a `Cold` answer of `validate_degraded` says of the snapshot. -/
theorem validateDegraded_cold {x : List Nat} {cond since : Nat}
    (h : validateDegraded x = .ok (.cold cond since)) :
    b8 x 104 = 1 ∧ u64 x 116 = 0 ∧ b8 x 185 = 2 ∧ b8 x 108 = 0 ∧ cond = u16 x 180 ∧
      cond ≠ 0 ∧ since = u64 x 172 ∧ 0 < since ∧ since ≤ u64 x 156 ∧
      zeros x 262 294 = false := by
  unfold validateDegraded at h
  simp only [bind, Except.bind] at h
  split at h; · cases h
  split at h; · cases h
  rename_i hRoute; have hRoute := need_ok hRoute
  split at h; · cases h
  split at h; · cases h
  rename_i hFlags; have hFlags := need_ok hFlags
  split at h; · cases h
  rename_i hClocks; have hClocks := need_ok hClocks
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h
  · rename_i hCold
    split at h; · cases h
    rename_i hColdPrice; have hColdPrice := need_ok hColdPrice
    split at h; · cases h
    rename_i hColdFresh; have hColdFresh := need_ok hColdFresh
    split at h; · cases h
    split at h; · cases h
    rename_i hPlan; have hPlan := need_ok hPlan
    simp only [pure, Except.pure, Except.ok.injEq, Liveness.cold.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hRoute.1, hCold, hColdPrice, hColdFresh, rfl, hFlags.1, rfl, hClocks.1, hClocks.2.1,
      hPlan⟩
  · split at h; · cases h
    split at h; · cases h
    split at h; · cases h
    cases h

/-- `validate_degraded` never answers `Fresh` nor `Malformed`. -/
theorem validateDegraded_ok_shape {x : List Nat} {l : Liveness} (h : validateDegraded x = .ok l) :
    (∃ ps cond since lo p hi, l = .degraded ps cond since lo p hi) ∨
        ∃ cond since, l = .cold cond since := by
  unfold validateDegraded at h
  simp only [bind, Except.bind] at h
  repeat (split at h; · cases h)
  split at h
  · repeat (split at h; · cases h)
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inr ⟨_, _, h.symm⟩
  · repeat (split at h; · cases h)
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact Or.inl ⟨_, _, _, _, _, _, h.symm⟩

/-- Without a valid header, `classify` answers `Malformed(Header)`. -/
theorem classify_header {x : List Nat} (h : headerOk x = false) :
    classify x = .malformed .header := by
  unfold classify; rw [if_pos h]

/-- `classify` answers `Fresh` exactly on a valid header, status byte 104 zero and zero liveness
    bytes 156..188. -/
theorem classify_fresh_iff (x : List Nat) :
    classify x = .fresh ↔ headerOk x = true ∧ b8 x 104 = 0 ∧ zeros x 156 188 = true := by
  unfold classify
  by_cases hh : headerOk x = false
  · rw [if_pos hh]; simp [hh]
  · rw [if_neg hh]
    have hh' : headerOk x = true := by simpa using hh
    by_cases h104 : b8 x 104 = 0
    · rw [if_pos h104]
      by_cases hz : zeros x 156 188 = true
      · simp [hz, hh', h104]
      · simp [hz, hh', h104]
    · rw [if_neg h104]
      simp only [hh', h104, false_and, and_false, iff_false]
      cases hv : validateDegraded x with
      | error r => simp
      | ok l =>
        simp only
        rcases validateDegraded_ok_shape hv with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

/-- A `Degraded` classification comes with a valid header, status byte 104 equal to 1, a price
    state 1 or 2, a nonzero condition, `0 < since ≤ published slot`, a nonzero carried slot not
    after the published slot, a carried shape, and the carried interval
    `0 < lower ≤ price ≤ upper` read at 216, 200, 232. -/
theorem classify_degraded {x : List Nat} {ps cond since lo p hi : Nat}
    (h : classify x = .degraded ps cond since lo p hi) :
    headerOk x = true ∧ b8 x 104 = 1 ∧ (ps = 1 ∨ ps = 2) ∧ ps = b8 x 185 ∧ cond = u16 x 180 ∧
      cond ≠ 0 ∧ since = u64 x 172 ∧ 0 < since ∧ since ≤ u64 x 156 ∧ u64 x 116 ≠ 0 ∧
      u64 x 116 ≤ u64 x 156 ∧ carriedShape x = true ∧ lo = u128 x 216 ∧ p = u128 x 200 ∧
      hi = u128 x 232 ∧ 0 < lo ∧ lo ≤ p ∧ p ≤ hi := by
  unfold classify at h
  split at h; · cases h
  rename_i hh
  have hh' : headerOk x = true := by simpa using hh
  split at h
  · split at h <;> cases h
  · split at h
    · rename_i l hv
      subst h
      exact ⟨hh', validateDegraded_degraded hv⟩
    · cases h

/-- A `Cold` classification comes with a valid header, status byte 104 equal to 1, a zero carried
    slot, no price (state 2), a zero freshness byte 108, a nonzero condition,
    `0 < since ≤ published slot` and a nonzero plan hash (bytes 262..294). -/
theorem classify_cold {x : List Nat} {cond since : Nat} (h : classify x = .cold cond since) :
    headerOk x = true ∧ b8 x 104 = 1 ∧ u64 x 116 = 0 ∧ b8 x 185 = 2 ∧ b8 x 108 = 0 ∧
      cond = u16 x 180 ∧ cond ≠ 0 ∧ since = u64 x 172 ∧ 0 < since ∧ since ≤ u64 x 156 ∧
      zeros x 262 294 = false := by
  unfold classify at h
  split at h; · cases h
  rename_i hh
  have hh' : headerOk x = true := by simpa using hh
  split at h
  · split at h <;> cases h
  · split at h
    · rename_i l hv
      subst h
      exact ⟨hh', validateDegraded_cold hv⟩
    · cases h

/-- `t2` holds exactly on a degraded snapshot without a price (state 2) published at the current
    slot and not after the current unix time. -/
theorem t2_iff (x : List Nat) (nowSlot : Nat) (nowUnix : Int) :
    t2 x nowSlot nowUnix = true ↔
      (∃ cond since lo p hi, classify x = .degraded 2 cond since lo p hi) ∧
        u64 x 156 = nowSlot ∧ i64 x 164 ≤ nowUnix := by
  unfold t2
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hd, hs, hu⟩
    refine ⟨?_, hs, hu⟩
    revert hd
    generalize classify x = l
    intro hd
    unfold degradedNoPrice at hd
    split at hd
    · exact ⟨_, _, _, _, _, rfl⟩
    · cases hd
  · rintro ⟨⟨cond, since, lo, p, hi, hc⟩, hs, hu⟩
    refine ⟨?_, hs, hu⟩
    rw [hc]; rfl

/-- `t2` implies the snapshot is classified `Degraded` with a valid header and the carried interval
    `0 < lower ≤ price ≤ upper`. -/
theorem t2_degraded {x : List Nat} {nowSlot : Nat} {nowUnix : Int}
    (h : t2 x nowSlot nowUnix = true) :
    headerOk x = true ∧ carriedShape x = true ∧ 0 < u128 x 216 ∧ u128 x 216 ≤ u128 x 200 ∧
      u128 x 200 ≤ u128 x 232 := by
  obtain ⟨⟨cond, since, lo, p, hi, hc⟩, -, -⟩ := (t2_iff x nowSlot nowUnix).mp h
  have d := classify_degraded hc
  have hshape : carriedShape x = true := d.2.2.2.2.2.2.2.2.2.2.2.1
  exact ⟨d.1, hshape, interval_of_carriedShape hshape⟩

/-- The checks of `validate_degraded` in the Rust order, each with its rule: the nine common ones,
    then those of the cold branch (zero carried slot, bytes 116..124) or of the degraded branch. -/
def checks (x : List Nat) : List (Bool × Rule) :=
  [(decide (b8 x 106 ≤ 3 ∧ b8 x 108 ≤ 5 ∧ b8 x 109 ≤ 4 ∧ b8 x 257 ≤ 2 ∧ b8 x 334 ≤ 4 ∧
      b8 x 335 ≤ 5), .header),
   (decide (b8 x 104 = 1 ∧ b8 x 105 = 5 ∧ 5 ≤ b8 x 107 ∧ b8 x 107 ≤ 7), .statusRouteSource),
   (decide (b8 x 184 = 1 ∧ b8 x 187 = 0), .livenessVersion),
   (decide (u16 x 180 ≠ 0 ∧ u16 x 180 &&& NOT_COND_MASK = 0 ∧ u16 x 182 &&& NOT_POWERS_MASK = 0),
     .flags),
   (decide (0 < u64 x 172 ∧ u64 x 172 ≤ u64 x 156 ∧ 0 < i64 x 164), .clocks),
   (decide (b8 x 185 = 1 ∨ b8 x 185 = 2), .priceState),
   (decide (zeros x 302 334 = true ∧ zeros x 440 472 = true), .increaseCapacity),
   (decide (1 ≤ u64 x 96), .revision),
   (decide (1 ≤ b8 x 252 ∧ b8 x 252 ≤ 5 ∧ 0 < b8 x 186 ∧ b8 x 186 < 2 ^ b8 x 252),
     .conditionedSources)] ++
  (if u64 x 116 = 0 then
    [(decide (b8 x 185 = 2), .coldPrice),
     (decide (b8 x 108 = 0), .coldFreshness),
     (decide (zeros x 12 16 = true ∧ zeros x 110 156 = true ∧ zeros x 188 196 = true ∧
        zeros x 200 252 = true ∧ zeros x 253 258 = true ∧ zeros x 294 356 = true ∧
        zeros x 420 512 = true), .coldZero),
     (decide (zeros x 262 294 = false), .planHash)]
  else
    [(decide (u64 x 116 ≤ u64 x 156 ∧ 0 < i64 x 132 ∧ i64 x 132 ≤ i64 x 164), .carriedClocks),
     (decide (carriedShape x = true), .freshShape),
     (decide (b8 x 107 ≠ 7 ∨ u128 x 456 = 0), .fStar)])

/-- The rule of the first check that fails, if one does. -/
def firstFail : List (Bool × Rule) → Option Rule
  | [] => none
  | (b, r) :: cs => if b then firstFail cs else some r

theorem need_bind {p : Prop} [Decidable p] {r : Rule} {α : Type} (f : Unit → Except Rule α) :
    (need p r >>= f) = if p then f () else .error r := by
  unfold need; split <;> rfl

theorem ite_err_iff {c : Prop} (i1 : Decidable c) (i2 : Decidable c) {r : Rule}
    {a b : Except Rule Liveness} {a' b' : Option Rule}
    (ha : c → (a = .error r ↔ a' = some r)) (hb : ¬ c → (b = .error r ↔ b' = some r)) :
    (@ite _ c i1 a b = .error r) ↔ (@ite _ c i2 a' b' = some r) := by
  by_cases h : c
  · rw [if_pos h, if_pos h]; exact ha h
  · rw [if_neg h, if_neg h]; exact hb h

/-- `validate_degraded` refuses with the rule `r` exactly when `r` is the rule of the first check
    that fails, in the Rust order. -/
theorem validateDegraded_error_iff (x : List Nat) (r : Rule) :
    validateDegraded x = .error r ↔ firstFail (checks x) = some r := by
  unfold validateDegraded checks
  by_cases h116 : u64 x 116 = 0
  · simp only [need_bind, h116, ↓reduceIte, List.cons_append, List.nil_append, firstFail,
      decide_eq_true_eq, pure, Except.pure]
    repeat' (first | refine ite_err_iff _ _ (fun _ => ?_) (fun _ => ?_) | simp)
  · simp only [need_bind, h116, ↓reduceIte, List.cons_append, List.nil_append, firstFail,
      decide_eq_true_eq, pure, Except.pure]
    repeat' (first | refine ite_err_iff _ _ (fun _ => ?_) (fun _ => ?_) | simp)

/-- `validate_degraded` accepts exactly when every check passes. -/
theorem validateDegraded_ok_iff (x : List Nat) :
    (∃ l, validateDegraded x = .ok l) ↔ firstFail (checks x) = none := by
  constructor
  · rintro ⟨l, hl⟩
    cases hf : firstFail (checks x) with
    | none => rfl
    | some r =>
      have h := (validateDegraded_error_iff x r).mpr hf
      rw [hl] at h; cases h
  · intro hf
    cases hv : validateDegraded x with
    | ok l => exact ⟨l, rfl⟩
    | error r =>
      have h := (validateDegraded_error_iff x r).mp hv
      rw [hf] at h; cases h

end Spec.OracleLiveness
