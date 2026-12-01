/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.NetFloorM

/-!
# Hand specification of the net exposure test of `open_finalize`

Hand specification of unextracted wrapper code: the net exposure test in `open_finalize`
(programs/colada-wrapper, `instructions/collateral_vnext.rs`:3326-3352, at the program candidate
d8a4d29f), read from the wrapper source. Nothing here is extracted and the wrapper is not
translated. The wrapper reads the market's floor `raw` (bps of the backing, 16 bits, market
bytes 456..458) and reads 0 as `NET_FLOOR_DEFAULT_BPS` (500); when the limit read is 10,000 or
more it skips the test; otherwise it refuses the open with `NetExposureLimitExceeded` (131) when
`net_exposure_within_limit` at the limit read answers false and
`net_exposure_above_floor_allowed` answers false too (that call runs when the call at the limit
read answered false, and reads the same backing field). The test runs when the open has no secure
step (`secure_next` is none), and not otherwise; `buy` is `signed_delta_quote_e6 > 0`. `gate65` is
the test as the wrapper wrote it at the program candidate 65ad1449: 0 read as 1,000, one call.
-/

@[expose] public section

namespace RealSpec.WrapperNetGate
open RealSpec.NetM (within lead within_false_iff within_of_lead_zero within_mono)
open RealSpec.NetFloorM (floorDefault cap held allowed allowed_iff allowed_lead_le_cap)

/-- The limit the wrapper uses: the market's value, 0 read as `NET_FLOOR_DEFAULT_BPS` (500 bps). -/
def limitRead (raw : Nat) : Nat := if raw = 0 then floorDefault else raw

/-- The wrapper's net gate: `none` lets the open go on, `some 131` refuses it
    (`NetExposureLimitExceeded`). With a secure step, or a limit read of 10,000 bps or more, there
    is no test; otherwise the open is refused exactly when `within` answers false at the limit
    read and `allowed` answers false. `side` and `gross` are the candidate's long base and gross
    base after the trade; `g0`, `n0` and `side0` are the gross base, the gross entry notional and
    the side aggregates (long base, short entry notional) before the trade. -/
def gate (secure : Bool) (side : Option Nat) (gross g0 n0 : Nat) (side0 : Option (Nat × Nat))
    (buy : Bool) (point backing raw : Nat) : Option Nat :=
  if secure = false ∧ limitRead raw < 10000 ∧
      within side gross buy point backing (limitRead raw) = false ∧
      allowed side gross g0 n0 side0 buy point backing = false then some 131
  else none

/-- The limit the wrapper used at 65ad1449: the market's value, 0 read as 1,000 bps. -/
def limitRead65 (raw : Nat) : Nat := if raw = 0 then 1000 else raw

/-- The wrapper's net gate at 65ad1449: refused exactly when `within` answers false at the limit
    read, with no second call. -/
def gate65 (secure : Bool) (side : Option Nat) (gross : Nat) (buy : Bool)
    (point backing raw : Nat) : Option Nat :=
  if secure = false ∧ limitRead65 raw < 10000 ∧
      within side gross buy point backing (limitRead65 raw) = false then some 131
  else none

/-- A stored floor of 0 is the floor `NET_FLOOR_DEFAULT_BPS` = 500 bps. -/
theorem gate_zero (secure : Bool) (side : Option Nat) (gross g0 n0 : Nat)
    (side0 : Option (Nat × Nat)) (buy : Bool) (point backing : Nat) :
    gate secure side gross g0 n0 side0 buy point backing 0 =
      gate secure side gross g0 n0 side0 buy point backing 500 := by
  have h0 : limitRead 0 = 500 := rfl
  have h5 : limitRead 500 = 500 := rfl
  unfold gate
  rw [h0, h5]

/-- A limit of 10,000 bps or more turns the test off: the gate lets every open go on. -/
theorem gate_skip {raw : Nat} (hr : 10000 ≤ raw) (secure : Bool) (side : Option Nat)
    (gross g0 n0 : Nat) (side0 : Option (Nat × Nat)) (buy : Bool) (point backing : Nat) :
    gate secure side gross g0 n0 side0 buy point backing raw = none := by
  have h0 : raw ≠ 0 := by omega
  have hl : limitRead raw = raw := if_neg h0
  unfold gate
  rw [hl, if_neg (fun h => absurd h.2.1 (by omega))]

/-- With a secure step there is no test. -/
theorem gate_secure (side : Option Nat) (gross g0 n0 : Nat) (side0 : Option (Nat × Nat))
    (buy : Bool) (point backing raw : Nat) :
    gate true side gross g0 n0 side0 buy point backing raw = none := by
  unfold gate
  exact if_neg (fun h => nomatch h.1)

/-- An open that is within at the limit read goes on: below the floor the gate answers as
    `net_exposure_within_limit` alone. -/
theorem gate_accepts_of_within {secure : Bool} {side : Option Nat} {gross g0 n0 : Nat}
    {side0 : Option (Nat × Nat)} {buy : Bool} {point backing raw : Nat}
    (hw : within side gross buy point backing (limitRead raw) = true) :
    gate secure side gross g0 n0 side0 buy point backing raw = none := by
  unfold gate
  rw [hw]
  exact if_neg (fun h => Bool.noConfusion h.2.2.1)

/-- An open that `allowed` accepts goes on. -/
theorem gate_accepts_of_allowed {secure : Bool} {side : Option Nat} {gross g0 n0 : Nat}
    {side0 : Option (Nat × Nat)} {buy : Bool} {point backing raw : Nat}
    (ha : allowed side gross g0 n0 side0 buy point backing = true) :
    gate secure side gross g0 n0 side0 buy point backing raw = none := by
  unfold gate
  rw [ha]
  exact if_neg (fun h => Bool.noConfusion h.2.2.2)

/-- Below 10,000 bps, without a secure step, an open with side aggregates of long base `long` is
    refused exactly when its lead valued at the point passes the limit read and, either it passes
    the cap too, or the trade's own side before the trade is held:
    `backing · limitRead raw · 2^64 < lead · point · 10000` and
    (`backing · 3000 · 2^64 < lead · point · 10000` or `held`). -/
theorem gate_refuses_iff {raw : Nat} (hr : limitRead raw < 10000) (long gross g0 n0 : Nat)
    (side0 : Option (Nat × Nat)) (buy : Bool) (point backing : Nat) :
    gate false (some long) gross g0 n0 side0 buy point backing raw = some 131 ↔
      backing * limitRead raw * 2 ^ 64 < lead buy long gross * point * 10000 ∧
        (backing * 3000 * 2 ^ 64 < lead buy long gross * point * 10000 ∨
          held g0 n0 side0 buy point = true) := by
  have ha : allowed (some long) gross g0 n0 side0 buy point backing = false ↔
      (backing * 3000 * 2 ^ 64 < lead buy long gross * point * 10000 ∨
        held g0 n0 side0 buy point = true) := by
    rw [Bool.eq_false_iff, Ne, allowed_iff]
    constructor
    · intro h
      by_cases hh : held g0 n0 side0 buy point = true
      · exact Or.inr hh
      · rw [Bool.not_eq_true] at hh
        exact Or.inl (Nat.lt_of_not_le (fun hle => h ⟨hle, hh⟩))
    · rintro (h | h) ⟨h1, h2⟩
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h h1)
      · rw [h2] at h
        exact nomatch h
  rw [← ha, ← within_false_iff]
  unfold gate
  by_cases hw : within (some long) gross buy point backing (limitRead raw) = false
  · by_cases hal : allowed (some long) gross g0 n0 side0 buy point backing = false
    · rw [if_pos ⟨rfl, hr, hw, hal⟩]
      exact ⟨fun _ => ⟨hw, hal⟩, fun _ => rfl⟩
    · rw [if_neg (fun h => hal h.2.2.2)]
      exact ⟨fun h => (nomatch h), fun h => absurd h.2 hal⟩
  · rw [if_neg (fun h => hw h.2.2.1)]
    exact ⟨fun h => (nomatch h), fun h => absurd h.1 hw⟩

/-- A stored floor of 0, without a secure step, refuses exactly the opens whose lead valued at the
    point passes 500 bps (5 %) of the backing and, either passes 3,000 bps too, or whose side before
    the trade is held. -/
theorem gate_zero_refuses_iff (long gross g0 n0 : Nat) (side0 : Option (Nat × Nat)) (buy : Bool)
    (point backing : Nat) :
    gate false (some long) gross g0 n0 side0 buy point backing 0 = some 131 ↔
      backing * 500 * 2 ^ 64 < lead buy long gross * point * 10000 ∧
        (backing * 3000 * 2 ^ 64 < lead buy long gross * point * 10000 ∨
          held g0 n0 side0 buy point = true) :=
  gate_refuses_iff (raw := 0) (by decide) long gross g0 n0 side0 buy point backing

/-- An accepted open has its lead within the larger of the floor and the cap: without a secure
    step, with a stored floor below 10,000 and side aggregates of long base `long`, if the gate
    lets the open go on then `lead · point · 10000 ≤ backing · max (limitRead raw) 3000 · 2^64`. -/
theorem gate_lead_le_max {raw long gross g0 n0 point backing : Nat} {side0 : Option (Nat × Nat)}
    {buy : Bool} (hr : raw < 10000)
    (hg : gate false (some long) gross g0 n0 side0 buy point backing raw = none) :
    lead buy long gross * point * 10000 ≤ backing * max (limitRead raw) cap * 2 ^ 64 := by
  have hlr : limitRead raw < 10000 := by
    unfold limitRead
    split
    · exact Nat.lt_trans RealSpec.NetFloorM.constants_ordered.1
        RealSpec.NetFloorM.constants_ordered.2.1
    · exact hr
  have hm1 : backing * limitRead raw * 2 ^ 64 ≤ backing * max (limitRead raw) cap * 2 ^ 64 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))
  have hm2 : backing * cap * 2 ^ 64 ≤ backing * max (limitRead raw) cap * 2 ^ 64 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_max_right _ _))
  by_cases hw : within (some long) gross buy point backing (limitRead raw) = false
  · by_cases ha : allowed (some long) gross g0 n0 side0 buy point backing = false
    · unfold gate at hg
      rw [if_pos ⟨rfl, hlr, hw, ha⟩] at hg
      exact nomatch hg
    · rw [Bool.not_eq_false] at ha
      exact Nat.le_trans (allowed_lead_le_cap ha) hm2
  · rw [Bool.not_eq_false] at hw
    have h1 : decide (lead buy long gross * point * 10000 ≤
        backing * limitRead raw * 2 ^ 64) = true := hw
    exact Nat.le_trans (of_decide_eq_true h1) hm1

/-- At or above the cap the second call changes nothing: when the limit read is at least
    `NET_CAP_BPS` (3,000), the gate is the gate of 65ad1449 on every input. -/
theorem gate_eq_gate65 {raw : Nat} (hf : cap ≤ limitRead raw) (secure : Bool)
    (side : Option Nat) (gross g0 n0 : Nat) (side0 : Option (Nat × Nat)) (buy : Bool)
    (point backing : Nat) :
    gate secure side gross g0 n0 side0 buy point backing raw =
      gate65 secure side gross buy point backing raw := by
  have h0 : raw ≠ 0 := by
    intro h
    rw [h] at hf
    exact absurd hf (by decide)
  have hl : limitRead raw = raw := if_neg h0
  have hl65 : limitRead65 raw = raw := if_neg h0
  rw [hl] at hf
  have key : within side gross buy point backing raw = false →
      allowed side gross g0 n0 side0 buy point backing = false := by
    intro hw
    cases side with
    | none => exact nomatch hw
    | some long =>
      have hc : within (some long) gross buy point backing cap = false := by
        rw [Bool.eq_false_iff]
        intro hc
        have h2 := within_mono (Nat.le_refl backing) hf hc
        rw [hw] at h2
        exact nomatch h2
      show (within (some long) gross buy point backing cap && !held g0 n0 side0 buy point) = false
      rw [hc, Bool.false_and]
  unfold gate gate65
  rw [hl, hl65]
  by_cases hw : within side gross buy point backing raw = false
  · have ha := key hw
    simp only [hw, ha, and_true]
  · rw [Bool.not_eq_false] at hw
    simp only [hw, reduceCtorEq, false_and, and_false]

/-- An open whose side is not ahead after it (lead 0) goes on, whatever the stored floor. -/
theorem gate_behind {long gross : Nat} {buy : Bool} (hl : lead buy long gross = 0)
    (secure : Bool) (g0 n0 : Nat) (side0 : Option (Nat × Nat)) (point backing raw : Nat) :
    gate secure (some long) gross g0 n0 side0 buy point backing raw = none :=
  gate_accepts_of_within (within_of_lead_zero hl)

/-- A candidate without side aggregates goes on, whatever the stored floor. -/
theorem gate_no_side (secure : Bool) (gross g0 n0 : Nat) (side0 : Option (Nat × Nat))
    (buy : Bool) (point backing raw : Nat) :
    gate secure none gross g0 n0 side0 buy point backing raw = none :=
  gate_accepts_of_within rfl

/-- The gate answers `none` or `some 131`. -/
theorem gate_cases (secure : Bool) (side : Option Nat) (gross g0 n0 : Nat)
    (side0 : Option (Nat × Nat)) (buy : Bool) (point backing raw : Nat) :
    gate secure side gross g0 n0 side0 buy point backing raw = none ∨
      gate secure side gross g0 n0 side0 buy point backing raw = some 131 := by
  unfold gate
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

end RealSpec.WrapperNetGate
