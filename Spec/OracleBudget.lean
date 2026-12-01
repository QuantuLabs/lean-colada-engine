/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the FeedOI admission budget and of the quality policy marker

Hand specification of the FeedOI admission budget and of the quality policy marker
(programs/engine/src/oracle/admission.rs, commit 8f7606dd), as a Lean `module`. Integers and
byte lists only, nothing extracted.

A hand-written model: `Interface.OracleBudget` states the equality of the extracted functions with
it.
-/

@[expose] public section
namespace RealSpec.OracleBudget

/-- `PERM_FEED_OI_CAP` (admission.rs:7). -/
def feedOiCap : Nat := 50000000000

/-- `PERM_DEPTH_MULTIPLE_BPS` (admission.rs:5): the depth multiple of a feed with more than one
    contributing row, in basis points. -/
def PERM_DEPTH_MULTIPLE_BPS : Nat := 10000
/-- `PERM_SINGLE_ROW_MULTIPLE_BPS` (admission.rs:6): the depth multiple of a feed with one
    contributing row, in basis points. -/
def PERM_SINGLE_ROW_MULTIPLE_BPS : Nat := 2500

/-- `depth_multiple_bps` (admission.rs:45): 2,500 bps (`PERM_SINGLE_ROW_MULTIPLE_BPS`) for one
    contributing row, else 10,000 (`PERM_DEPTH_MULTIPLE_BPS`); `multiple_eq_named` states it with
    the two names. -/
def multiple (rows : Nat) : Nat := if rows = 1 then 2500 else 10000

/-- `multiple` with the Rust names of its two constants. -/
theorem multiple_eq_named (rows : Nat) :
    multiple rows = if rows = 1 then PERM_SINGLE_ROW_MULTIPLE_BPS else PERM_DEPTH_MULTIPLE_BPS :=
  rfl

/-- `depth_budget` (admission.rs:51): `min(depth·multiple/10⁴, PERM_FEED_OI_CAP)`, refused
    (`none`) when the product leaves u128. -/
def budget (depth mult : Nat) : Option Nat :=
  if depth * mult < 2 ^ 128 then some (min (depth * mult / 10000) feedOiCap) else none

/-- The 8 bytes `CQADMIT1` (`QUALITY_PREFIX`, admission.rs:4). -/
def qualityPrefix : List Nat := [67, 81, 65, 68, 77, 73, 84, 49]

/-- `quality_policy_hash` (admission.rs:31): the prefix, then the first 24 binding bytes. -/
def qualityHash (binding : List Nat) : List Nat := qualityPrefix ++ binding.take 24

/-- `is_quality` (admission.rs:39): the first 8 bytes exist and are the prefix. -/
def isQuality (h : List Nat) : Bool := decide (h.take 8 = qualityPrefix)

/-- An accepted budget never passes the per-feed cap. -/
theorem budget_le_cap {d m b : Nat} (h : budget d m = some b) : b ≤ feedOiCap := by
  unfold budget at h
  split at h
  · simp only [Option.some.injEq] at h; subst h; exact Nat.min_le_right _ _
  · simp at h

/-- More depth never gives a smaller budget, for one multiple. -/
theorem budget_mono {d d' m b b' : Nat} (hd : d ≤ d') (h : budget d m = some b)
    (h' : budget d' m = some b') : b ≤ b' := by
  unfold budget at h h'
  split at h <;> split at h' <;> simp only [Option.some.injEq, reduceCtorEq] at h h'
  subst h h'
  have h1 := Nat.mul_le_mul_right m hd
  omega

/-- With the full multiple, the budget is the depth, capped. -/
theorem budget_full (d : Nat) (h : d * 10000 < 2 ^ 128) :
    budget d (multiple 2) = some (min d feedOiCap) := by
  simp only [budget, multiple, if_neg (show (2 : Nat) ≠ 1 by decide), if_pos h,
    Nat.mul_div_cancel d (show 0 < 10000 by decide)]

/-- With a single contributing row, the budget is a quarter of the depth (rounded down), capped. -/
theorem budget_single (d : Nat) (h : d * 2500 < 2 ^ 128) :
    budget d (multiple 1) = some (min (d / 4) feedOiCap) := by
  have hq : d * 2500 / 10000 = d / 4 := by
    rw [show (10000 : Nat) = 4 * 2500 by decide, Nat.mul_div_mul_right d 4 (by decide)]
  simp only [budget, multiple, if_true, if_pos h, hq]

/-- A hash built by `quality_policy_hash` is recognised by `is_quality`, whatever the binding. -/
theorem isQuality_qualityHash (b : List Nat) : isQuality (qualityHash b) = true := by
  simp [isQuality, qualityHash, qualityPrefix]

end RealSpec.OracleBudget
