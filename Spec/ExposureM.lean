/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of the open-interest caps and counters (module copy)

Module copy of the hand specification `Spec/Exposure.lean`
(the open-interest caps and counters, `exposure.rs`),
for the Lean `module` proofs: the same declarations word for word, in the namespace
`RealSpec.ExposureM`.

A hand-written model: `Interface.Exposure` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.ExposureM

/-- Errors of `exposure.rs`. -/
inductive ExpError where
  | overflow
  | underflow
  | invalidConfig
  | executionBoundsExceeded

/-- `MAX_POSITION_NOTIONAL_QUOTE_E6` (exposure.rs:6). -/
def maxPositionNotional : Nat := 2 ^ 44

/-- `effective_beta_limit` (exposure.rs:14): the start limit when the raw limit is 0. -/
def effectiveBetaLimit (raw start : Nat) : Nat := if raw = 0 then start else raw

/-- `bounded_worst_case_closeout_notional_for_liquidity` (exposure.rs:31): `liq · bps / 10⁴`,
    refused when it is 0 (`InvalidConfig`) or does not fit in 64 bits (`Overflow`). The `u128`
    product of a `u64` and a `u16` cannot overflow, so its refusal is not in the specification. -/
def closeoutCap (bps liq : Nat) : Except ExpError Nat :=
  if liq * bps / 10000 = 0 then .error .invalidConfig
  else if 2 ^ 64 ≤ liq * bps / 10000 then .error .overflow
  else .ok (liq * bps / 10000)

/-- The post-trade cap of `validate_cap_v2_live_post_notional`:
    `min(2^44, policy, free · κ / 10⁴, closeout)`. -/
def postCap (free kappa policy closeout : Nat) : Nat :=
  min (min maxPositionNotional policy) (min (free * kappa / 10000) closeout)

/-- `validate_cap_v2_live_post_notional` (exposure.rs:46): refused when the post-trade cap is 0
    or below the post-trade notional. -/
def validateCap (bps free kappa policy post : Nat) : Except ExpError Unit :=
  match closeoutCap bps free with
  | .error e => .error e
  | .ok c =>
    if postCap free kappa policy c = 0 ∨ postCap free kappa policy c < post then
      .error .executionBoundsExceeded
    else .ok ()

set_option linter.deprecated false in
/-- An accepted post-trade notional is at most `2^44`, the policy cap, `κ` of the free equity,
    and the open-interest share `bps` of the free equity. -/
theorem validateCap_ok {bps free kappa policy post : Nat}
    (h : validateCap bps free kappa policy post = .ok ()) :
    post ≤ maxPositionNotional ∧ post ≤ policy ∧ post ≤ free * kappa / 10000 ∧
      post ≤ free * bps / 10000 := by
  unfold validateCap at h
  cases hc : closeoutCap bps free with
  | error e => rw [hc] at h; cases h
  | ok c =>
    rw [hc] at h
    dsimp only at h
    have hcv : c = free * bps / 10000 := by
      unfold closeoutCap at hc
      split at hc
      · cases hc
      · split at hc
        · cases hc
        · cases hc; rfl
    have hle : post ≤ postCap free kappa policy c := by
      by_cases h1 : postCap free kappa policy c = 0 ∨ postCap free kappa policy c < post
      · rw [if_pos h1] at h; cases h
      · omega
    unfold postCap at hle
    rw [← hcv]
    exact ⟨(Nat.le_min.mp (Nat.le_min.mp hle).1).1, (Nat.le_min.mp (Nat.le_min.mp hle).1).2,
      (Nat.le_min.mp (Nat.le_min.mp hle).2).1, (Nat.le_min.mp (Nat.le_min.mp hle).2).2⟩

/-- The open-interest fields of a feed account. -/
structure FeedOi where
  budget : Nat
  reserved : Nat
  filled : Nat
  total : Nat
  openCount : Nat
  revision : Nat
  slot : Nat
  ts : Int

/-- The account with its total set to reserved + filled. -/
def withTotal (f : FeedOi) : FeedOi :=
  ⟨f.budget, f.reserved, f.filled, f.reserved + f.filled, f.openCount, f.revision, f.slot, f.ts⟩

/-- `touch_feed_oi` (exposure.rs:72): the total becomes reserved + filled and is written before
    the budget check; refused above the budget; otherwise revision + 1 and the mutation clock. -/
def touch (f : FeedOi) (slot : Nat) (ts : Int) : Except ExpError Unit × FeedOi :=
  if 2 ^ 128 ≤ f.reserved + f.filled then (.error .overflow, f)
  else if f.budget < f.reserved + f.filled then (.error .executionBoundsExceeded, withTotal f)
  else if 2 ^ 64 ≤ f.revision + 1 then (.error .overflow, withTotal f)
  else (.ok (), ⟨f.budget, f.reserved, f.filled, f.reserved + f.filled, f.openCount, f.revision + 1,
    slot, ts⟩)

/-- The account with new filled open interest and open count. -/
def withFilled (f : FeedOi) (filled openCount : Nat) : FeedOi :=
  ⟨f.budget, f.reserved, filled, f.total, openCount, f.revision, f.slot, f.ts⟩

/-- `feed_oi_increment_filled` (exposure.rs:94). -/
def incrementFilled (f : FeedOi) (amount : Nat) (incOpen : Bool) (slot : Nat) (ts : Int) :
    Except ExpError Unit × FeedOi :=
  if 2 ^ 128 ≤ f.filled + amount then (.error .overflow, f)
  else if incOpen = true ∧ 2 ^ 64 ≤ f.openCount + 1 then
    (.error .overflow, withFilled f (f.filled + amount) f.openCount)
  else touch (withFilled f (f.filled + amount) (if incOpen then f.openCount + 1 else f.openCount))
    slot ts

/-- `feed_oi_decrement_filled` (exposure.rs:115). -/
def decrementFilled (f : FeedOi) (amount : Nat) (decOpen : Bool) (slot : Nat) (ts : Int) :
    Except ExpError Unit × FeedOi :=
  if f.filled < amount then (.error .underflow, f)
  else if decOpen = true ∧ f.openCount = 0 then
    (.error .underflow, withFilled f (f.filled - amount) f.openCount)
  else touch (withFilled f (f.filled - amount) (if decOpen then f.openCount - 1 else f.openCount))
    slot ts

set_option linter.deprecated false in
/-- After a successful touch, the total is reserved + filled, within the budget, and the
    revision is one higher. -/
theorem touch_ok {f : FeedOi} {slot : Nat} {ts : Int} (h : (touch f slot ts).1 = .ok ()) :
    (touch f slot ts).2.total = f.reserved + f.filled ∧ (touch f slot ts).2.total ≤ f.budget ∧
      (touch f slot ts).2.revision = f.revision + 1 := by
  unfold touch at h ⊢
  by_cases h1 : 2 ^ 128 ≤ f.reserved + f.filled
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h ⊢
  by_cases h2 : f.budget < f.reserved + f.filled
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h ⊢
  by_cases h3 : 2 ^ 64 ≤ f.revision + 1
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3]
  exact ⟨rfl, by dsimp only; omega, rfl⟩

set_option linter.deprecated false in
theorem touch_filled (f : FeedOi) (slot : Nat) (ts : Int) :
    (touch f slot ts).2.filled = f.filled := by
  unfold touch withTotal
  by_cases h1 : 2 ^ 128 ≤ f.reserved + f.filled
  · rw [if_pos h1]
  rw [if_neg h1]
  by_cases h2 : f.budget < f.reserved + f.filled
  · rw [if_pos h2]
  rw [if_neg h2]
  by_cases h3 : 2 ^ 64 ≤ f.revision + 1
  · rw [if_pos h3]
  rw [if_neg h3]

set_option linter.deprecated false in
/-- A successful increment adds the amount to the filled open interest, and the new total is
    within the budget. -/
theorem incrementFilled_ok {f : FeedOi} {a : Nat} {inc : Bool} {slot : Nat} {ts : Int}
    (h : (incrementFilled f a inc slot ts).1 = .ok ()) :
    (incrementFilled f a inc slot ts).2.filled = f.filled + a ∧
      (incrementFilled f a inc slot ts).2.total = f.reserved + (f.filled + a) ∧
      (incrementFilled f a inc slot ts).2.total ≤ f.budget := by
  unfold incrementFilled at h ⊢
  by_cases h1 : 2 ^ 128 ≤ f.filled + a
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h ⊢
  by_cases h2 : inc = true ∧ 2 ^ 64 ≤ f.openCount + 1
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h ⊢
  obtain ⟨t1, t2, _⟩ := touch_ok h
  exact ⟨by rw [touch_filled]; rfl, t1, t2⟩

end RealSpec.ExposureM
