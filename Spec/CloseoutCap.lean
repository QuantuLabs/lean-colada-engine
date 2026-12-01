/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of two liquidation exits of `accounting/liquidation.rs`

Hand specification of two liquidation exits of `accounting/liquidation.rs` (programs/engine at
the program candidate d8a4d29f), on integers; nothing here is extracted:
`liquidation_reward_cap_atoms` (liquidation.rs:481), the most collateral atoms a liquidation
rewards, and `closeout_capacity_sufficient_vnext` (liquidation.rs:289), whether a ready closeout
certificate still covers a required quote. Each reads the answer of a wide conversion of
`convert.rs` (`atoms_payout_floor_wide`, `quote_e6_floor_wide`); that answer is a parameter:
the `U256` value it returns, or the code of its error.

A hand-written model: `Interface.CloseoutCap` states the equality of the extracted functions with
it.
-/

@[expose] public section

set_option linter.deprecated false

namespace RealSpec.CloseoutCap

/-- The largest `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- The error code `CloseoutCapacityUnavailable` (117). -/
def UNAVAILABLE : Nat := 117

/-- A wide value narrowed to 64 bits as `try_u64().unwrap_or(u64::MAX)` reads it: the value when
    it is below `2^64`, else `u64::MAX`. -/
def narrow (w : Nat) : Nat := if w < 2 ^ 64 then w else U64_MAX

/-- `liquidation_reward_cap_atoms`: the collateral atoms worth 50,000,000 quote units (50 at six
    decimals) at the collateral's upper price, as the conversion `atoms_payout_floor_wide` answers
    (`conv`: `.ok` its value, `.error` the code of its error), narrowed to 64 bits. -/
def rewardCap (conv : Except Nat Nat) : Except Nat Nat :=
  match conv with
  | .ok w => .ok (narrow w)
  | .error c => .error c

/-- A closeout capacity certificate, the fields `closeout_capacity_sufficient_vnext` reads: ready
    or not, the margin revision and the solvency revision it was accepted at, and the most quote
    it absorbs. -/
structure Cap where
  ready : Bool
  srcMargin : Nat
  srcSolvency : Nat
  maxAbsorb : Nat
  deriving DecidableEq, Repr

/-- `close_only_valuation_live_vnext` (liquidation.rs:280): a carried valuation is live; a fresh
    one while the slot is not past the retained joint observation's validity. -/
def live (carried : Bool) (slot validUntil : Nat) : Bool := carried || decide (slot ≤ validUntil)

/-- A certificate is usable: ready, accepted at the margin's present revision and at the solvency
    revision just before the present one, with a live valuation. -/
def usable (c : Cap) (marginRev solvencyRev : Nat) (isLive : Bool) : Bool :=
  c.ready && decide (c.srcMargin = marginRev) && decide (c.srcSolvency + 1 = solvencyRev) && isLive

/-- The current capacity: the quote value of the backing at the collateral's lower price, as the
    conversion `quote_e6_floor_wide` answers (`conv`: `some` its value, `none` for an error),
    narrowed to 64 bits and read as `u64::MAX` on an error, less the bad debt, floored at 0. -/
def current (conv : Option Nat) (badDebt : Nat) : Nat :=
  (match conv with
   | some w => narrow w
   | none => U64_MAX) - badDebt

/-- `closeout_capacity_sufficient_vnext`: refused with `CloseoutCapacityUnavailable` unless the
    solvency account holds a usable certificate; then whether the smaller of the certificate's
    maximum and the current capacity covers the required quote. -/
def sufficient (cap : Option Cap) (marginRev solvencyRev : Nat) (isLive : Bool)
    (conv : Option Nat) (badDebt required : Nat) : Except Nat Bool :=
  match cap with
  | some c =>
    if usable c marginRev solvencyRev isLive then
      .ok (decide (required ≤ min c.maxAbsorb (current conv badDebt)))
    else .error UNAVAILABLE
  | none => .error UNAVAILABLE

theorem narrow_le (w : Nat) : narrow w ≤ U64_MAX := by
  unfold narrow U64_MAX; split <;> omega

theorem narrow_eq_min (w : Nat) : narrow w = min w U64_MAX := by
  unfold narrow U64_MAX; split <;> omega

/-- The reward cap is never above `u64::MAX`, is the conversion's value when that is not above
    it, and an error is the conversion's own. -/
theorem rewardCap_ok {conv : Except Nat Nat} {v : Nat} (h : rewardCap conv = .ok v) :
    v ≤ U64_MAX ∧ ∃ w, conv = .ok w ∧ v = min w U64_MAX := by
  unfold rewardCap at h
  split at h
  · cases h; exact ⟨narrow_le _, _, rfl, narrow_eq_min _⟩
  · cases h

theorem rewardCap_error {conv : Except Nat Nat} {c : Nat} (h : rewardCap conv = .error c) :
    conv = .error c := by
  unfold rewardCap at h
  split at h
  · cases h
  · cases h; rfl

/-- The current capacity is never above `u64::MAX` less the bad debt. -/
theorem current_le (conv : Option Nat) (badDebt : Nat) :
    current conv badDebt ≤ U64_MAX - badDebt := by
  unfold current
  split
  · exact Nat.sub_le_sub_right (narrow_le _) _
  · exact Nat.le_refl _

/-- The capacity check answers that the capacity covers the required quote only with a usable
    certificate whose maximum covers it and when the current capacity covers it too: never for a
    quote above the certificate's maximum, above the converted backing less the bad debt, or with
    a certificate that is not ready, stale or with an expired valuation. -/
theorem sufficient_true {cap : Option Cap} {mr sr : Nat} {isLive : Bool} {conv : Option Nat}
    {bd req : Nat} (h : sufficient cap mr sr isLive conv bd req = .ok true) :
    ∃ c, cap = some c ∧ c.ready = true ∧ c.srcMargin = mr ∧ c.srcSolvency + 1 = sr ∧
      isLive = true ∧ req ≤ c.maxAbsorb ∧ req ≤ current conv bd := by
  unfold sufficient at h
  split at h
  · rename_i c
    split at h
    · rename_i hu
      have hr := Except.ok.inj h
      simp only [decide_eq_true_eq] at hr
      simp only [usable, Bool.and_eq_true, decide_eq_true_eq] at hu
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hu
      exact ⟨c, rfl, h1, h2, h3, h4, Nat.le_trans hr (Nat.min_le_left _ _),
        Nat.le_trans hr (Nat.min_le_right _ _)⟩
    · cases h
  · cases h

/-- The only error of the capacity check is `CloseoutCapacityUnavailable`, and it is returned
    exactly when there is no usable certificate. -/
theorem sufficient_error {cap : Option Cap} {mr sr : Nat} {isLive : Bool} {conv : Option Nat}
    {bd req c : Nat} (h : sufficient cap mr sr isLive conv bd req = .error c) :
    c = UNAVAILABLE ∧ ∀ k, cap = some k → usable k mr sr isLive = false := by
  unfold sufficient at h
  split at h
  · rename_i k
    split at h
    · cases h
    · rename_i hu
      cases h
      refine ⟨rfl, fun k' hk => ?_⟩
      cases hk
      simpa using hu
  · cases h
    exact ⟨rfl, fun k hk => by cases hk⟩

end RealSpec.CloseoutCap
