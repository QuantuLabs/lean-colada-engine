/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.RingClaim
public import Headline.Ring

/-!
# Headline theorems on `accounting::ring::checked_bucket_claim_total`

Headline theorems on `accounting::ring::checked_bucket_claim_total`, `apply_trader_ring_plan` and
`candidate_trader_claim_payout` at the program candidate edba36ea (engine tree d8a4d29f), from
`Interface.RingClaim`: the claim total is the two mature amounts plus the 100 cells, below
`2^64`; an enabled plan of `plan_trader_ring`, once applied, adds exactly the issued atoms to the
mature amount plus the 50 cells; a claim pays exactly the mature amount of the side once
advanced, which is positive and at most what the side held; the side then holds what it held
minus the payout (mature plus the 50 cells is conserved), the other side is unchanged, the
margin's payable claim atoms, its recognized raw atoms and the vault each drop by the payout, the
vault still covers the recognized raw atoms, and the same claim cannot be paid twice.

The theorems take the `Refines` statements of `Interface.RingClaim` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.RingClaim
open Interface.Ring Interface.RingClaim
open RealSpec.OpenAllocation (Margin marketFree OVERFLOW PROFILE)

/-- The side a claim pays from: the owner side when `owner`, the fee side otherwise. -/
def side (owner : Bool) (t : Bucket) : Side := if owner then t.owner else t.fee

/-- The other side of the bucket. -/
def other (owner : Bool) (t : Bucket) : Side := if owner then t.fee else t.owner

/-- The paid nonce of the side a claim pays from. -/
def nonce (owner : Bool) (t : Bucket) : Nat := if owner then t.ownerNonce else t.feeNonce

/-! ### On integers -/

theorem claimTotal_ok {o f : Side} {v : Nat} (h : claimTotal o f = .ok v) :
    v = held o + held f ∧ v < 2 ^ 64 := by
  unfold claimTotal at h
  generalize held o + held f = x at h ⊢
  split at h
  · cases h; exact ⟨rfl, by assumption⟩
  · cases h

theorem claimTotal_overflow {o f : Side} (h : 2 ^ 64 ≤ held o + held f) :
    claimTotal o f = .error OVERFLOW := by
  unfold claimTotal
  rw [if_neg (by omega)]

/-- `applied` is the ring `Headline.Ring.after` describes. -/
theorem applied_eq (ring : Nat → Nat) (p : Plan) : applied ring p = Headline.Ring.after ring p :=
  rfl

/-- An enabled plan that `plan` returns has an issue index below 50, and applying it to the side
    it was planned on adds exactly `atoms` to the mature amount plus the 50 cells. -/
theorem applyPlan_plan {ring : Nat → Nat} {mature cursor slot issueSlot atoms : Nat} {p : Plan}
    (h : plan ring mature cursor slot issueSlot atoms = .ok p) (he : p.enabled = true) :
    p.issueIndex < 50 ∧
      held (applyPlan ⟨ring, mature, cursor, slot⟩ p) =
        held ⟨ring, mature, cursor, slot⟩ + atoms := by
  obtain ⟨_, _, _, hp⟩ := Headline.Ring.plan_enabled h he
  have hb := Headline.Ring.plan_balance h he
  refine ⟨by rw [hp]; exact Nat.mod_lt _ (by decide), ?_⟩
  unfold applyPlan
  rw [if_pos he]
  exact hb

/-- What a claim that returns a candidate tells: the side, advanced to the slot, has a positive
    mature amount, which is the payout; the margin and the bucket name the same market; the ledger
    check passed; both sides of the bucket together are within the payable claim atoms; the paid
    nonce was `expected`; the payout is at most the payable claim atoms, the recognized raw atoms
    and the vault, and after it the vault still covers the recognized raw atoms; the candidate is
    the margin and the bucket that pay it. -/
theorem claim_ok {g : Margin} {same : Bool} {t : Bucket} {vault : Nat} {owner : Bool}
    {now expected : Nat} {c : Claim} (h : claim g same t vault owner now expected = .ok c) :
    ∃ s, advance (side owner t) now = .ok s ∧ c.payout = s.mature ∧ 0 < s.mature ∧
      same = true ∧ (∃ f, marketFree g vault = .ok f) ∧
      held t.owner + held t.fee ≤ g.claims ∧
      nonce owner t = expected ∧ s.mature ≤ g.claims ∧ s.mature ≤ g.recognized ∧
      s.mature ≤ vault ∧ g.recognized - s.mature ≤ vault - s.mature ∧
      expected + 1 < 2 ^ 64 ∧ g.rev + 1 < 2 ^ 64 ∧ t.rev + 1 < 2 ^ 64 ∧
      c = ⟨payMargin g s.mature, payBucket t owner s (expected + 1), s.mature,
        vault - s.mature⟩ := by
  unfold claim at h
  by_cases h0 : same = false
  · rw [if_pos h0] at h; cases h
  rw [if_neg h0] at h
  have hs : same = true := by
    cases same
    · exact absurd rfl h0
    · rfl
  rcases hf : marketFree g vault with e | f
  · rw [hf] at h; cases h
  rw [hf] at h
  dsimp only at h
  rcases ht : claimTotal t.owner t.fee with e | total
  · rw [ht] at h; cases h
  rw [ht] at h
  dsimp only at h
  obtain ⟨htot, -⟩ := claimTotal_ok ht
  by_cases hc : g.claims < total
  · rw [if_pos hc] at h; cases h
  rw [if_neg hc] at h
  by_cases hn : (if owner then t.ownerNonce else t.feeNonce) = expected
  swap
  · rw [if_pos hn] at h; cases h
  rw [if_neg (fun h' => h' hn)] at h
  rcases ha : advance (if owner then t.owner else t.fee) now with e | s
  · rw [ha] at h; cases h
  rw [ha] at h
  dsimp only at h
  by_cases h1 : s.mature = 0
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : 2 ^ 64 ≤ expected + 1
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  by_cases h3 : g.claims < s.mature
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h
  by_cases h4 : g.recognized < s.mature
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  by_cases h5 : 2 ^ 64 ≤ g.rev + 1
  · rw [if_pos h5] at h; cases h
  rw [if_neg h5] at h
  by_cases h6 : 2 ^ 64 ≤ t.rev + 1
  · rw [if_pos h6] at h; cases h
  rw [if_neg h6] at h
  by_cases h7 : vault < s.mature
  · rw [if_pos h7] at h; cases h
  rw [if_neg h7] at h
  by_cases h8 : vault - s.mature < g.recognized - s.mature
  · rw [if_pos h8] at h; cases h
  rw [if_neg h8] at h
  cases h
  exact ⟨s, ha, rfl, by omega, hs, ⟨f, by first | rfl | exact hf⟩, by omega, hn, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩

/-- The bucket a claim writes: the side it pays from holds the advanced side with no mature
    amount, the other side is unchanged, the side's paid nonce is the next one, and the revision
    grows by 1. -/
theorem side_pay (t : Bucket) (owner : Bool) (s : Side) (n : Nat) :
    side owner (payBucket t owner s n) = { s with mature := 0 } ∧
    other owner (payBucket t owner s n) = other owner t ∧
    nonce owner (payBucket t owner s n) = n ∧ (payBucket t owner s n).rev = t.rev + 1 := by
  cases owner <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### On the extracted functions -/

/-- `checked_bucket_claim_total`, when it returns `Ok`, returns the two mature amounts plus the
    100 cells of the bucket. -/
theorem total_eq {m : Interface.RingClaim.Model} (hm : Interface.RingClaim.Refines m)
    (t : m.T) {v : Std.U64}
    (hv : m.checked_bucket_claim_total t = ok (.Ok v)) :
    v.val = held (m.rdT t).owner + held (m.rdT t).fee :=
  (claimTotal_ok (Interface.Refines.ok_spec (hm.total t) hv)).1

/-- `checked_bucket_claim_total` refuses with `Overflow` (12) a bucket whose two mature amounts
    plus 100 cells are not below `2^64`. -/
theorem total_overflow {m : Interface.RingClaim.Model} (hm : Interface.RingClaim.Refines m)
    (t : m.T)
    (h : 2 ^ 64 ≤ held (m.rdT t).owner + held (m.rdT t).fee) :
    ∃ e, m.checked_bucket_claim_total t = ok (.Err e) ∧ m.code e = OVERFLOW :=
  Interface.Refines.spec_err (hm.total t) (claimTotal_overflow h)

/-- `apply_trader_ring_plan` with an enabled plan that `plan` gives for the same ring, mature
    amount, cursor and maturity slot returns, and adds exactly `atoms` to the mature amount plus
    the 50 cells. -/
theorem apply_adds {m : Interface.RingClaim.Model} (hm : Interface.RingClaim.Refines m)
    (ring : Array Std.U64 50#usize) (mature : Std.U64)
    (cursor : Std.U8) (slot : Std.U64) (p : m.P) {issueSlot atoms : Nat}
    (hp : plan (cell ring) mature.val cursor.val slot.val issueSlot atoms = .ok (m.rdP p))
    (he : (m.rdP p).enabled = true) :
    ∃ ring' mature' cursor' slot', m.apply_trader_ring_plan ring mature cursor slot p =
      ok (ring', mature', cursor', slot') ∧
      mature'.val + cells (cell ring') = mature.val + cells (cell ring) + atoms := by
  obtain ⟨hi, hb⟩ := applyPlan_plan hp he
  obtain ⟨ring', mature', cursor', slot', h1, h2⟩ :=
    hm.apply ring mature cursor slot p (Or.inr hi)
  refine ⟨ring', mature', cursor', slot', h1, ?_⟩
  have h3 := congrArg held h2
  rw [hb] at h3
  exact h3

/-- A claim pays exactly the mature amount of its side once advanced to the slot: a positive
    amount, at most what the side held (its mature amount plus its 50 cells), at most the margin's
    payable claim atoms, its recognized raw atoms and the vault. -/
theorem pays_mature {m : Interface.RingClaim.Model} (hm : Interface.RingClaim.Refines m)
    {g : m.G} {t : m.T} {vault : Std.U64} {k : m.K}
    {now expected : Std.U64} {c : m.C}
    (hv : m.candidate_trader_claim_payout g t vault k now expected = ok (.Ok c)) :
    ∃ s, advance (side (m.isOwner k) (m.rdT t)) now.val = .ok s ∧
      (m.payout c).val = s.mature ∧
      0 < (m.payout c).val ∧ (m.payout c).val ≤ held (side (m.isOwner k) (m.rdT t)) ∧
      (m.payout c).val ≤ (m.rdG g).claims ∧ (m.payout c).val ≤ (m.rdG g).recognized ∧
      (m.payout c).val ≤ vault.val := by
  have h := Interface.Refines.ok_spec (hm.claim g t vault k now expected) hv
  obtain ⟨s, ha, hp, hpos, -, -, -, -, h1, h2, h3, -, -, -, -, -⟩ := claim_ok h
  have hb := Headline.Ring.advance_balance ha
  have hP : (m.payout c).val = s.mature := hp
  refine ⟨s, ha, hP, by omega, ?_, by omega, by omega, by omega⟩
  show (m.payout c).val ≤ (side (m.isOwner k) (m.rdT t)).mature +
    ((List.range 50).map (side (m.isOwner k) (m.rdT t)).ring).sum
  omega

/-- Mature plus the 50 cells is conserved: after a claim the side holds what it held minus the
    payout, with no mature amount left; the other side is unchanged; the side's paid nonce was
    `expected` and is `expected + 1`; the bucket revision grows by 1. -/
theorem conserves {m : Interface.RingClaim.Model} (hm : Interface.RingClaim.Refines m)
    {g : m.G} {t : m.T} {vault : Std.U64} {k : m.K}
    {now expected : Std.U64} {c : m.C}
    (hv : m.candidate_trader_claim_payout g t vault k now expected = ok (.Ok c)) :
    held (side (m.isOwner k) (m.rdT (m.bucket c))) + (m.payout c).val =
      held (side (m.isOwner k) (m.rdT t)) ∧
    (side (m.isOwner k) (m.rdT (m.bucket c))).mature = 0 ∧
    other (m.isOwner k) (m.rdT (m.bucket c)) = other (m.isOwner k) (m.rdT t) ∧
    nonce (m.isOwner k) (m.rdT t) = expected.val ∧
    nonce (m.isOwner k) (m.rdT (m.bucket c)) = expected.val + 1 ∧
    (m.rdT (m.bucket c)).rev = (m.rdT t).rev + 1 := by
  have h := Interface.Refines.ok_spec (hm.claim g t vault k now expected) hv
  obtain ⟨s, ha, hp, -, -, -, -, hn, -, -, -, -, -, -, -, hc⟩ := claim_ok h
  have hb := Headline.Ring.advance_balance ha
  have hB : m.rdT (m.bucket c) = payBucket (m.rdT t) (m.isOwner k) s (expected.val + 1) :=
    congrArg Claim.bucket hc
  have hP : (m.payout c).val = s.mature := hp
  obtain ⟨e1, e2, e3, e4⟩ := side_pay (m.rdT t) (m.isOwner k) s (expected.val + 1)
  rw [hB, hP, e1, e2, e3, e4]
  refine ⟨?_, rfl, rfl, hn, rfl, rfl⟩
  show 0 + ((List.range 50).map s.ring).sum + s.mature =
    (side (m.isOwner k) (m.rdT t)).mature +
      ((List.range 50).map (side (m.isOwner k) (m.rdT t)).ring).sum
  omega

/-- The margin pays the payout out of its payable claim atoms and its recognized raw atoms, at the
    next revision; the vault after the payout is the vault minus the payout and still covers the
    recognized raw atoms; before the claim, both sides of the bucket together were within the
    payable claim atoms. -/
theorem margin_pays {m : Interface.RingClaim.Model} (hm : Interface.RingClaim.Refines m)
    {g : m.G} {t : m.T} {vault : Std.U64} {k : m.K}
    {now expected : Std.U64} {c : m.C}
    (hv : m.candidate_trader_claim_payout g t vault k now expected = ok (.Ok c)) :
    (m.rdG (m.margin c)).claims + (m.payout c).val = (m.rdG g).claims ∧
    (m.rdG (m.margin c)).recognized + (m.payout c).val = (m.rdG g).recognized ∧
    (m.rdG (m.margin c)).rev = (m.rdG g).rev + 1 ∧
    (m.vaultAfter c).val + (m.payout c).val = vault.val ∧
    (m.rdG (m.margin c)).recognized ≤ (m.vaultAfter c).val ∧
    held (m.rdT t).owner + held (m.rdT t).fee ≤ (m.rdG g).claims := by
  have h := Interface.Refines.ok_spec (hm.claim g t vault k now expected) hv
  obtain ⟨s, -, hp, -, -, -, htot, -, h1, h2, h3, h4, -, -, -, hc⟩ := claim_ok h
  have hG : m.rdG (m.margin c) = payMargin (m.rdG g) s.mature := congrArg Claim.margin hc
  have hV : (m.vaultAfter c).val = vault.val - s.mature := congrArg Claim.vaultAfter hc
  have hP : (m.payout c).val = s.mature := hp
  rw [hG, hV, hP]
  simp only [payMargin]
  exact ⟨by omega, by omega, trivial, by omega, h4, htot⟩

/-- The same claim cannot be paid twice: once a claim with the paid nonce `expected` returns a
    candidate, a claim of the same kind with the same `expected` on the candidate's bucket (with
    any margin, vault and slot) returns no candidate. -/
theorem no_replay {m : Interface.RingClaim.Model} (hm : Interface.RingClaim.Refines m)
    {g : m.G} {t : m.T} {vault : Std.U64} {k : m.K}
    {now expected : Std.U64} {c : m.C}
    (hv : m.candidate_trader_claim_payout g t vault k now expected = ok (.Ok c))
    (g' : m.G) (vault' now' : Std.U64) (c' : m.C) :
    m.candidate_trader_claim_payout g' (m.bucket c) vault' k now' expected ≠ ok (.Ok c') := by
  intro h'
  have a := (conserves hm hv).2.2.2.2.1
  have b := (conserves hm h').2.2.2.1
  omega

/-- A claim writes no field of the margin but its payable claim atoms, its recognized raw atoms
    and its revision, and no field of the bucket but the four of the claimed side, that side's paid
    nonce and the revision. -/
theorem keeps {m : Interface.RingClaim.Model} (hm : Interface.RingClaim.Refines m)
    {g : m.G} {t : m.T} {vault : Std.U64} {k : m.K}
    {now expected : Std.U64} {c : m.C}
    (hv : m.candidate_trader_claim_payout g t vault k now expected = ok (.Ok c)) :
    m.idG (m.margin c) = m.idG g ∧ m.idT k (m.bucket c) = m.idT k t :=
  hm.keeps g t vault k now expected c hv

/-- A margin and a bucket that do not name the same market, incarnation, collateral descriptor and
    descriptor hash are refused with `CollateralProfileMismatch` (73). -/
theorem refuses_profile {m : Interface.RingClaim.Model} (hm : Interface.RingClaim.Refines m)
    (g : m.G) (t : m.T) (vault : Std.U64)
    (k : m.K) (now expected : Std.U64) (h : m.same g t = false) :
    ∃ e, m.candidate_trader_claim_payout g t vault k now expected = ok (.Err e) ∧
      m.code e = PROFILE :=
  Interface.Refines.spec_err (hm.claim g t vault k now expected) (by unfold claim; rw [if_pos h])

end Headline.RingClaim
