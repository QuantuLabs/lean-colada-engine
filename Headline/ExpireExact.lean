/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.ExpireExact
public import Headline.ExpireRewards
public import Headline.ConvertWide

/-!
# Headline theorems on `candidate_expire_settler_rewards` with the conversion it calls

Headline theorems on the extracted `candidate_expire_settler_rewards` with the conversion it calls
(programs/engine at commit d8a4d29f), from `Interface.ExpireExact`, the headline theorems of
`Headline/ExpireRewards.lean` and the closed form of the conversion in `Props/ConvertWide.lean`:
no hypothesis on what the conversion answers, nor on the margin encoder (it returns on every
margin, a statement of `Interface.ExpireExact.Refines`).

Rust source: `accounting/liquidation.rs`, `convert.rs` and `state/accounts.rs` under
`programs/engine/src` at commit d8a4d29f, as `Interface.ExpireExact` gives it.

The theorems take the `Refines` statements of `Interface.ExpireExact` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.ExpireExact
open Interface.ExpireRewards
open Interface.ExpireExact (debitAnswer)
open ColadaEngineM ColadaEngineM.Convert RealSpec.ConvertWide
open Headline.ConvertWide (u64_le u128_le scale_err)
open RealSpec.ExpireRewards (Margin expire expireWith backingDelta free after backingDelta_le
  expire_ok)

/-! ### The conversion's answer -/

/-- A value the conversion answers on a `u64` quote and a `u128` price implies decimals with a
    scale `s` and a nonzero price, and is the debit rounded up,
    `⌈quote · s · 2^64 / (price · 10^6)⌉`. -/
theorem debit_value {q p d w : Nat} (hq : q ≤ U64_MAX) (hp : p ≤ U128_MAX)
    (h : debitAnswer q p d = .ok w) :
    ∃ s, collateralScale d = .ok s ∧ p ≠ 0 ∧ w = ceilDiv (q * s * Q64) (p * E6) := by
  rcases scale_cases d with ⟨hs, -⟩ | ⟨s, hs, -, -⟩
  · rw [debitAnswer, atomsDebitCeilWide_err (atomRatioWide_dec hs)] at h
    exact absurd h (by simp [Except.mapError])
  · by_cases hz : p = 0
    · subst hz
      rw [debitAnswer, atomsDebitCeilWide_err (atomRatioWide_zero hs)] at h
      exact absurd h (by simp [Except.mapError])
    · have hs128 : s ≤ U128_MAX := by
        have := (scale_bounds hs).2
        unfold U128_MAX
        omega
      rw [debitAnswer, atomsDebitCeilWide_ok hp hs hz (u64_mul_u128 hq hs128)] at h
      have hw : ceilDiv (q * s * Q64) (p * E6) = w := by simpa [Except.mapError] using h
      exact ⟨s, hs, hz, hw.symm⟩

/-- Decimals outside 6..9: the conversion answers the code of `InvalidDecimals` (72). -/
theorem debit_invalid_decimals (q p : Nat) {d : Nat} (hd : d < 6 ∨ 9 < d) :
    debitAnswer q p d = .error 72 := by
  rw [debitAnswer, atomsDebitCeilWide_err (atomRatioWide_dec (scale_err hd))]; rfl

/-- Decimals in 6..9 and a zero price: the conversion answers the code of `ZeroPrice` (29). -/
theorem debit_zero_price (q : Nat) {d : Nat} (hd : 6 ≤ d ∧ d ≤ 9) :
    debitAnswer q 0 d = .error 29 := by
  rcases scale_cases d with ⟨-, h⟩ | ⟨s, hs, -, -⟩
  · omega
  · rw [debitAnswer, atomsDebitCeilWide_err (atomRatioWide_zero hs)]; rfl

/-! ### The expiry -/

/-- An expiry with pending settler rewards that returns pays the creator the pending rewards less
    the backing delta `backingDelta` gives. -/
theorem expire_delta {g n : Margin} {same ready closed : Bool} {debit : Except Nat Nat}
    {encOld : Option Nat} {encNew : Nat → Option Nat} {s : Nat}
    (h : expire g same ready closed debit encOld encNew = .ok (n, s)) (hp : g.pending ≠ 0) :
    ∃ d, backingDelta g.pending closed debit = .ok d ∧ s = g.pending - d := by
  unfold expire at h
  by_cases h1 : same = false
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : ready = false
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  cases ho : encOld with
  | some c => rw [ho] at h; cases h
  | none =>
    rw [ho] at h
    dsimp only at h
    rw [if_neg hp] at h
    cases hb : backingDelta g.pending closed debit with
    | error c => rw [hb] at h; cases h
    | ok d =>
      rw [hb] at h
      dsimp only at h
      refine ⟨d, rfl, ?_⟩
      unfold expireWith at h
      by_cases h4 : RealSpec.ExpireRewards.U32_MAX < g.epoch + 1
      · rw [if_pos h4] at h; cases h
      rw [if_neg h4] at h
      by_cases h5 : g.claims < d
      · rw [if_pos h5] at h; cases h
      rw [if_neg h5] at h
      by_cases h6 : RealSpec.ExpireRewards.U64_MAX < g.backing + d
      · rw [if_pos h6] at h; cases h
      rw [if_neg h6] at h
      by_cases h7 : RealSpec.ExpireRewards.U64_MAX < g.rev + 1
      · rw [if_pos h7] at h; cases h
      rw [if_neg h7] at h
      cases he : encNew d with
      | some c => rw [he] at h; cases h
      | none =>
        rw [he] at h
        dsimp only at h
        cases hx : free (after g d) with
        | error c => rw [hx] at h; cases h
        | ok x =>
          rw [hx] at h
          dsimp only at h
          cases hy : free g with
          | error c => rw [hy] at h; cases h
          | ok y =>
            rw [hy] at h
            dsimp only at h
            by_cases h8 : x = y
            · rw [if_pos h8] at h
              cases h
              rfl
            · rw [if_neg h8] at h; cases h

variable {m : Model}

/-- On every input, the expiry answers as `expire` of the fields read, with the answer of the
    conversion on the terminal positive quote, the low price and the decimals, and the encoder's
    answers on the margin and on the margin after. -/
theorem answer (hm : Interface.ExpireExact.Refines m)
    (g : m.G) (s : m.S) (d : Std.U8) (closed : Bool) :
    Interface.Refines m.code (m.candidate_expire_settler_rewards g s d closed) m.rdC
      (expire (m.rdG g) (m.same g s) (m.ready g s) closed
        (debitAnswer (m.quote s).val (m.pLo s).val d.val) (m.encC g)
        (fun k => m.encC (m.next g k))) := by
  obtain ⟨r, hr, hw⟩ := hm.debit (m.quote s) (m.pLo s) d
  have ha := hm.base.expire g s d closed r hm.encode hr
  rw [hw] at ha
  exact ha

/-- An expiry never pays more than the pending rewards, with no hypothesis on the conversion or
    the encoder: a candidate the expiry returns was made on the margin's own market, once the
    market was settled and the solvency account terminal and collecting with its funding not
    frozen; its creator surplus is at most the pending settler reward atoms; the rest of them (the
    backing delta) moves from the payable claim atoms to the backing atoms; no settler reward
    atoms stay pending; the free atoms of the market do not change; and every other field of the
    margin is kept. -/
theorem expiry_within_pending (hm : Interface.ExpireExact.Refines m) {g : m.G} {s : m.S}
    {d : Std.U8} {closed : Bool} {c : m.C}
    (h : m.candidate_expire_settler_rewards g s d closed = ok (.Ok c)) :
    m.same g s = true ∧ m.ready g s = true ∧ (m.surplus c).val ≤ (m.rdG g).pending ∧
      (m.rdG (m.margin c)).backing = (m.rdG g).backing + ((m.rdG g).pending - (m.surplus c).val) ∧
      (m.rdG (m.margin c)).claims + ((m.rdG g).pending - (m.surplus c).val) = (m.rdG g).claims ∧
      (m.rdG (m.margin c)).pending = 0 ∧ free (m.rdG (m.margin c)) = free (m.rdG g) ∧
      m.idG (m.margin c) = m.idG g := by
  obtain ⟨r, hr, -⟩ := hm.debit (m.quote s) (m.pLo s) d
  exact Headline.ExpireRewards.expiry_within_pending hm.base hm.encode hr h

/-- Without pending settler rewards, a candidate the expiry returns has the margin's fields and
    no creator surplus, with no hypothesis on the conversion or the encoder. -/
theorem expiry_without_pending (hm : Interface.ExpireExact.Refines m) {g : m.G} {s : m.S}
    {d : Std.U8} {closed : Bool} {c : m.C}
    (h : m.candidate_expire_settler_rewards g s d closed = ok (.Ok c))
    (hp : (m.rdG g).pending = 0) :
    m.rdG (m.margin c) = m.rdG g ∧ (m.surplus c).val = 0 := by
  obtain ⟨r, hr, -⟩ := hm.debit (m.quote s) (m.pLo s) d
  exact Headline.ExpireRewards.expiry_without_pending hm.base hm.encode hr h hp

/-- With a closed pool and pending settler rewards, a candidate the expiry returns: the decimals
    have a scale `sc` and the low price is not zero, and the backing delta (the pending rewards
    less the creator surplus) is the smaller of the pending rewards and the atoms the terminal
    positive quote requires at the low price, rounded up, `⌈quote · sc · 2^64 / (pLo · 10^6)⌉`
    (`u64::MAX` when they do not fit `u64`). -/
theorem expiry_closed (hm : Interface.ExpireExact.Refines m)
    {g : m.G} {s : m.S} {d : Std.U8} {c : m.C}
    (h : m.candidate_expire_settler_rewards g s d true = ok (.Ok c))
    (hp : (m.rdG g).pending ≠ 0) :
    ∃ sc, collateralScale d.val = .ok sc ∧ (m.pLo s).val ≠ 0 ∧
      (m.rdG g).pending - (m.surplus c).val = min (m.rdG g).pending
        (min (ceilDiv ((m.quote s).val * sc * Q64) ((m.pLo s).val * E6))
          RealSpec.ExpireRewards.U64_MAX) := by
  have hs := (answer hm g s d true).ok_spec h
  unfold Model.rdC at hs
  obtain ⟨δ, hb, hsur⟩ := expire_delta hs hp
  have hle := backingDelta_le hb
  unfold backingDelta at hb
  rw [if_pos rfl] at hb
  cases hd : debitAnswer (m.quote s).val (m.pLo s).val d.val with
  | error e => rw [hd] at hb; cases hb
  | ok v =>
    rw [hd] at hb
    simp only [Except.ok.injEq] at hb
    obtain ⟨sc, hsc, hz, hv⟩ := debit_value (u64_le _) (u128_le _) hd
    refine ⟨sc, hsc, hz, ?_⟩
    rw [← hv, hb, hsur]
    omega

/-- With an open pool and pending settler rewards, a candidate the expiry returns has no creator
    surplus: all the pending rewards move from the payable claim atoms to the backing atoms. -/
theorem expiry_open (hm : Interface.ExpireExact.Refines m)
    {g : m.G} {s : m.S} {d : Std.U8} {c : m.C}
    (h : m.candidate_expire_settler_rewards g s d false = ok (.Ok c))
    (hp : (m.rdG g).pending ≠ 0) :
    (m.surplus c).val = 0 ∧
      (m.rdG (m.margin c)).backing = (m.rdG g).backing + (m.rdG g).pending ∧
      (m.rdG (m.margin c)).claims + (m.rdG g).pending = (m.rdG g).claims := by
  have hs := (answer hm g s d false).ok_spec h
  unfold Model.rdC at hs
  obtain ⟨δ, hb, hsur⟩ := expire_delta hs hp
  obtain ⟨-, -, -, -, h5, h6, -⟩ := expire_ok hs
  have hδ : (m.rdG g).pending = δ := by
    unfold backingDelta at hb
    simpa using hb
  have h0 : (m.surplus c).val = 0 := by rw [hsur, hδ]; omega
  rw [h0, Nat.sub_zero] at h5 h6
  exact ⟨h0, h5, h6⟩

/-- With a closed pool and pending settler rewards, once the margin and the solvency account name
    the same market, the market is ready and the encoder accepts the margin, decimals outside 6..9
    are refused with `InvalidDecimals` (72). -/
theorem expiry_invalid_decimals (hm : Interface.ExpireExact.Refines m) (g : m.G) (s : m.S)
    (d : Std.U8)
    (h1 : m.same g s = true) (h2 : m.ready g s = true) (h3 : m.encC g = none)
    (hp : (m.rdG g).pending ≠ 0) (hd : d.val < 6 ∨ 9 < d.val) :
    ∃ e, m.candidate_expire_settler_rewards g s d true = ok (.Err e) ∧ m.code e = 72 := by
  have ha := answer hm g s d true
  have hr : expire (m.rdG g) (m.same g s) (m.ready g s) true
      (debitAnswer (m.quote s).val (m.pLo s).val d.val) (m.encC g)
      (fun k => m.encC (m.next g k)) = .error 72 := by
    rw [debit_invalid_decimals _ _ hd, h1, h2, h3]
    unfold expire backingDelta
    simp [hp]
  exact ha.spec_err hr

/-- With a closed pool and pending settler rewards, once the same checks pass, decimals in 6..9
    and a zero low price are refused with `ZeroPrice` (29). -/
theorem expiry_zero_price (hm : Interface.ExpireExact.Refines m) (g : m.G) (s : m.S)
    (d : Std.U8)
    (h1 : m.same g s = true) (h2 : m.ready g s = true) (h3 : m.encC g = none)
    (hp : (m.rdG g).pending ≠ 0) (hd : 6 ≤ d.val ∧ d.val ≤ 9) (hz : (m.pLo s).val = 0) :
    ∃ e, m.candidate_expire_settler_rewards g s d true = ok (.Err e) ∧ m.code e = 29 := by
  have ha := answer hm g s d true
  have hr : expire (m.rdG g) (m.same g s) (m.ready g s) true
      (debitAnswer (m.quote s).val (m.pLo s).val d.val) (m.encC g)
      (fun k => m.encC (m.next g k)) = .error 29 := by
    rw [hz, debit_zero_price _ hd, h1, h2, h3]
    unfold expire backingDelta
    simp [hp]
  exact ha.spec_err hr

end Headline.ExpireExact
