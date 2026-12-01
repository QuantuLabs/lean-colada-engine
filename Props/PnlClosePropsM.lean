/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.PnlCloseM
public import Props.FundingM

/-!
# Properties of `RealSpec.PnlClose.closeOwnerDelta` (module copy)

Properties of `RealSpec.PnlClose.closeOwnerDelta` (pnl.rs:73), proven on the specification only.
They carry over to the extracted `close_owner_delta` through `close_owner_delta_refines`.
Uses the closed forms of the engine's funding specification (`ColadaEngine.Proofs.Funding`).
Module copy of `Props/PnlCloseProps.lean` (namespace `RealSpec.PnlCloseM`).
-/

@[expose] public section

namespace RealSpec.PnlCloseM
open ColadaEngineM ColadaEngineM.Funding

theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β} :
    (x >>= f) = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => simp only [bind, Except.bind, reduceCtorEq, false_and, exists_false]
  | ok a => simp only [bind, Except.bind, Except.ok.injEq, exists_eq_left']

theorem mapError_eq_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

theorem ckSum_eq_ok {v w : Int} : ckSum v = .ok w ↔ (-2 ^ 127 ≤ v ∧ v ≤ 2 ^ 127 - 1) ∧ v = w := by
  unfold ckSum
  by_cases h : -2 ^ 127 ≤ v ∧ v ≤ 2 ^ 127 - 1
  · rw [if_pos h]; simp only [Except.ok.injEq]; exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩
  · rw [if_neg h]; simp only [reduceCtorEq, false_iff]; exact fun e => h e.1

theorem remainderU64_eq_ok {r : Int} {n : Nat} :
    remainderU64 r = .ok n ↔ (0 ≤ r ∧ r ≤ 2 ^ 64 - 1) ∧ r.toNat = n := by
  unfold remainderU64
  by_cases h : 0 ≤ r ∧ r ≤ 2 ^ 64 - 1
  · rw [if_pos h]; simp only [Except.ok.injEq]; exact ⟨fun e => ⟨h, e⟩, fun e => e.2⟩
  · rw [if_neg h]; simp only [reduceCtorEq, false_iff]; exact fun e => h e.1

/-- The pieces of an accepted funded close. -/
theorem funded_parts {credit : Bool} {p : Pos} {exec : Nat} {cur v : Int}
    (h : closeOwnerDelta true credit p exec cur = .ok v) :
    ∃ net base rem carried adj adjusted,
      fundedNet p.size p.entry exec p.checkpoint cur p.alloc credit = .ok net ∧
      fundingPnl p.size p.checkpoint cur 0 = .ok base ∧
      (0 ≤ p.remainder ∧ p.remainder ≤ 2 ^ 64 - 1) ∧ p.remainder.toNat = rem ∧
      fundingPnl p.size p.checkpoint cur rem = .ok carried ∧
      admitted credit carried.1 - admitted credit base.1 = adj ∧
      (-2 ^ 127 ≤ net.1 + adj ∧ net.1 + adj ≤ 2 ^ 127 - 1) ∧ net.1 + adj = adjusted ∧
      v = rustClamp adjusted (-(p.alloc : Int)) p.notional := by
  unfold closeOwnerDelta at h
  simp only [if_true, bind_eq_ok, mapError_eq_ok, remainderU64_eq_ok, ckSum_eq_ok,
    Except.ok.injEq] at h
  obtain ⟨net, h1, base, h2, rem, ⟨h3, h3'⟩, carried, h4, adj, ⟨-, h5⟩,
      adjusted, ⟨h6, h6'⟩, h7⟩ := h
  exact ⟨net, base, rem, carried, adj, adjusted, h1, h2, h3, h3', h4, h5, h6, h6', h7.symm⟩

/-- On the funded path an accepted delta never takes more than the allocated atoms and never pays
    more than the entry notional. -/
theorem funded_bounds {credit : Bool} {p : Pos} {exec : Nat} {cur v : Int}
    (h : closeOwnerDelta true credit p exec cur = .ok v) :
    -(p.alloc : Int) ≤ v ∧ v ≤ p.notional := by
  obtain ⟨_, _, _, _, _, adjusted, _, _, _, _, _, _, _, _, hv⟩ := funded_parts h
  have := rustClamp_props adjusted (-(p.alloc : Int)) p.notional (by omega)
  rw [hv]; exact ⟨this.1, this.2.1⟩

/-- On the funded path an accepted delta is the floor of the price move over the entry price, plus
    the funding with the carried remainder (`⌊(remainder − size·(index − checkpoint)) / 2^64⌋`;
    only its debit part when funding is not credited), clamped to `[-allocated, entry notional]`.
    The funding of `funded_net_and_capped` (without the remainder) cancels out. -/
theorem funded_closed {credit : Bool} {p : Pos} {exec : Nat} {cur v : Int}
    (h : closeOwnerDelta true credit p exec cur = .ok v) :
    v = rustClamp (fundedPriceLeg p.size p.entry exec +
          admitted credit ((-(p.size * (cur - p.checkpoint)) + p.remainder) / 2 ^ 64))
        (-(p.alloc : Int)) p.notional := by
  obtain ⟨net, base, rem, carried, adj, adjusted, h1, h2, h3, h3', h4, h5, _,
      h6, hv⟩ := funded_parts h
  have henv : p.size ≠ 0 ∧ p.size.natAbs ≤ 2 ^ 44 ∧ 0 < p.entry ∧ 0 < exec := by
    unfold fundedNet at h1
    by_cases hb : p.size.natAbs = 0 ∨ FUNDED_MAX_ENTRY < p.size.natAbs ∨ p.entry = 0 ∨ exec = 0
    · rw [if_pos hb] at h1; cases h1
    · simp only [FUNDED_MAX_ENTRY] at hb; omega
  rw [fundedNet_closed _ _ _ _ _ _ _ henv.1 henv.2.1 henv.2.2.1 henv.2.2.2] at h1
  simp only [Except.ok.injEq] at h1
  rw [fundingPnl_closed _ _ _ _ henv.1] at h2 h4
  split at h2
  · split at h4
    · simp only [Except.ok.injEq] at h2 h4
      rw [hv, ← h6, ← h5, ← h1, ← h2, ← h4, ← h3']
      have hr : ((p.remainder.toNat : Nat) : Int) = p.remainder := Int.toNat_of_nonneg h3.1
      rw [hr]
      simp only [fundedFundingLeg]
      congr 1
      unfold admitted
      cases credit
      · simp only [Bool.false_eq_true, ite_false, Int.min_def]
        repeat' split
        all_goals omega
      · simp only [ite_true]; omega
    · cases h4
  · cases h2

/-- Floor division by `2^64` moves by 0 or 1 when the numerator grows by less than `2^64`. -/
theorem div_step (X : Int) (r : Int) (h0 : 0 ≤ r) (h1 : r < 2 ^ 64) :
    (X + r) / 2 ^ 64 = X / 2 ^ 64 ∨ (X + r) / 2 ^ 64 = X / 2 ^ 64 + 1 := by
  omega

theorem admitted_step (credit : Bool) {a b : Int} (h : a = b ∨ a = b + 1) :
    admitted credit a = admitted credit b ∨ admitted credit a = admitted credit b + 1 := by
  unfold admitted
  cases credit
  · simp only [Bool.false_eq_true, ite_false, Int.min_def]
    repeat' split
    all_goals omega
  · simp only [ite_true]; exact h

theorem clamp_step {x y lo hi : Int} (hlh : lo ≤ hi) (h : y = x ∨ y = x + 1) :
    rustClamp y lo hi = rustClamp x lo hi ∨ rustClamp y lo hi = rustClamp x lo hi + 1 := by
  unfold rustClamp
  repeat' split
  all_goals omega

/-- The carried funding remainder changes a funded close by 0 or 1 atom: with the same price leg,
    bounds and credit rule, the clamped result with the remainder is the one without it, or one
    more. -/
theorem carry_effect (credit : Bool) (P X lo hi : Int) (rem : Int)
    (h0 : 0 ≤ rem) (h1 : rem < 2 ^ 64)
    (hlh : lo ≤ hi) :
    rustClamp (P + admitted credit ((X + rem) / 2 ^ 64)) lo hi =
        rustClamp (P + admitted credit (X / 2 ^ 64)) lo hi ∨
      rustClamp (P + admitted credit ((X + rem) / 2 ^ 64)) lo hi =
        rustClamp (P + admitted credit (X / 2 ^ 64)) lo hi + 1 := by
  have hs := admitted_step credit (div_step X rem h0 h1)
  exact clamp_step hlh (by omega)

/-- `funded_signed_floor` lies in `[-(q + 1), q]`. -/
theorem fsf_range (neg : Bool) (q : Nat) (r : Bool) :
    -((q : Int) + 1) ≤ fundedSignedFloor neg q r ∧ fundedSignedFloor neg q r ≤ q := by
  unfold fundedSignedFloor; cases neg <;> cases r <;> simp <;> omega

/-- An accepted funded net lies within `±2^110` when the prices are `u64` and the funding index
    move fits `2^128` (both indices are `i128`). -/
theorem fundedNet_raw_bound {size : Int} {entry exit : Nat} {chk cur : Int} {alloc : Nat}
    {credit : Bool} {net : Int × Int} (he : entry ≤ 2 ^ 64 - 1) (hx : exit ≤ 2 ^ 64 - 1)
    (hd : (cur - chk).natAbs ≤ 2 ^ 128 - 1)
    (h : fundedNet size entry exit chk cur alloc credit = .ok net) :
    -2 ^ 110 ≤ net.1 ∧ net.1 ≤ 2 ^ 110 := by
  unfold fundedNet at h
  by_cases hb : size.natAbs = 0 ∨ FUNDED_MAX_ENTRY < size.natAbs ∨ entry = 0 ∨ exit = 0
  · rw [if_pos hb] at h; cases h
  rw [if_neg hb] at h
  simp only [Except.ok.injEq] at h
  rw [← h]
  simp only [FUNDED_MAX_ENTRY] at hb
  have hn : size.natAbs ≤ 2 ^ 44 := by omega
  generalize hm : (if entry ≤ exit then exit - entry else entry - exit) = m
  have hm' : m ≤ 2 ^ 64 - 1 := by rw [← hm]; split <;> omega
  generalize (cur - chk).natAbs = d at hd
  have hpm : size.natAbs * m ≤ 2 ^ 44 * (2 ^ 64 - 1) := Nat.mul_le_mul hn hm'
  have hq1 : size.natAbs * m / entry ≤ size.natAbs * m := Nat.div_le_self _ _
  have hd1 : d / 2 ^ 64 ≤ 2 ^ 64 - 1 := by omega
  have hf1 : size.natAbs * (d / 2 ^ 64) ≤ 2 ^ 44 * (2 ^ 64 - 1) := Nat.mul_le_mul hn hd1
  have hlow : size.natAbs * (d % 2 ^ 64) ≤ 2 ^ 44 * (2 ^ 64 - 1) := Nat.mul_le_mul hn (by omega)
  have b1 := fsf_range (decide (size < 0) != decide (exit < entry)) (size.natAbs * m / entry)
    (size.natAbs * m % entry != 0)
  have b2 := fsf_range (decide (0 < size) == decide (chk ≤ cur))
    (size.natAbs * (d / 2 ^ 64) + size.natAbs * (d % 2 ^ 64) / 2 ^ 64)
    (size.natAbs * (d % 2 ^ 64) % 2 ^ 64 != 0)
  generalize fundedSignedFloor (decide (size < 0) != decide (exit < entry))
      (size.natAbs * m / entry)
    (size.natAbs * m % entry != 0) = a at b1 ⊢
  generalize fundedSignedFloor (decide (0 < size) == decide (chk ≤ cur))
    (size.natAbs * (d / 2 ^ 64) + size.natAbs * (d % 2 ^ 64) / 2 ^ 64)
    (size.natAbs * (d % 2 ^ 64) % 2 ^ 64 != 0) = b at b2 ⊢
  generalize size.natAbs * m = pm at hpm hq1 b1
  generalize size.natAbs * (d / 2 ^ 64) = f1 at hf1 b2
  generalize size.natAbs * (d % 2 ^ 64) = lw at hlow b2
  cases credit
  · simp only [Bool.false_eq_true, ite_false, Int.min_def]
    split <;> omega
  · simp only [ite_true]; omega

/-- `funding_pnl_for_signed_size_values` returns a whole-atom funding inside `i64`. -/
theorem fundingPnl_ok_range {size entry current : Int} {carry : Nat} {r : Int × Nat}
    (h : fundingPnl size entry current carry = .ok r) : I64_MIN ≤ r.1 ∧ r.1 ≤ I64_MAX := by
  by_cases hs : size = 0
  · unfold fundingPnl at h; rw [if_pos hs] at h; simp only [Except.ok.injEq] at h
    rw [← h]; simp only [I64_MIN, I64_MAX]; omega
  rw [fundingPnl_closed _ _ _ _ hs] at h
  split at h
  · simp only [Except.ok.injEq] at h; rw [← h]; rename_i hc; exact ⟨hc.2.2.2.2.1, hc.2.2.2.2.2⟩
  · cases h

/-- `price_pnl_for_quote_notional` returns a value inside `i64`. -/
theorem pricePnl_ok_range {ps : Int} {c e x : Nat} {v : Int} (h : pricePnl ps c e x = .ok v) :
    I64_MIN ≤ v ∧ v ≤ I64_MAX := by
  unfold pricePnl at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | (simp only [Except.ok.injEq] at h; subst h; simp only [I64_MIN, I64_MAX] at *; omega)
    | cases h

/-- The two checked `i128` sums of `close_owner_delta` (pnl.rs:105-109 on the funded path,
    :128-130 on the plain path) never refuse: with `u64` prices and `i128` funding indices, the
    function never returns `ArithmeticOverflow`. -/
theorem never_overflow (funded credit : Bool) (p : Pos) (exec : Nat) (cur : Int)
    (he : p.entry ≤ 2 ^ 64 - 1) (hx : exec ≤ 2 ^ 64 - 1)
    (hc : -2 ^ 127 ≤ p.checkpoint ∧ p.checkpoint ≤ 2 ^ 127 - 1)
    (hcur : -2 ^ 127 ≤ cur ∧ cur ≤ 2 ^ 127 - 1) :
    closeOwnerDelta funded credit p exec cur ≠ .error .arithmeticOverflow := by
  have c := consts
  unfold closeOwnerDelta
  cases funded
  · simp only [Bool.false_eq_true, if_false, ite_false]
    cases h1 : pricePnl p.size p.notional p.entry exec with
    | error e => simp [Except.mapError, bind, Except.bind]
    | ok price =>
      have r1 := pricePnl_ok_range h1
      simp only [Except.mapError, bind, Except.bind]
      by_cases hr : 0 ≤ p.remainder ∧ p.remainder ≤ 2 ^ 64 - 1
      · simp only [remainderU64, if_pos hr]
        cases h3 : fundingPnl p.size p.checkpoint cur p.remainder.toNat with
        | error e => simp
        | ok f =>
          have r2 := fundingPnl_ok_range h3
          simp only [ckSum]
          rw [if_pos (by omega)]
          simp
      · have hr' : ¬(0 ≤ p.remainder ∧ p.remainder ≤ 18446744073709551615) := by omega
        simp [remainderU64, hr, hr']
  · simp only [if_true, ite_true]
    cases h1 : fundedNet p.size p.entry exec p.checkpoint cur p.alloc credit with
    | error e => simp [Except.mapError, bind, Except.bind]
    | ok net =>
      have r1 := fundedNet_raw_bound he hx (by omega) h1
      simp only [Except.mapError, bind, Except.bind]
      cases h2 : fundingPnl p.size p.checkpoint cur 0 with
      | error e => simp
      | ok base =>
        have r2 := fundingPnl_ok_range h2
        simp only
        by_cases hr : 0 ≤ p.remainder ∧ p.remainder ≤ 2 ^ 64 - 1
        · simp only [remainderU64, if_pos hr]
          cases h4 : fundingPnl p.size p.checkpoint cur p.remainder.toNat with
          | error e => simp
          | ok carried =>
            have r3 := fundingPnl_ok_range h4
            have ha : ∀ v : Int, I64_MIN ≤ v → v ≤ I64_MAX →
                I64_MIN ≤ admitted credit v ∧ admitted credit v ≤ I64_MAX := by
              intro v h1 h2; unfold admitted; split <;> omega
            have a1 := ha _ r3.1 r3.2
            have a2 := ha _ r2.1 r2.2
            simp only [ckSum]
            rw [if_pos (by omega)]
            simp only
            rw [if_pos (by omega)]
            simp
        · have hr' : ¬(0 ≤ p.remainder ∧ p.remainder ≤ 18446744073709551615) := by omega
          simp [remainderU64, hr, hr']

end RealSpec.PnlCloseM
