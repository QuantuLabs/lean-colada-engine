/-
  Refinement: the limb-level secure fill (`Limbs/Secure.lean`) returns exactly what
  `Spec/Secure.lean` returns, value and error variant, for every `u64` matcher price, every
  `u64` oracle price, every `u128` reference and both sides.
-/
import ColadaEngine.Limbs.Secure
import ColadaEngine.Proofs.Secure
import ColadaEngine.Proofs.ConvertRefines

namespace ColadaEngine.Proofs.SecureRefines

open ColadaEngine.Limbs (U256)
open ColadaEngine.Proofs.ConvertRefines

theorem mul_cases (S : U256) (x : UInt64) :
    (S.checkedMulU64 x = .error .u256Overflow ∧ ¬ S.toNat * x.toNat < 2 ^ 256) ∨
    (∃ prod, S.checkedMulU64 x = .ok prod ∧ prod.toNat = S.toNat * x.toNat ∧
      S.toNat * x.toNat < 2 ^ 256) := by
  have h := checkedMulU64_refines S x
  unfold Spec.checkedMulU64 at h
  cases hm : S.checkedMulU64 x with
  | error e =>
    rw [hm] at h
    by_cases hc : S.toNat * x.toNat < 2 ^ 256
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; injection h with h; subst h; exact .inl ⟨rfl, hc⟩
  | ok prod =>
    rw [hm] at h
    by_cases hc : S.toNat * x.toNat < 2 ^ 256
    · rw [ite_eq_left hc] at h; injection h with h; exact .inr ⟨prod, rfl, h, hc⟩
    · rw [ite_eq_right hc] at h; cases h

theorem divCeil_ok (n d : U256) (hd : d.toNat ≠ 0) :
    ∃ q, n.divCeilBounded d = .ok q ∧ q.toNat = ceilDiv n.toNat d.toNat := by
  have h := divCeil n d
  unfold Convert.divCeil at h
  rw [ite_eq_right hd] at h
  cases hm : n.divCeilBounded d with
  | error e => rw [hm] at h; cases h
  | ok q => rw [hm] at h; injection h with h; exact ⟨q, rfl, h⟩

theorem divRem_ok (n d : U256) (hd : d.toNat ≠ 0) :
    ∃ q r, n.divRemBounded d = .ok (q, r) ∧ q.toNat = n.toNat / d.toNat := by
  have h := divRemBounded_refines n d
  unfold Spec.divRemBounded at h
  rw [ite_eq_right hd] at h
  cases hm : n.divRemBounded d with
  | error e => rw [hm] at h; cases h
  | ok qr =>
    rw [hm] at h; injection h with h
    obtain ⟨q, r⟩ := qr
    simp only [Prod.mk.injEq] at h
    exact ⟨q, r, rfl, h.1⟩

theorem tryU64_cases (v : U256) :
    (v.tryU64 = .error .invalidNarrowing ∧ U64_MAX < v.toNat) ∨
    (∃ w, v.tryU64 = .ok w ∧ w.toNat = v.toNat ∧ ¬ U64_MAX < v.toNat) := by
  have h := tryU64 v
  unfold Convert.tryU64 at h
  cases hm : v.tryU64 with
  | error e =>
    rw [hm] at h
    by_cases hc : v.toNat ≤ U64_MAX
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; injection h with h; subst h; exact .inl ⟨rfl, by omega⟩
  | ok w =>
    rw [hm] at h
    by_cases hc : v.toNat ≤ U64_MAX
    · rw [ite_eq_left hc] at h; injection h with h; exact .inr ⟨w, rfl, h, by omega⟩
    · rw [ite_eq_right hc] at h; cases h

theorem max1_toNat (p : UInt64) : (max p 1).toNat = max p.toNat 1 := by
  by_cases h : p ≤ 1
  · have h' : p.toNat ≤ 1 := UInt64.le_iff_toNat_le.mp h
    rw [Nat.max_def, ite_eq_left h']
    show (if p ≤ 1 then (1 : UInt64) else p).toNat = 1
    rw [ite_eq_left h]; rfl
  · have h' : ¬ p.toNat ≤ 1 := fun x => h (UInt64.le_iff_toNat_le.mpr x)
    rw [Nat.max_def, ite_eq_right h']
    show (if p ≤ 1 then (1 : UInt64) else p).toNat = p.toNat
    rw [ite_eq_right h]

theorem cmp_lt (a b : Nat) : (Spec.compare a b == .lt) = decide (a < b) := by
  unfold Spec.compare
  by_cases h1 : a < b
  · rw [ite_eq_left h1]; simp [h1]
  · rw [ite_eq_right h1]
    by_cases h2 : a = b
    · rw [ite_eq_left h2]; simp [h2]
    · rw [ite_eq_right h2]; simp [h1]

theorem one_toNat : (U256.fromU128 Limbs.SECURE_ONE_Q32).toNat = 2 ^ 32 :=
  fromU128_toNat _ (by decide)

theorem sell_tail (X : U256) :
    (do
      let vr ← X.divRemBounded (U256.fromU128 Limbs.SECURE_ONE_Q32)
      let v ← vr.fst.tryU64
      pure (max v 1) : Except MathError UInt64).map UInt64.toNat =
    if U64_MAX < X.toNat / 2 ^ 32 then .error .invalidNarrowing
    else .ok (max (X.toNat / 2 ^ 32) 1) := by
  obtain ⟨v, rr, hv, hvv⟩ := divRem_ok X _ (by rw [one_toNat]; decide)
  rw [one_toNat] at hvv
  rw [hv]
  show (do let w ← v.tryU64; pure (max w 1) : Except MathError UInt64).map UInt64.toNat = _
  rcases tryU64_cases v with ⟨ht, hlt⟩ | ⟨w, ht, hw, hlt⟩
  · rw [ht, ← hvv, ite_eq_left hlt]; rfl
  · rw [ht, ← hvv, ite_eq_right hlt]
    show Except.ok (max w 1).toNat = _
    rw [max1_toNat, hw]

theorem buy_tail (X : U256) :
    (do
      let v ← X.divCeilBounded (U256.fromU128 Limbs.SECURE_ONE_Q32)
      v.tryU64 : Except MathError UInt64).map UInt64.toNat =
    if U64_MAX < ceilDiv X.toNat (2 ^ 32) then .error .invalidNarrowing
    else .ok (ceilDiv X.toNat (2 ^ 32)) := by
  obtain ⟨v, hv, hvv⟩ := divCeil_ok X _ (by rw [one_toNat]; decide)
  rw [one_toNat] at hvv
  rw [hv]
  show v.tryU64.map UInt64.toNat = _
  rcases tryU64_cases v with ⟨ht, hlt⟩ | ⟨w, ht, hw, hlt⟩
  · rw [ht, ← hvv, ite_eq_left hlt]; rfl
  · rw [ht, ← hvv, ite_eq_right hlt, ← hw]; rfl

/-- For every `u64` matcher and oracle price, every `u128` reference and both sides, the limb
`checked_secure_fill` returns the specified fill price, and refuses with the specified error
(`U256Overflow` on the product, `InvalidNarrowing` past `u64`). Its divisions can never refuse:
both divisors (`max(p, 1)` and `2^32`) are nonzero. -/
theorem checkedSecureFill_refines (x p : UInt64) (r : Nat) (hr : r < 2 ^ 128) (buy : Bool) :
    (Limbs.checkedSecureFill x p r buy).map UInt64.toNat =
      Secure.checkedFill x.toNat p.toNat r buy := by
  have hp64 := p.toNat_lt
  have hpq : p.toNat <<< 32 = p.toNat * 2 ^ 32 := Nat.shiftLeft_eq _ _
  unfold Limbs.checkedSecureFill Secure.checkedFill
  simp only [hpq]
  generalize hS : (if buy = true then max (p.toNat * 2 ^ 32) r else min (p.toNat * 2 ^ 32) r) = S
  have hSlt : S < 2 ^ 128 := by
    rw [← hS]; split
    · exact Nat.max_lt.mpr ⟨by omega, hr⟩
    · exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hr
  have hSn : (U256.fromU128 S).toNat = S := fromU128_toNat S hSlt
  generalize U256.fromU128 S = Su at hSn ⊢
  have hpd : (U256.fromU64 (max p 1)).toNat = max p.toNat 1 := by
    rw [fromU64_toNat, max1_toNat]
  have hpd0 : (U256.fromU64 (max p 1)).toNat ≠ 0 := by rw [hpd]; omega
  have hone : (U256.fromU128 Limbs.SECURE_ONE_Q32).toNat = 2 ^ 32 :=
    fromU128_toNat _ (by decide)
  have hone0 : (U256.fromU128 Limbs.SECURE_ONE_Q32).toNat ≠ 0 := by rw [hone]; decide
  rcases mul_cases Su x with ⟨hm, hc⟩ | ⟨prod, hm, hprod, hc⟩
  · have : U256_MAX < S * x.toNat := by unfold U256_MAX; rw [hSn] at hc; omega
    rw [hm, ite_eq_left this]; rfl
  have : ¬ U256_MAX < S * x.toNat := by unfold U256_MAX; rw [hSn] at hc; omega
  rw [hm, ite_eq_right this]
  show Except.map UInt64.toNat (if buy = true then _ else _) = _
  cases buy
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    obtain ⟨q, rr, hq, hqv⟩ := divRem_ok prod _ hpd0
    rw [hq]
    show Except.map UInt64.toNat (do
      let vr ← (if (q.compare Su == Ordering.lt) = true then q else Su).divRemBounded _
      let v ← vr.fst.tryU64
      pure (max v 1)) = _
    rw [hprod, hSn, hpd] at hqv
    have hcmp : (q.compare Su == Ordering.lt) = decide (q.toNat < S) := by
      rw [compare_refines, hSn, cmp_lt]
    rw [hcmp, ← hqv]
    by_cases hlt : q.toNat < S
    · rw [ite_eq_left (decide_eq_true hlt), ite_eq_left hlt]
      exact sell_tail q
    · rw [ite_eq_right (by simp [hlt]), ite_eq_right hlt, ← hSn]
      exact sell_tail Su
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    obtain ⟨q, hq, hqv⟩ := divCeil_ok prod _ hpd0
    rw [hq]
    show Except.map UInt64.toNat (do
      let v ← (if (q.compare Su == Ordering.gt) = true then q else Su).divCeilBounded _
      v.tryU64) = _
    rw [hprod, hSn, hpd] at hqv
    have hcmp : (q.compare Su == Ordering.gt) = decide (q.toNat > S) := by
      rw [compare_refines, hSn, cmp_gt]
    rw [hcmp, ← hqv]
    by_cases hlt : S < q.toNat
    · rw [ite_eq_left (decide_eq_true hlt), ite_eq_left hlt]
      exact buy_tail q
    · rw [ite_eq_right (by simp [hlt]), ite_eq_right hlt, ← hSn]
      exact buy_tail Su

theorem umax_toNat : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = U64_MAX := rfl

theorem buy_sat_tail (X : U256) :
    (Limbs.unwrapOr ((X.divCeilBounded (U256.fromU128 Limbs.SECURE_ONE_Q32)).bind
      U256.tryU64) 0xFFFFFFFFFFFFFFFF).toNat =
    if U64_MAX < ceilDiv X.toNat (2 ^ 32) then U64_MAX else ceilDiv X.toNat (2 ^ 32) := by
  obtain ⟨v, hv, hvv⟩ := divCeil_ok X _ (by rw [one_toNat]; decide)
  rw [one_toNat] at hvv
  rw [hv]
  show (Limbs.unwrapOr v.tryU64 0xFFFFFFFFFFFFFFFF).toNat = _
  rcases tryU64_cases v with ⟨ht, hlt⟩ | ⟨w, ht, hw, hlt⟩
  · rw [ht, ← hvv, ite_eq_left hlt]; rfl
  · rw [ht, ← hvv, ite_eq_right hlt, ← hw]; rfl

theorem sell_sat_tail (X : U256) :
    (max (Limbs.unwrapOr (match X.divRemBounded (U256.fromU128 Limbs.SECURE_ONE_Q32) with
        | .ok (q, _) => q.tryU64
        | .error _ => .ok 1) 0xFFFFFFFFFFFFFFFF) 1).toNat =
    max (if U64_MAX < X.toNat / 2 ^ 32 then U64_MAX else X.toNat / 2 ^ 32) 1 := by
  obtain ⟨v, rr, hv, hvv⟩ := divRem_ok X _ (by rw [one_toNat]; decide)
  rw [one_toNat] at hvv
  rw [hv, max1_toNat]
  show max (Limbs.unwrapOr v.tryU64 0xFFFFFFFFFFFFFFFF).toNat 1 = _
  rcases tryU64_cases v with ⟨ht, hlt⟩ | ⟨w, ht, hw, hlt⟩
  · rw [ht, ← hvv, ite_eq_left hlt]; rfl
  · rw [ht, ← hvv, ite_eq_right hlt, ← hw]; rfl

/-- For every input of the Rust types, the limb `secure_fill` returns the specified saturated
fill price: its `unwrap_or` and `map_or` fallbacks on the divisions are dead code, so the only
saturations are the product overflow and the `u64` narrowing. -/
theorem secureFill_refines (x p : UInt64) (r : Nat) (hr : r < 2 ^ 128) (buy : Bool) :
    (Limbs.secureFill x p r buy).toNat = Secure.fill x.toNat p.toNat r buy := by
  have hp64 := p.toNat_lt
  have hpq : p.toNat <<< 32 = p.toNat * 2 ^ 32 := Nat.shiftLeft_eq _ _
  unfold Limbs.secureFill Secure.fill
  simp only [hpq]
  generalize hS : (if buy = true then max (p.toNat * 2 ^ 32) r else min (p.toNat * 2 ^ 32) r) = S
  have hSlt : S < 2 ^ 128 := by
    rw [← hS]; split
    · exact Nat.max_lt.mpr ⟨by omega, hr⟩
    · exact Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hr
  have hSn : (U256.fromU128 S).toNat = S := fromU128_toNat S hSlt
  generalize U256.fromU128 S = Su at hSn ⊢
  have hpd : (U256.fromU64 (max p 1)).toNat = max p.toNat 1 := by
    rw [fromU64_toNat, max1_toNat]
  have hpd0 : (U256.fromU64 (max p 1)).toNat ≠ 0 := by rw [hpd]; omega
  rcases mul_cases Su x with ⟨hm, hc⟩ | ⟨prod, hm, hprod, hc⟩
  · have : U256_MAX < S * x.toNat := by unfold U256_MAX; rw [hSn] at hc; omega
    rw [hm, ite_eq_left this]
    cases buy <;> rfl
  have : ¬ U256_MAX < S * x.toNat := by unfold U256_MAX; rw [hSn] at hc; omega
  rw [hm, ite_eq_right this]
  show UInt64.toNat (if buy = true then _ else _) = _
  cases buy
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    obtain ⟨q, rr, hq, hqv⟩ := divRem_ok prod _ hpd0
    rw [hq]
    show (max (Limbs.unwrapOr (match (if (q.compare Su == Ordering.lt) = true then q else Su
        ).divRemBounded _ with
        | .ok (q, _) => q.tryU64
        | .error _ => .ok 1) 0xFFFFFFFFFFFFFFFF) 1).toNat = _
    rw [hprod, hSn, hpd] at hqv
    have hcmp : (q.compare Su == Ordering.lt) = decide (q.toNat < S) := by
      rw [compare_refines, hSn, cmp_lt]
    rw [hcmp, ← hqv]
    by_cases hlt : q.toNat < S
    · rw [ite_eq_left (decide_eq_true hlt), ite_eq_left hlt]
      exact sell_sat_tail q
    · rw [ite_eq_right (by simp [hlt]), ite_eq_right hlt, ← hSn]
      exact sell_sat_tail Su
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    obtain ⟨q, hq, hqv⟩ := divCeil_ok prod _ hpd0
    rw [hq]
    show (Limbs.unwrapOr (((if (q.compare Su == Ordering.gt) = true then q else Su).divCeilBounded
      _).bind U256.tryU64) 0xFFFFFFFFFFFFFFFF).toNat = _
    rw [hprod, hSn, hpd] at hqv
    have hcmp : (q.compare Su == Ordering.gt) = decide (q.toNat > S) := by
      rw [compare_refines, hSn, cmp_gt]
    rw [hcmp, ← hqv]
    by_cases hlt : S < q.toNat
    · rw [ite_eq_left (decide_eq_true hlt), ite_eq_left hlt]
      exact buy_sat_tail q
    · rw [ite_eq_right (by simp [hlt]), ite_eq_right hlt, ← hSn]
      exact buy_sat_tail Su

/-- The saturating limb fill never disagrees with the checked one when the checked one
succeeds: a trader gets the same price from either entry point. -/
theorem limb_fill_eq_checked {x p : UInt64} {r : Nat} {buy : Bool} {v : UInt64}
    (hr : r < 2 ^ 128) (h : Limbs.checkedSecureFill x p r buy = .ok v) :
    Limbs.secureFill x p r buy = v :=
  UInt64.toNat_inj.mp ((secureFill_refines x p r hr buy).trans
    (Secure.fill_eq_checked _ _ _ _ _ (ok_of_ref (checkedSecureFill_refines x p r hr buy) h)))

end ColadaEngine.Proofs.SecureRefines
