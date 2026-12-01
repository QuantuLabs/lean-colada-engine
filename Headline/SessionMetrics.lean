/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.SessionMetrics
public import Interface.Session

/-!
# Headline theorems on the extracted `session` conversions

Headline theorems on the extracted `session` conversions, from `Interface.SessionMetrics`, and
on the confidence and the legitimacy score of an account's metrics, with `Interface.Session`.

Rust source: `session.rs` under `programs/engine/src` at commit 8f7606dd, as
`Interface.SessionMetrics` gives it.

The theorems take the `Refines` statements of `Interface.SessionMetrics` and `Interface.Session` as
hypotheses; the extracted code and the proofs that it satisfies them are kept outside this
repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.SessionMetrics
open Interface.SessionMetrics

variable {m : Model}

/-- `as_i64` never fails: below `2^63` it returns the same value, and from `2^63` on it refuses
    with `InvalidAccountData`. -/
theorem as_i64_exact (h : Refines m) (v : Std.U64) :
    (v.val < 2 ^ 63 → ∃ y, m.as_i64 v = ok (.Ok y) ∧ y.val = (v.val : Int)) ∧
    (2 ^ 63 ≤ v.val → ∃ e, m.as_i64 v = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA) := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · exact Interface.Refines.spec_ok (h.as_i64 v) (ite_eq_left hv)
  · exact Interface.Refines.spec_err (h.as_i64 v) (ite_eq_right (by omega))

/-- The `k`-th value of a list of `i64`, read as an integer, is the `k`-th integer of the list
    of their values. -/
theorem getElem!_val : ∀ (l : List Std.I64) (k : Nat), k < l.length →
    (l[k]!).val = (l.map (·.val))[k]!
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by simp
  | _ :: ys, k + 1, hk => by
    simp only [List.getElem!_cons_succ, List.map_cons]
    exact getElem!_val ys k (by simp at hk; omega)

/-- When `legit_metric_values` returns metrics, they are the account's fields in order, every
    one of them but the worst return is non-negative, and the worst return is the account's
    `i32`. -/
theorem metrics_of_account (h : Refines m) (l : m.Legit) {a : Array Std.I64 8#usize}
    (ha : m.legit_metric_values l = ok (.Ok a)) :
    a.val.map (·.val) = [((m.count l).val : Int), (Interface.leNum (m.basis l).val : Int),
      (Interface.leNum (m.terminal l).val : Int), (Interface.leNum (m.loss l).val : Int),
      (m.worst l).val, ((m.forced l).val : Int), ((m.impaired l).val : Int),
      ((m.flags l).val : Int)] ∧
    ∀ k, k < 8 → k ≠ 4 → 0 ≤ (a.val[k]!).val := by
  have hs := Interface.Refines.ok_spec (h.legit_metric_values l) ha
  unfold metrics at hs
  split at hs
  · have hmap := (Except.ok.inj hs).symm
    refine ⟨hmap, fun k hk h4 => ?_⟩
    have hlen : a.val.length = 8 := a.property
    rw [getElem!_val a.val k (by omega), hmap]
    match k, hk, h4 with
    | 0, _, _ => simp
    | 1, _, _ => simp
    | 2, _, _ => simp
    | 3, _, _ => simp
    | 4, _, h4 => exact absurd rfl h4
    | 5, _, _ => simp
    | 6, _, _ => simp
    | 7, _, _ => simp
    | _ + 8, hk, _ => exact absurd hk (by omega)
  · cases hs

/-- The 64 bits of an `i64` whose value is a natural number `n` read `n` as a natural number. -/
theorem bv_toNat_of_val {y : Std.I64} {n : Nat} (h : y.val = (n : Int)) : y.bv.toNat = n := by
  have hc := BitVec.toInt_eq_toNat_cond y.bv
  have hlt := y.bv.isLt
  have hv : y.val = y.bv.toInt := rfl
  split at hc <;> omega

/-- The confidence and the legitimacy score of an account: when `legit_metric_values` returns
    the metrics `a` of an account, `legit_confidence_bps a` and `legit_score_bps a` both return a
    value, never an error, and that value is the formula of the account's fields (0 under
    review). -/
theorem scores_of_account {s : Interface.Session.Model} (hs : Interface.Session.Refines s)
    (h : Refines m) (l : m.Legit) {a : Array Std.I64 8#usize}
    (ha : m.legit_metric_values l = ok (.Ok a)) :
    (∃ c, s.legit_confidence_bps a = ok (.Ok c) ∧
      c.val = if RealSpec.SessionM.underReview (m.flags l).val then 0
        else RealSpec.SessionM.confidence (m.count l).val (Interface.leNum (m.basis l).val)) ∧
    (∃ c, s.legit_score_bps a = ok (.Ok c) ∧
      c.val = if RealSpec.SessionM.underReview (m.flags l).val then 0
        else if (m.count l).val = 0 ∨ Interface.leNum (m.basis l).val = 0 then 0
        else RealSpec.SessionM.score (Interface.leNum (m.basis l).val)
          (Interface.leNum (m.terminal l).val) (Interface.leNum (m.loss l).val) (m.worst l).val
          (m.forced l).val (m.impaired l).val) := by
  obtain ⟨hmap, -⟩ := metrics_of_account h l ha
  have hlen : a.val.length = 8 := a.property
  have v : ∀ k, k < 8 → (a.val[k]!).val = (a.val.map (·.val))[k]! :=
    fun k hk => getElem!_val a.val k (by omega)
  have v0 : (a.val[0]!).val = ((m.count l).val : Int) := by rw [v 0 (by omega), hmap]; simp
  have v1 : (a.val[1]!).val = (Interface.leNum (m.basis l).val : Int) := by
    rw [v 1 (by omega), hmap]; simp
  have v2 : (a.val[2]!).val = (Interface.leNum (m.terminal l).val : Int) := by
    rw [v 2 (by omega), hmap]; simp
  have v3 : (a.val[3]!).val = (Interface.leNum (m.loss l).val : Int) := by
    rw [v 3 (by omega), hmap]; simp
  have v4 : (a.val[4]!).val = (m.worst l).val := by rw [v 4 (by omega), hmap]; simp
  have v5 : (a.val[5]!).val = ((m.forced l).val : Int) := by rw [v 5 (by omega), hmap]; simp
  have v6 : (a.val[6]!).val = ((m.impaired l).val : Int) := by rw [v 6 (by omega), hmap]; simp
  have v7 : (a.val[7]!).val = ((m.flags l).val : Int) := by rw [v 7 (by omega), hmap]; simp
  have f7 := bv_toNat_of_val v7
  have hc := hs.legit_confidence_bps a
  have hsc := hs.legit_score_bps a
  rw [f7, v0, v1] at hc
  rw [f7, v0, v1, v2, v3, v4, v5, v6] at hsc
  rw [ite_eq_right (show ¬(((m.count l).val : Int) < 0 ∨
      ((Interface.leNum (m.basis l).val : Nat) : Int) < 0)
    by omega)] at hc hsc
  rw [ite_eq_right (show ¬(((Interface.leNum (m.terminal l).val : Nat) : Int) < 0 ∨
      ((Interface.leNum (m.loss l).val : Nat) : Int) < 0 ∨ ((m.forced l).val : Int) < 0 ∨
      ((m.impaired l).val : Int) < 0) by omega)] at hsc
  simp only [Int.toNat_natCast] at hc hsc
  by_cases hr : RealSpec.SessionM.underReview (m.flags l).val = true
  · rw [ite_eq_left hr] at hc hsc
    refine ⟨?_, ?_⟩
    · obtain ⟨c, hx, hcv⟩ := Interface.Refines.spec_ok hc rfl
      exact ⟨c, hx, by rw [hcv, ite_eq_left hr]⟩
    · obtain ⟨c, hx, hcv⟩ := Interface.Refines.spec_ok hsc rfl
      exact ⟨c, hx, by rw [hcv, ite_eq_left hr]⟩
  rw [ite_eq_right hr] at hc hsc
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hx, hcv⟩ := Interface.Refines.spec_ok hc rfl
    exact ⟨c, hx, by rw [hcv, ite_eq_right hr]⟩
  · by_cases hz : (m.count l).val = 0 ∨ Interface.leNum (m.basis l).val = 0
    · rw [ite_eq_left (show ((m.count l).val : Int) = 0 ∨
          ((Interface.leNum (m.basis l).val : Nat) : Int) = 0 by omega)] at hsc
      obtain ⟨c, hx, hcv⟩ := Interface.Refines.spec_ok hsc rfl
      exact ⟨c, hx, by rw [hcv, ite_eq_right hr, ite_eq_left hz]⟩
    · rw [ite_eq_right (show ¬(((m.count l).val : Int) = 0 ∨
          ((Interface.leNum (m.basis l).val : Nat) : Int) = 0) by omega)] at hsc
      obtain ⟨c, hx, hcv⟩ := Interface.Refines.spec_ok hsc rfl
      exact ⟨c, hx, by rw [hcv, ite_eq_right hr, ite_eq_right hz]⟩

end Headline.SessionMetrics
