/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.SessionArith

/-!
# Headline theorems on the extracted session arithmetic of `session.rs`

Headline theorems on the extracted session arithmetic of `session.rs`, from
`Interface.SessionArith` and the specifications of `Spec/SessionArithM.lean` and
`Spec/SessionM.lean`.

The theorems take the `Refines` statements of `Interface.SessionArith` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.SessionArith
open Interface.SessionArith RealSpec.SessionArithM

variable {m : Model}

/-- A net return is between −10,000 and 20,000 basis points; it is at most 0 for a loss and at
    least 0 for a gain. -/
theorem net_return_bounds (h : Refines m) {basis : Std.U128} {p : Std.I128} {r : Std.I32}
    (hx : m.net_return_bps basis p = ok (.Ok r)) :
    -10000 ≤ r.val ∧ r.val ≤ 20000 ∧ (p.val < 0 → r.val ≤ 0) ∧ (0 ≤ p.val → 0 ≤ r.val) := by
  have hs := (h.net_return_bps basis p).ok_spec hx
  split at hs
  · have hr : (0 : Int) = r.val := Except.ok.inj hs
    exact ⟨by omega, by omega, fun _ => by omega, fun _ => by omega⟩
  · split at hs
    · cases hs
    · have hr : netReturnBps basis.val p.val = r.val := Except.ok.inj hs
      rw [← hr]
      exact ⟨netReturnBps_ge _ _, netReturnBps_le _ _, fun hn => netReturnBps_nonpos_of_loss _ hn,
        fun hn => netReturnBps_nonneg_of_gain _ hn⟩

set_option linter.deprecated false in
/-- For a non-zero basis, the size of a net return `r` is the size of the result `p` over the
    basis, in basis points, rounded toward zero: `|r| · basis ≤ |p| · 10000`, and, below the cap
    (10,000 for a loss, 20,000 for a gain), `|p| · 10000 < (|r| + 1) · basis`. -/
theorem net_return_floor (h : Refines m) {basis : Std.U128} {p : Std.I128} {r : Std.I32}
    (hb : basis.val ≠ 0) (hx : m.net_return_bps basis p = ok (.Ok r)) :
    r.val.natAbs * basis.val ≤ p.val.natAbs * 10000 ∧
      (r.val.natAbs < (if p.val < 0 then 10000 else 20000) →
        p.val.natAbs * 10000 < (r.val.natAbs + 1) * basis.val) := by
  have hs := (h.net_return_bps basis p).ok_spec hx
  rw [if_neg hb] at hs
  split at hs
  · cases hs
  · have hr : netReturnBps basis.val p.val = r.val := Except.ok.inj hs
    have hpos : 0 < basis.val := Nat.pos_of_ne_zero hb
    have hq1 : p.val.natAbs * 10000 / basis.val * basis.val ≤ p.val.natAbs * 10000 :=
      Nat.div_mul_le_self _ _
    have hq2 : p.val.natAbs * 10000 < p.val.natAbs * 10000 / basis.val * basis.val + basis.val :=
      Nat.lt_div_mul_add hpos
    unfold netReturnBps at hr
    rw [if_neg hb] at hr
    generalize p.val.natAbs * 10000 / basis.val = q at hq1 hq2 hr
    have hn : r.val.natAbs = min q (if p.val < 0 then 10000 else 20000) := by
      by_cases hp : p.val < 0
      · simp only [hp, if_true] at hr ⊢
        rw [← hr, Int.natAbs_neg, Int.natAbs_natCast]
      · simp only [hp, if_false] at hr ⊢
        rw [← hr, Int.natAbs_natCast]
    generalize (if p.val < 0 then 10000 else 20000 : Nat) = c at hn ⊢
    rw [hn]
    refine ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) hq1, fun hlt => ?_⟩
    have hqc : min q c = q := by
      rcases Nat.le_total q c with hle | hle
      · exact Nat.min_eq_left hle
      · rw [Nat.min_eq_right hle] at hlt; exact absurd hlt (Nat.lt_irrefl c)
    rw [hqc, Nat.add_mul, Nat.one_mul]
    exact hq2

set_option linter.deprecated false in
/-- After a loss `p` above `i128::MIN`, the terminal value answers `max(basis + p, 0)`, at most the
    basis. -/
theorem terminal_loss (h : Refines m) (basis : Std.U128) {p : Std.I128} (hp : p.val < 0)
    (hmin : p.val ≠ -2 ^ 127) :
    ∃ v, m.effective_terminal_value basis p = ok (.Ok v) ∧
      (v.val : Int) = max ((basis.val : Int) + p.val) 0 ∧ v.val ≤ basis.val := by
  obtain ⟨r, hr, hs⟩ := h.effective_terminal_value basis p
  rw [if_neg (show ¬ 0 ≤ p.val by omega), if_neg hmin] at hs
  cases r with
  | Err e => cases hs
  | Ok v =>
    have hv : v.val = effTerminal basis.val p.val := Except.ok.inj hs
    refine ⟨v, hr, ?_, ?_⟩
    · rw [hv]; unfold effTerminal; exact Int.toNat_eq_max _
    · rw [hv]; exact effTerminal_le_of_loss _ (Int.le_of_lt hp)

/-- A session is long-lived exactly when it spans more than 1,512,000 slots or more than 604,800
    seconds (7 days). -/
theorem long_lived_iff (h : Refines m) (s : Std.U64) (u : Std.I64) :
    m.duration_is_long_lived s u = ok true ↔ (1512000 < s.val ∨ 604800 < u.val) := by
  rw [h.duration_is_long_lived s u]
  unfold longLived
  constructor
  · intro hx; exact of_decide_eq_true (Result.ok_injective hx)
  · intro hp; rw [decide_eq_true hp]

/-- The legitimacy status code never fails; it is `statusCode` of the flags and the resolved
    cycle count, so one of 0, 2, 3, 4 and 5. -/
theorem status_code (h : Refines m) (l : m.Legit) :
    ∃ c, m.legit_status_code l = ok (.Ok c) ∧
      c.val = RealSpec.SessionM.statusCode (m.flags l).val (m.count l).val ∧
      (c.val = 0 ∨ c.val = 2 ∨ c.val = 3 ∨ c.val = 4 ∨ c.val = 5) := by
  obtain ⟨r, hr, hs⟩ := h.legit_status_code l
  cases r with
  | Err e => cases hs
  | Ok c =>
    have hc : c.val = RealSpec.SessionM.statusCode (m.flags l).val (m.count l).val :=
      Except.ok.inj hs
    refine ⟨c, hr, hc, ?_⟩
    rw [hc]
    unfold RealSpec.SessionM.statusCode
    split <;> (try split) <;> (try split) <;> (try split) <;> omega

end Headline.SessionArith
