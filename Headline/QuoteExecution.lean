/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.QuoteExecution
public import Props.QuotePropsM

/-!
# Headline theorems on the other extracted quote functions

Headline theorems on the other extracted quote functions, from `Interface.QuoteExecution` and the
specifications of `Spec/QuoteAdmitM.lean`, `Spec/QuoteModesM.lean`, `Spec/QuoteCloseM.lean`,
`Spec/QuoteResizeM.lean` and `Spec/QuoteM.lean`.

Rust source: `quote/execution.rs`, `quote/premium.rs` and `quote/spread.rs` under
`programs/engine/src` at commit 006d4f53, as `Interface.QuoteExecution` gives it.

The theorems take the `Refines` statements of `Interface.QuoteExecution` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.QuoteExecution
open Interface.QuoteExecution RealSpec.QuoteAdmitM RealSpec.QuoteModesM RealSpec.QuoteCloseM
  RealSpec.QuoteResizeM

variable {m : Model}

theorem isOpen_iff (x : Mode) : isOpen x = true ↔ x = .open_ := by
  cases x <;> first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

theorem isCloseFull_iff (x : Mode) : isCloseFull x = true ↔ x = .closeFull := by
  cases x <;> first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- Two integers of the same magnitude and of different signs are opposite. -/
theorem neg_of_natAbs {a b : Int} (hs : ¬(0 < a ↔ 0 < b)) (hn : b.natAbs = a.natAbs) :
    b = -a := by
  rcases Int.natAbs_eq_natAbs_iff.mp hn with h | h
  · subst h; exact absurd Iff.rfl hs
  · exact h

set_option linter.deprecated false in
/-- A refusal on a condition that does not hold leaves the rest of the chain. -/
theorem strip {α : Type} {c : Prop} [Decidable c] {e : Nat} {x : Except Nat α} {v : α}
    (h : (if c then .error e else x) = .ok v) : ¬c ∧ x = .ok v := by
  by_cases hc : c
  · rw [if_pos hc] at h; cases h
  · rw [if_neg hc] at h; exact ⟨hc, h⟩

set_option linter.deprecated false in
/-- In the specification, a resize that answers `CloseFull` is asked as a full close (not as an
    open) on a position of status 2 and of non-zero size, for the opposite delta. -/
theorem positionResize_closeFull {o c : Bool} {p : Pos} {d : Int}
    (h : positionResize o c p d = .ok .closeFull) :
    o = false ∧ c = true ∧ p.status = 2 ∧ p.size ≠ 0 ∧ d = -p.size := by
  unfold positionResize at h
  obtain ⟨_, h⟩ := strip h
  obtain ⟨_, h⟩ := strip h
  by_cases ho : o = true ∧ p.status = 1
  · rw [if_pos ho] at h
    obtain ⟨_, h⟩ := strip h
    obtain ⟨_, h⟩ := strip h
    obtain ⟨_, h⟩ := strip h
    obtain ⟨_, h⟩ := strip h
    obtain ⟨_, h⟩ := strip h
    obtain ⟨_, h⟩ := strip h
    obtain ⟨_, h⟩ := strip h
    obtain ⟨_, h⟩ := strip h
    obtain ⟨_, h⟩ := strip h
    cases h
  · rw [if_neg ho] at h
    unfold resizeExisting at h
    obtain ⟨hs2, h⟩ := strip h
    obtain ⟨hs0, h⟩ := strip h
    obtain ⟨_, h⟩ := strip h
    obtain ⟨_, h⟩ := strip h
    obtain ⟨_, h⟩ := strip h
    obtain ⟨_, h⟩ := strip h
    by_cases hf : fundingRemainderCanonical p.size p.fundingRemainder = true
    · rw [if_pos hf] at h
      obtain ⟨_, h⟩ := strip h
      obtain ⟨_, h⟩ := strip h
      obtain ⟨_, h⟩ := strip h
      by_cases hop : o = true
      · rw [if_pos hop] at h
        by_cases hsd : (0 < p.size ↔ 0 < d)
        · rw [if_pos hsd] at h; cases h
        · rw [if_neg hsd] at h; cases h
      · rw [if_neg hop] at h
        by_cases hcl : c = true
        · rw [if_pos hcl] at h
          obtain ⟨hside, h⟩ := strip h
          obtain ⟨_, h⟩ := strip h
          by_cases heq : d.natAbs = p.size.natAbs
          · exact ⟨by simpa using hop, hcl, by omega, hs0, neg_of_natAbs hside heq⟩
          · rw [if_neg heq] at h; cases h
        · rw [if_neg hcl] at h; cases h
    · rw [if_neg hf] at h; cases h

/-- Two modes with the same `(action, mode)` bytes are the same mode. -/
theorem wire_codes_distinct (h : Refines m) {a b : m.VMode} {x y : Std.U8}
    (ha : m.action a = ok x) (hb : m.action b = ok x) (ma : m.mode a = ok y)
    (mb : m.mode b = ok y) : a = b := by
  obtain ⟨xa, hxa, vxa⟩ := h.action a
  obtain ⟨xb, hxb, vxb⟩ := h.action b
  obtain ⟨ya, hya, vya⟩ := h.mode a
  obtain ⟨yb, hyb, vyb⟩ := h.mode b
  rw [ha] at hxa; rw [hb] at hxb; rw [ma] at hya; rw [mb] at hyb
  obtain rfl := Result.ok_injective hxa
  obtain rfl := Result.ok_injective hxb
  obtain rfl := Result.ok_injective hya
  obtain rfl := Result.ok_injective hyb
  apply h.spec_mode_injective
  apply actionMode_injective
  exact Prod.ext (vxa.symm.trans vxb) (vya.symm.trans vyb)

/-- An admitted lifecycle is on a market and a runtime of status 1, and is either an `Open` on a
    parent in lifecycle mode 0 or a `CloseFull` on a parent in mode at most 2. -/
theorem lifecycle_admitted (h : Refines m) {x : m.VMode} {ms rs pl : Std.U8}
    (hx : m.position_lifecycle_admissible x ms rs pl = ok true) :
    ms.val = 1 ∧ rs.val = 1 ∧
      ((m.spec_mode x = .open_ ∧ pl.val = 0) ∨ (m.spec_mode x = .closeFull ∧ pl.val ≤ 2)) := by
  rw [h.position_lifecycle_admissible] at hx
  have hv := Result.ok_injective hx
  simp only [lifecycleAdmissible, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    isOpen_iff, isCloseFull_iff] at hv
  exact hv

/-- An admitted `Open` has a magnitude between the minimum and both the maximum and the cap. -/
theorem notional_open (h : Refines m) {x : m.VMode} {mag lo hi cap : Std.U64}
    (hm : m.spec_mode x = .open_)
    (hx : m.position_notional_admissible x mag lo hi cap = ok true) :
    lo.val ≤ mag.val ∧ mag.val ≤ hi.val ∧ mag.val ≤ cap.val := by
  rw [h.position_notional_admissible, hm] at hx
  exact notionalAdmissible_open (Result.ok_injective hx)

/-- A cached close revision whose result revisions differ from the observed ones does not pass. -/
theorem cached_close_result (h : Refines m) {r o q : Std.Array Std.U64 3#usize} {pn cn : Bool}
    (hx : m.cached_close_revision_contract r o q pn cn = ok true) : tri r = tri o := by
  rw [h.cached_close_revision_contract] at hx
  have hv := Result.ok_injective hx
  simp only [cachedCloseRevision, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1

/-- A resize answered `CloseFull` is asked in mode `CloseFull`, on a position of status 2 and of
    non-zero size, for a delta of the opposite sign and the same magnitude. -/
theorem resize_close_full (h : Refines m) {p : m.Position} {d : Std.I64} {x : m.VMode} {r : m.PR}
    (hx : m.position_resize p d x = ok (.Ok r)) (hr : m.spec_resize r = .closeFull) :
    m.spec_mode x = .closeFull ∧ (m.status p).val = 2 ∧ (m.signed_size_quote_e6 p).val ≠ 0 ∧
      d.val = -(m.signed_size_quote_e6 p).val := by
  have hs := (h.position_resize p d x).ok_spec hx
  rw [hr] at hs
  obtain ⟨_, hc, h2, h0, hd⟩ := positionResize_closeFull hs
  exact ⟨(isCloseFull_iff _).mp hc, h2, h0, hd⟩

/-- The smoothed premium always returns, and lies between the previous premium and the target. -/
theorem smoothed_premium_between (h : Refines m) (prev target : Std.I64) :
    ∃ n, m.smoothed_oracle_premium_q32 prev target = ok (.Ok n) ∧
      (prev.val ≤ target.val → prev.val ≤ n.val ∧ n.val ≤ target.val) ∧
      (target.val ≤ prev.val → target.val ≤ n.val ∧ n.val ≤ prev.val) := by
  obtain ⟨r, hx, hr⟩ := h.smoothed_oracle_premium_q32 prev target
  cases r with
  | Err e => cases hr
  | Ok n =>
    refine ⟨n, hx, fun hle => ?_, fun hle => ?_⟩
    · obtain ⟨k, hk, h1, h2⟩ := RealSpec.QuoteM.smoothedPremium_up hle
      have : n.val = k := Except.ok.inj (hr.trans hk)
      omega
    · obtain ⟨k, hk, h1, h2⟩ := RealSpec.QuoteM.smoothedPremium_down hle
      have : n.val = k := Except.ok.inj (hr.trans hk)
      omega

set_option linter.deprecated false in
/-- `q32_from_signed_bps` rounds toward zero: an answer `q` has
    `|q| · 10⁴ ≤ |bps| · 2³² < (|q| + 1) · 10⁴`. -/
theorem q32_toward_zero (h : Refines m) {b q : Std.I64}
    (hx : m.q32_from_signed_bps b = ok (.Ok q)) :
    q.val.natAbs * 10000 ≤ b.val.natAbs * 2 ^ 32 ∧
      b.val.natAbs * 2 ^ 32 < (q.val.natAbs + 1) * 10000 := by
  have hs : (if -2 ^ 63 ≤ (b.val * 2 ^ 32).tdiv 10000 ∧ (b.val * 2 ^ 32).tdiv 10000 < 2 ^ 63
      then Except.ok ((b.val * 2 ^ 32).tdiv 10000) else Except.error RealSpec.QuoteM.OVERFLOW) =
      (Except.ok q.val : Except Nat Int) := (h.q32_from_signed_bps b).ok_spec hx
  by_cases hc : -2 ^ 63 ≤ (b.val * 2 ^ 32).tdiv 10000 ∧ (b.val * 2 ^ 32).tdiv 10000 < 2 ^ 63
  · rw [if_pos hc] at hs
    have hq : (b.val * 2 ^ 32).tdiv 10000 = q.val := Except.ok.inj hs
    have ha : q.val.natAbs = b.val.natAbs * 2 ^ 32 / 10000 := by
      rw [← hq, Int.natAbs_tdiv, Int.natAbs_mul, Int.natAbs_pow]; rfl
    rw [ha]
    refine ⟨Nat.div_mul_le_self _ _, ?_⟩
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.lt_div_mul_add (by decide)
  · rw [if_neg hc] at hs
    cases hs

/-- The default cap of the total spread is at most 5000 bps and at most twice the base spread. -/
theorem default_max_spread_le (h : Refines m) (b : Std.U16) :
    ∃ z, m.default_max_total_spread_bps b = ok z ∧ z.val ≤ 5000 ∧ z.val ≤ 2 * b.val := by
  obtain ⟨z, hz, hv⟩ := h.default_max_total_spread_bps b
  refine ⟨z, hz, ?_⟩
  rw [hv]
  exact ⟨Nat.min_le_right _ _, Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)⟩

end Headline.QuoteExecution
