/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Incentive

/-!
# Headline theorems on the extracted forced-close and terminal incentives

Headline theorems on the extracted forced-close and terminal incentives, from
`Interface.Incentive` and the specification of `Spec/Incentive.lean`.

Rust source: `accounting/liquidation.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.Incentive` gives it.

The theorems take the `Refines` statements of `Interface.Incentive` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Incentive
open Interface.Incentive RealSpec.Incentive

variable {m : Model}

/-- An `Except` whose `mapError` is `.ok w` is `.ok w`. -/
theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {w : α}
    (h : x.mapError f = .ok w) : x = .ok w := by
  cases x with
  | error e => cases h
  | ok v => cases h; rfl

/-- A successful liquidation moves the reward from the bucket's free atoms to the margin's payable
    claims: their sum is unchanged. The reward is 5 % of the released atoms rounded down, at most
    the cap; the status is `Liquidated`; no other field of the plan changes. -/
theorem liquidation_conserves (h : Refines m) {p : m.PL} {cap : Std.U64} {k : m.PL}
    (hx : m.apply_forced_close_incentive_vnext p (m.liquidation cap) = ok (.Ok k)) :
    (m.free k).val + (m.claims k).val = (m.free p).val + (m.claims p).val ∧
    (m.reward k).val = liqReward (m.released p).val cap.val ∧ (m.reward k).val ≤ cap.val ∧
    (m.reward k).val * 10000 ≤ (m.released p).val * 500 ∧ m.liquidated k = true ∧
    k = m.setL p (m.free k) (m.claims k) (m.reward k) := by
  have hs := mapError_ok ((h.forced_liquidation p cap).ok_spec hx)
  obtain ⟨hr, -, -, hsum, -⟩ := liquidate_ok hs
  obtain ⟨hcap, hfl, -⟩ := liqReward_bounds (m.released p).val cap.val
  obtain ⟨hw, hl⟩ := h.forced_liquidation_writes p cap k hx
  rw [← hr] at hcap hfl
  exact ⟨hsum, hr, hcap, hfl, hl, hw⟩

/-- The liquidation incentive answers `Ok` exactly when the bucket's free atoms cover the reward
    and the claims plus the reward fit in 64 bits; otherwise `Underflow` (13) when the free atoms
    are short, else `Overflow` (12). -/
theorem liquidation_cases (h : Refines m) (p : m.PL) (cap : Std.U64) :
    ((m.free p).val < liqReward (m.released p).val cap.val ∧
      ∃ e, m.apply_forced_close_incentive_vnext p (m.liquidation cap) = ok (.Err e) ∧
        m.code e = 13) ∨
    (liqReward (m.released p).val cap.val ≤ (m.free p).val ∧
      U64_MAX < (m.claims p).val + liqReward (m.released p).val cap.val ∧
      ∃ e, m.apply_forced_close_incentive_vnext p (m.liquidation cap) = ok (.Err e) ∧
        m.code e = 12) ∨
    (liqReward (m.released p).val cap.val ≤ (m.free p).val ∧
      (m.claims p).val + liqReward (m.released p).val cap.val ≤ U64_MAX ∧
      ∃ k, m.apply_forced_close_incentive_vnext p (m.liquidation cap) = ok (.Ok k)) := by
  rcases liquidate_cases (m.released p).val cap.val (m.free p).val (m.claims p).val with
    ⟨h1, he⟩ | ⟨h1, h2, he⟩ | ⟨h1, h2, he⟩
  · refine Or.inl ⟨h1, (h.forced_liquidation p cap).spec_err (c := 13) ?_⟩
    rw [he]; rfl
  · refine Or.inr (Or.inl ⟨h1, h2, (h.forced_liquidation p cap).spec_err (c := 12) ?_⟩)
    rw [he]; rfl
  · have hs : (liquidate (m.released p).val cap.val (m.free p).val (m.claims p).val).mapError
        incCode = .ok ((m.free p).val - liqReward (m.released p).val cap.val,
          (m.claims p).val + liqReward (m.released p).val cap.val,
          liqReward (m.released p).val cap.val) := by
      rw [he]; rfl
    obtain ⟨k, hk, -⟩ := (h.forced_liquidation p cap).spec_ok hs
    exact Or.inr (Or.inr ⟨h1, h2, k, hk⟩)

/-- A successful protective settlement takes the same reward, 10 % of the fee claim rounded down,
    from the fee claim and from the fee ring's next issued cell; no other field of the plan
    changes. -/
theorem protective_takes (h : Refines m) {p : m.PL} {k : m.PL}
    (hx : m.apply_forced_close_incentive_vnext p m.protective = ok (.Ok k)) :
    (m.fee k).val + (m.reward k).val = (m.fee p).val ∧
    (m.cell k).val + (m.reward k).val = (m.cell p).val ∧
    (m.reward k).val * 10000 ≤ (m.fee p).val * 1000 ∧
    (m.fee p).val * 1000 < ((m.reward k).val + 1) * 10000 ∧
    k = m.setP p (m.fee k) (m.cell k) (m.reward k) := by
  have hs := mapError_ok ((h.forced_protective p).ok_spec hx)
  obtain ⟨hr, hf, hc⟩ := protect_ok hs
  obtain ⟨h1, h2, -⟩ := protReward_bounds (m.fee p).val
  rw [← hr] at h1 h2
  exact ⟨hf, hc, h1, h2, h.forced_protective_writes p k hx⟩

/-- A successful terminal liquidation moves the reward from the free atoms to the payable claims
    (their sum is unchanged); the reward is 5 % of the released atoms rounded down, at most the
    cap; the reward revision rises by one; no other field of the plan changes. -/
theorem terminal_liquidation_conserves (h : Refines m) {p : m.TC} {cap : Std.U64} {k : m.TC}
    (hx : m.apply_terminal_liquidation_incentive_vnext p cap = ok (.Ok k)) :
    (m.tFree k).val + (m.tClaims k).val = (m.tFree p).val + (m.tClaims p).val ∧
    (m.tReward k).val = liqReward (m.tReleased p).val cap.val ∧ (m.tReward k).val ≤ cap.val ∧
    (m.tRev k).val = (m.tRev p).val + 1 ∧
    k = m.setT p (m.tFree k) (m.tClaims k) (m.tRev k) (m.tReward k) := by
  have hs := mapError_ok ((h.terminal_liquidation p cap).ok_spec hx)
  obtain ⟨hl, hv, -⟩ := terminalLiquidate_ok hs
  obtain ⟨hr, -, -, hsum, -⟩ := liquidate_ok hl
  have hcap := (liqReward_bounds (m.tReleased p).val cap.val).1
  rw [← hr] at hcap
  exact ⟨hsum, hr, hcap, hv, h.terminal_liquidation_writes p cap k hx⟩

/-- A successful terminal settlement takes the same reward, 10 % of the fee claim rounded down,
    from the fee claim and from the fee ring's next issued cell; no other field of the plan
    changes. -/
theorem terminal_settlement_takes (h : Refines m) {p : m.TF} {k : m.TF}
    (hx : m.apply_terminal_settlement_incentive_vnext p = ok (.Ok k)) :
    (m.fFee k).val + (m.fReward k).val = (m.fFee p).val ∧
    (m.fCell k).val + (m.fReward k).val = (m.fCell p).val ∧
    (m.fReward k).val * 10000 ≤ (m.fFee p).val * 1000 ∧
    (m.fFee p).val * 1000 < ((m.fReward k).val + 1) * 10000 ∧
    k = m.setF p (m.fFee k) (m.fCell k) (m.fReward k) := by
  have hs := mapError_ok ((h.terminal_settlement p).ok_spec hx)
  obtain ⟨hr, hf, hc⟩ := protect_ok hs
  obtain ⟨h1, h2, -⟩ := protReward_bounds (m.fFee p).val
  rw [← hr] at h1 h2
  exact ⟨hf, hc, h1, h2, h.terminal_settlement_writes p k hx⟩

/-- A successful surplus route keeps the plan's backing plus payable claims; the surplus is what
    leaves the backing; when no terminal total is left, no backing is left: it is all payable
    claims. No other field of the plan changes. -/
theorem surplus_conserves (h : Refines m) {p k : m.TF} {s : Std.U64}
    (hx : m.route_closed_terminal_surplus_vnext p = ok (.Ok (k, s))) :
    (m.fBacking k).val + (m.fClaims k).val = (m.fBacking p).val + (m.fClaims p).val ∧
    s.val + (m.fBacking k).val = (m.fBacking p).val ∧
    ((m.fTotal p).val = 0 → (m.fBacking k).val = 0) ∧
    k = m.setS p (m.fBacking k) (m.fClaims k) := by
  have hs := mapError_ok ((h.route_surplus p).ok_spec hx)
  obtain ⟨h1, h2, h3⟩ := routeSurplus_ok hs
  exact ⟨h1, h2, h3, h.route_surplus_writes p k s hx⟩

/-- A refused surplus route answers `Overflow` (12); it moves the backing (no terminal total
    left, a backing) and the claims plus the backing pass `2^64 − 1`. -/
theorem surplus_refused (h : Refines m) {p : m.TF} {e : m.E}
    (hx : m.route_closed_terminal_surplus_vnext p = ok (.Err e)) :
    m.code e = 12 ∧ (m.fTotal p).val = 0 ∧ (m.fBacking p).val ≠ 0 ∧
      U64_MAX < (m.fClaims p).val + (m.fBacking p).val := by
  have hs := (h.route_surplus p).err_spec hx
  cases hq : routeSurplus (m.fTotal p).val (m.fBacking p).val (m.fClaims p).val with
  | ok v => rw [hq] at hs; cases hs
  | error e' =>
    rw [hq] at hs
    obtain ⟨h1, h2, h3, h4⟩ := routeSurplus_error hq
    subst h4
    exact ⟨(Except.error.inj hs).symm, h1, h2, h3⟩

end Headline.Incentive
