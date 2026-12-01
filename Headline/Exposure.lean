/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Exposure

/-!
# Headline theorems on the extracted open-interest functions and funded readers

Headline theorems on the extracted open-interest functions and funded readers, from
`Interface.Exposure` and the specifications of `Spec/ExposureM.lean` and
`Spec/ExposureRiskM.lean`.

Rust source: `exposure.rs` and `state/feed_oi.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.Exposure` gives it.

The theorems take the `Refines` statements of `Interface.Exposure` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Exposure
open Interface.Exposure RealSpec.ExposureM RealSpec.ExposureRiskM

variable {m : Model}

/-- An `Except` whose `mapError` is `.ok w` is `.ok w`. -/
theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {w : α}
    (h : x.mapError f = .ok w) : x = .ok w := by
  cases x with
  | error e => cases h
  | ok v => cases h; rfl

/-- An accepted post-trade notional is at most `2^44`, the policy cap, `κ` of the free equity
    and the open-interest share `bps` of the free equity. -/
theorem cap_accepted (h : Refines m) {bps : Std.U16} {free : Std.U64} {kappa : Std.U16}
    {policy : Std.U128} {post : Std.U64}
    (hx : m.validate_cap_v2_live_post_notional bps free kappa policy post = ok (.Ok ())) :
    post.val ≤ 2 ^ 44 ∧ post.val ≤ policy.val ∧ post.val ≤ free.val * kappa.val / 10000 ∧
      post.val ≤ free.val * bps.val / 10000 :=
  validateCap_ok (mapError_ok ((h.validate_cap bps free kappa policy post).ok_spec hx))

/-- A successful touch writes the total open interest as reserved plus filled, within the
    budget, the revision one higher, and changes no field outside the open interest. -/
theorem touch_accepted (h : Refines m) {f : m.FO} {slot : Std.U64} {ts : Std.I64} {k : m.FO}
    (hx : m.touch_feed_oi f slot ts = ok (.Ok (), k)) :
    (m.oi k).total = (m.oi f).reserved + (m.oi f).filled ∧ (m.oi k).total ≤ (m.oi f).budget ∧
      (m.oi k).revision = (m.oi f).revision + 1 ∧ m.frame k = m.frame f := by
  obtain ⟨r, k', hr, h1, h2, h3⟩ := h.touch f slot ts
  rw [hx] at hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
  have hs : (touch (m.oi f) slot.val ts.val).1 = .ok () := mapError_ok h1.symm
  obtain ⟨t1, t2, t3⟩ := touch_ok hs
  rw [h2]
  exact ⟨t1, t2, t3, h3⟩

/-- A successful increment adds the amount to the filled open interest; the new total is the
    reserved plus the new filled open interest, within the budget; no field outside the open
    interest changes. -/
theorem increment_accepted (h : Refines m) {f : m.FO} {a : Std.U64} {inc : Bool}
    {slot : Std.U64} {ts : Std.I64} {k : m.FO}
    (hx : m.feed_oi_increment_filled f a inc slot ts = ok (.Ok (), k)) :
    (m.oi k).filled = (m.oi f).filled + a.val ∧
      (m.oi k).total = (m.oi f).reserved + ((m.oi f).filled + a.val) ∧
      (m.oi k).total ≤ (m.oi f).budget ∧ m.frame k = m.frame f := by
  obtain ⟨r, k', hr, h1, h2, h3⟩ := h.increment f a inc slot ts
  rw [hx] at hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hr)
  have hs : (incrementFilled (m.oi f) a.val inc slot.val ts.val).1 = .ok () :=
    mapError_ok h1.symm
  obtain ⟨t1, t2, t3⟩ := incrementFilled_ok hs
  rw [h2]
  exact ⟨t1, t2, t3, h3⟩

/-- The unfunded risk total and the funded filled notional add up to the total open interest. -/
theorem risk_unfunded_sum (h : Refines m) {f : m.FO} {r : Std.U128}
    (hx : m.feed_oi_risk_total f false = ok (.Ok r)) :
    r.val + m.filled f = (m.oi f).total :=
  riskTotal_unfunded _ _ _ (mapError_ok ((h.risk_total f false).ok_spec hx))

/-- The funded risk total is the funded filled notional. -/
theorem risk_funded (h : Refines m) {f : m.FO} {r : Std.U128}
    (hx : m.feed_oi_risk_total f true = ok (.Ok r)) : r.val = m.filled f := by
  have hs := mapError_ok ((h.risk_total f true).ok_spec hx)
  simp only [riskTotal, ↓reduceIte, Except.ok.injEq] at hs
  exact hs.symm

/-- The funded adjustment either writes the new funded filled notional and count and nothing
    else, or refuses with `Overflow` (12, an increase) or `Underflow` (13, a decrease) and returns
    the account unchanged. -/
theorem adjust_cases (h : Refines m) (f : m.FO) (a : Std.U64) (inc upd : Bool) :
    (∃ k, m.feed_oi_adjust_funded f a inc upd = ok (.Ok (), k) ∧ m.rest k = m.rest f ∧
      m.filled k = (if inc then m.filled f + a.val else m.filled f - a.val)) ∨
    (∃ e, m.feed_oi_adjust_funded f a inc upd = ok (.Err e, f) ∧
      m.code e = (if inc then 12 else 13)) := by
  rcases h.adjust f a inc upd with ⟨k, hk, h1, h2, -⟩ | he
  · exact Or.inl ⟨k, hk, h1, h2⟩
  · exact Or.inr he

/-- A beta limit whose effective raw value is `BETA_LIMIT_OFF` (16,777,215) is off (`none`). -/
theorem beta_limit_off (h : Refines m) {s : Slice Std.U8} {o : Std.Usize} {start : Std.U32}
    (hl : o.val + 2 < s.val.length)
    (hoff : effectiveBetaLimit (bytes3 s o.val) start.val = BETA_LIMIT_OFF) :
    m.beta_limit_quote_e6 s o start = ok none := by
  obtain ⟨r, hr, hv⟩ := h.beta_limit s o start hl
  rw [hr]
  have : betaLimit (bytes3 s o.val) start.val = none := by
    unfold betaLimit; simp only [hoff, ↓reduceIte]
  rw [this] at hv
  cases r with
  | none => rfl
  | some v => cases hv

end Headline.Exposure
