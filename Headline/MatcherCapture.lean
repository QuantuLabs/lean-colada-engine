/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.MatcherCapture

/-!
# Headline theorems on the extracted `TerminalEconomicPrestate::capture`

Headline theorems on the extracted `TerminalEconomicPrestate::capture` (state/matcher.rs:681),
from `Interface.MatcherCapture`: it never fails, it copies the five fields, and it depends on
nothing else.

The theorems take the `Refines` statements of `Interface.MatcherCapture` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.MatcherCapture
open Interface

/-- `capture` never fails, and the prestate it returns holds the market's obligation count and
    the runtime's inventory skew, oracle premium, volatility EMA and represented funding
    revision, unchanged. -/
theorem capture_fields {m : MatcherCapture.Model} (h : MatcherCapture.Refines m) (mk : m.M)
    (rt : m.Rt) :
    ∃ p, m.capture mk rt = ok p ∧
      (m.view p).position_obligation_count = m.obligations mk ∧
      (m.view p).inventory_skew_quote_e6 = m.skew rt ∧
      (m.view p).oracle_premium_q32 = m.premium rt ∧
      (m.view p).vol_ema_q32 = m.vol rt ∧
      (m.view p).represented_funding_revision = m.fundingRev rt := by
  obtain ⟨p, hp, hv⟩ := h.capture mk rt
  exact ⟨p, hp, by rw [hv]; rfl, by rw [hv]; rfl, by rw [hv]; rfl, by rw [hv]; rfl,
    by rw [hv]; rfl⟩

/-- `capture` reads nothing else: two market and runtime accounts that agree on the five fields
    give the same prestate. -/
theorem capture_depends_only {m : MatcherCapture.Model} (h : MatcherCapture.Refines m)
    (mk mk' : m.M) (rt rt' : m.Rt) (p p' : m.P) (hp : m.capture mk rt = ok p)
    (hp' : m.capture mk' rt' = ok p') (h1 : m.obligations mk = m.obligations mk')
    (h2 : m.skew rt = m.skew rt') (h3 : m.premium rt = m.premium rt') (h4 : m.vol rt = m.vol rt')
    (h5 : m.fundingRev rt = m.fundingRev rt') : p = p' := by
  obtain ⟨q, hq, hv⟩ := h.capture mk rt
  obtain ⟨q', hq', hv'⟩ := h.capture mk' rt'
  have e1 : p = q := by rw [hp] at hq; exact Result.ok_injective hq
  have e2 : p' = q' := by rw [hp'] at hq'; exact Result.ok_injective hq'
  subst e1
  subst e2
  apply h.view_inj
  rw [hv, hv', h1, h2, h3, h4, h5]

end Headline.MatcherCapture
