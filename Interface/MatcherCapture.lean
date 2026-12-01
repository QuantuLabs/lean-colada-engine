/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.MatcherCapture

/-!
# Interface of the extracted `TerminalEconomicPrestate::capture`

Interface of the extracted `TerminalEconomicPrestate::capture` (state/matcher.rs:681),
programs/engine at the program candidate d8a4d29f. The market account, the runtime account and
the prestate are abstract, read through the fields `capture` copies.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.MatcherCapture

/-- The extracted function. `M` is `MatcherMarketVNext` with `obligations` its
    `position_obligation_count`; `Rt` is `MatcherRuntimeVNext` with `skew`, `premium`, `vol` and
    `fundingRev` its `inventory_skew_quote_e6`, `oracle_premium_q32`, `vol_ema_q32` and
    `represented_funding_revision`; `P` is `TerminalEconomicPrestate`, read by `view`. -/
structure Model where
  M : Type
  Rt : Type
  P : Type
  obligations : M → Nat
  skew : Rt → Int
  premium : Rt → Int
  vol : Rt → Nat
  fundingRev : Rt → Nat
  view : P → Spec.MatcherCapture.Prestate
  capture : M → Rt → Result P

/-- The statements: `capture` returns (it never panics) the prestate that reads as
    `Spec.MatcherCapture.capture` of the five fields; two prestates read the same are the same. -/
structure Refines (m : Model) : Prop where
  capture : ∀ mk rt, ∃ p, m.capture mk rt = ok p ∧
    m.view p = Spec.MatcherCapture.capture (m.obligations mk) (m.skew rt) (m.premium rt)
      (m.vol rt) (m.fundingRev rt)
  view_inj : ∀ p q, m.view p = m.view q → p = q

end Interface.MatcherCapture
