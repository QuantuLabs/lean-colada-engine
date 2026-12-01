/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `TerminalEconomicPrestate::capture`

Hand specification of `TerminalEconomicPrestate::capture` (state/matcher.rs:681), programs/engine
at the program candidate d8a4d29f: the prestate it returns, five fields copied, the first from the
market account, the other four from the runtime account. Plain Lean; nothing here is extracted.

A hand-written model: `Interface.MatcherCapture` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace Spec.MatcherCapture

/-- A `TerminalEconomicPrestate`: each integer as its value (the two `i64` as integers). -/
structure Prestate where
  position_obligation_count : Nat
  inventory_skew_quote_e6 : Int
  oracle_premium_q32 : Int
  vol_ema_q32 : Nat
  represented_funding_revision : Nat
  deriving DecidableEq

/-- `capture` (matcher.rs:681): the market's `position_obligation_count`, then the runtime's
    `inventory_skew_quote_e6`, `oracle_premium_q32`, `vol_ema_q32` and
    `represented_funding_revision`, unchanged. -/
def capture (position_obligation_count : Nat) (inventory_skew_quote_e6 oracle_premium_q32 : Int)
    (vol_ema_q32 represented_funding_revision : Nat) : Prestate :=
  { position_obligation_count, inventory_skew_quote_e6, oracle_premium_q32, vol_ema_q32,
    represented_funding_revision }

end Spec.MatcherCapture
