/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of the wire codes of the eleven execution modes (module copy)

Hand-written specification of the wire codes of the eleven execution modes,
`programs/engine/src/quote/execution.rs` (commit 006d4f53), lines 229-255.

A hand-written model: `Interface.QuoteExecution` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.QuoteModesM

/-- The eleven execution modes. -/
inductive Mode where
  | create | activate | open_ | closeFull | observe | terminalCollect | terminalExpiry
  | retireEmptyActiveMarket | finalizeTerminalMarket | announceClose | cancelClose
  deriving DecidableEq, Repr

/-- The `(action, mode)` byte pair of each mode (`VNextMode::action`, `VNextMode::mode`). -/
def actionMode : Mode → Nat × Nat
  | .create => (1, 1)
  | .activate => (2, 3)
  | .open_ => (4, 2)
  | .closeFull => (4, 3)
  | .observe => (6, 1)
  | .terminalCollect => (7, 1)
  | .terminalExpiry => (6, 2)
  | .retireEmptyActiveMarket => (13, 2)
  | .finalizeTerminalMarket => (13, 4)
  | .announceClose => (13, 5)
  | .cancelClose => (13, 6)

/-- No two modes share an `(action, mode)` pair. -/
theorem actionMode_injective (a b : Mode) (h : actionMode a = actionMode b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [actionMode] at h)

end RealSpec.QuoteModesM
