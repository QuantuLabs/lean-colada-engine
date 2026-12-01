/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `candidate_enter_terminal_margin_vnext`

Hand specification of `candidate_enter_terminal_margin_vnext` (`accounting/terminal.rs:39`,
programs/engine at the program candidate d8a4d29f), the margin of a market that enters its
terminal state, on integers; nothing here is extracted. The bucket appliers of
`accounting/close.rs` and `accounting/terminal.rs` write fields from a plan: they are stated in
`Interface/BucketApply.lean` directly, and a decrease through `RealSpec.CloseExit.remaining`.

A hand-written model: `Interface.BucketApply` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.BucketApply

/-- The largest `u64`. -/
def U64_MAX : Nat := 2 ^ 64 - 1

/-- The code of `ColadaError::OperationSequenceMismatch` (75). -/
def SEQUENCE : Nat := 75
/-- The code of `ColadaError::Overflow` (12). -/
def OVERFLOW : Nat := 12

/-- `candidate_enter_terminal_margin_vnext`: refused with `OperationSequenceMismatch` unless the
    market is `Active`, `CloseOnly` or `SafetyOnly` (`open_`); then the margin, `Settled`, with
    its revision plus one (`Overflow` from `2^64 − 1` on), encoded (`enc`: `none` when it encodes,
    `some c` when the encoder refuses with the code `c`). The answer is the new revision. -/
def enterTerminal (open_ : Bool) (rev : Nat) (enc : Option Nat) : Except Nat Nat :=
  if open_ = false then .error SEQUENCE
  else if U64_MAX < rev + 1 then .error OVERFLOW
  else match enc with
    | some c => .error c
    | none => .ok (rev + 1)

theorem enterTerminal_ok {o : Bool} {r : Nat} {enc : Option Nat} {v : Nat}
    (h : enterTerminal o r enc = .ok v) :
    o = true ∧ enc = none ∧ v = r + 1 ∧ v ≤ U64_MAX := by
  unfold enterTerminal at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i h1 h2
      split at h
      · cases h
      · cases h
        refine ⟨by simpa using h1, rfl, rfl, by omega⟩

theorem enterTerminal_closed {r : Nat} {enc : Option Nat} :
    enterTerminal false r enc = .error SEQUENCE := by
  unfold enterTerminal; rfl

end RealSpec.BucketApply
