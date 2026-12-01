/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CloseoutRefresh
public import Interface.Freeze
public import Interface.Pnl
public import Spec.ConvertWideM

/-!
# Interface of the closeout refresh and the two terminal freezes with their conversion

The closeout refresh and the two terminal freezes with the conversion they call, programs/engine
at commit d8a4d29f: `candidate_refresh_closeout_capacity_vnext` (`accounting/liquidation.rs:220`),
`candidate_freeze_terminal_coverage_core_vnext` (`accounting/terminal.rs:332`) and
`candidate_freeze_terminal_coverage_vnext` (`terminal.rs:285`). Each one calls
`quote_e6_floor_wide` (`convert.rs:106`) on the margin's backing atoms, the lower collateral price
of the solvency account's last observation and the collateral decimals. The models are those of
`Interface/CloseoutRefresh.lean`, `Interface/FreezeCore.lean` and `Interface/Freeze.lean`, with
the two fields the conversion reads (`backing`, `pLo`). The statements are those of the three
files, and: the conversion each function calls returns on every input, with the answer that
`quoteE6FloorWide` gives (`Spec/ConvertM.lean`), its error read as the code of the `EngineError`
it converts to (`quoteAnswer`). The statements of the three files that hold for each answer of
the conversion are restated with that answer in `Headline/QuoteCallers.lean`.

No extracted body: `RefRefines`, `FrzRefines` and `WrapRefines` state what the extracted functions
return; the extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.QuoteCallers
open ColadaEngineM ColadaEngineM.Convert

/-- The answer of `quote_e6_floor_wide` on `atoms`, `price` and `decimals` as the refresh and the
    freezes read it: the value, or the code of the `EngineError` its `MathError` converts to. -/
def quoteAnswer (atoms price decimals : Nat) : Except Nat Nat :=
  (quoteE6FloorWide atoms price decimals).mapError Interface.Pnl.mathCode

/-- The refresh of `Interface.CloseoutRefresh`, with the margin's backing atoms and the last
    observation's lower collateral price. -/
structure RefModel extends Interface.CloseoutRefresh.Model where
  backing : Mg → Std.U64
  pLo : S → Std.U128

/-- The statements of `Interface.CloseoutRefresh`, and: the conversion returns on every input, and
    its answer reads as `quoteAnswer` of the backing, the price and the decimals. -/
structure RefRefines (m : RefModel) : Prop where
  base : Interface.CloseoutRefresh.Refines m.toModel
  quote : ∀ mg s d, ∃ x, m.quote mg s d = ok x ∧
    m.quoteR x = quoteAnswer (m.backing mg).val (m.pLo s).val d.val

/-- The freeze of `Interface.FreezeCore`, with the margin's backing atoms and the last
    observation's lower collateral price. -/
structure FrzModel extends Interface.FreezeCore.Model where
  backing : Mg → Std.U64
  pLo : S → Std.U128

/-- The statements of `Interface.FreezeCore`, and: the conversion returns on every input, and its
    answer reads as `quoteAnswer` of the backing, the price and the decimals. -/
structure FrzRefines (m : FrzModel) : Prop where
  base : Interface.FreezeCore.Refines m.toModel
  quote : ∀ mg s d, ∃ x, m.quote mg s d = ok x ∧
    m.quoteR x = quoteAnswer (m.backing mg).val (m.pLo s).val d.val

/-- The freeze wrapper of `Interface.Freeze`, with the margin's backing atoms and the last
    observation's lower collateral price. -/
structure WrapModel extends Interface.Freeze.Model where
  backing : base.Mg → Std.U64
  pLo : base.S → Std.U128

/-- The statements of `Interface.Freeze`, and: the conversion returns on every input, and its
    answer reads as `quoteAnswer` of the backing, the price and the decimals. -/
structure WrapRefines (m : WrapModel) : Prop where
  base : Interface.Freeze.Refines m.toModel
  quote : ∀ mg s d, ∃ x, m.base.quote mg s d = ok x ∧
    m.base.quoteR x = quoteAnswer (m.backing mg).val (m.pLo s).val d.val

/-- The freeze a wrapper calls, with the two fields the conversion reads. -/
def WrapModel.core (m : WrapModel) : FrzModel :=
  { m.base with backing := m.backing, pLo := m.pLo }

/-- The statements of a wrapper give those of the freeze it calls. -/
theorem WrapRefines.core {m : WrapModel} (h : WrapRefines m) : FrzRefines m.core :=
  ⟨h.base.base, h.quote⟩

end Interface.QuoteCallers
