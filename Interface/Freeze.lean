/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.FreezeCore
public import Props.Freeze

/-!
# Interface of the extracted `candidate_freeze_terminal_coverage_vnext`

Interface of the extracted `candidate_freeze_terminal_coverage_vnext`
(`accounting/terminal.rs:285`, programs/engine at commit d8a4d29f): the freeze of
`Interface/FreezeCore.lean` (`base`), with an abstract owner bucket `Bk` and position `Ps` read
through the fields the wrapper reads (`rdP`). The statements: those of the freeze; a bucket or a
position that fails a test is refused with `OperationSequenceMismatch`; and otherwise the
function is the freeze.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Freeze
open RealSpec.FreezeCoreM RealSpec.FreezeM

/-- The freeze, the bucket and the position with their reader, and the extracted wrapper. -/
structure Model where
  base : Interface.FreezeCore.Model
  Bk : Type
  Ps : Type
  rdP : Bk → Ps → Pos
  candidate_freeze_terminal_coverage_vnext :
    base.Mg → base.S → Bk → Ps → Std.I64 → Std.U32 → Std.U8 →
      Result (core.result.Result base.S base.E)

/-- The statements: those of the freeze; a bucket or a position that fails a test is refused with
    `OperationSequenceMismatch`; and otherwise the function is the freeze. -/
structure Refines (m : Model) : Prop where
  base : Interface.FreezeCore.Refines m.base
  shape_refuses : ∀ mg s b p mi mc d, shape (m.rdP b p) = false →
    ∃ e, m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d = ok (.Err e) ∧
      m.base.code e = SEQUENCE
  shape_core : ∀ mg s b p mi mc d, shape (m.rdP b p) = true →
    m.candidate_freeze_terminal_coverage_vnext mg s b p mi mc d =
      m.base.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d

end Interface.Freeze
