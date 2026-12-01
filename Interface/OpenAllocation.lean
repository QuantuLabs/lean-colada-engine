/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.OpenAllocation

/-!
# Interface of the extracted `candidate_open_allocation`

Interface of the extracted `candidate_open_allocation` (`accounting/position.rs:129`,
programs/engine at commit d8a4d29f). The market margin account, the trader bucket and the
candidate are abstract. A margin is read through the fields the allocation reads or writes
(`rdG`) and through the rest of its fields (`idG`); a bucket likewise (`rdT`, `idT`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OpenAllocation
open RealSpec.OpenAllocation

/-- The extracted function and its readers. `same` is the test that the margin and the bucket
    name the same market, incarnation, collateral descriptor and descriptor hash. A candidate holds
    the next margin (`margin`), the next bucket (`bucket`) and the atoms allocated to the position
    (`atoms`). -/
structure Model where
  E : Type
  code : E → Nat
  G : Type
  T : Type
  C : Type
  IdG : Type
  IdT : Type
  rdG : G → Margin
  rdT : T → Bucket
  idG : G → IdG
  idT : T → IdT
  same : G → T → Bool
  margin : C → G
  bucket : C → T
  atoms : C → Std.U64
  candidate_open_allocation : G → T → Std.U64 → Std.U64 → Result (core.result.Result C E)

/-- A candidate read as its margin, its bucket and its allocated atoms. -/
def Model.rdC (m : Model) (c : m.C) : Margin × Bucket × Nat :=
  (m.rdG (m.margin c), m.rdT (m.bucket c), (m.atoms c).val)

/-- The statements: on every input the function returns, and its answer is `openAllocation` of
    the margin and the bucket, with the vault's raw atoms and the allocation; the margin and the
    bucket of a candidate keep every field the allocation does not write. -/
structure Refines (m : Model) : Prop where
  open_allocation : ∀ g t vault a,
    Interface.Refines m.code (m.candidate_open_allocation g t vault a) m.rdC
      (openAllocation (m.rdG g) (m.rdT t) (m.same g t) vault.val a.val)
  keeps : ∀ g t vault a c, m.candidate_open_allocation g t vault a = ok (.Ok c) →
    m.idG (m.margin c) = m.idG g ∧ m.idT (m.bucket c) = m.idT t

end Interface.OpenAllocation
