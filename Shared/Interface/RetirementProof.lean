/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Shared.Interface.Basic
public import Shared.Spec.RetirementProof
public import Aeneas.Std.Slice

/-!
# Interface of the extracted `retirement_proof::flat`

Interface of the extracted `retirement_proof::flat` (retirement_proof.rs:10) and of the helper it
calls, `zero` (retirement_proof.rs:4), colada-shared at the program candidate edba36ea.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Shared.Interface.RetirementProof
open Shared.Spec.RetirementProof Shared.Interface

/-- The extracted functions. -/
structure Model where
  zero : Slice Std.U8 → Std.Usize → Std.Usize → Result Bool
  flat : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
    Slice Std.U8 → Slice Std.U8 → Result Bool

/-- `zero` (retirement_proof.rs:4) and `flat` (retirement_proof.rs:10): on any data, they return
    (never panic) `zeroRange` and `flat`. -/
structure Refines (m : Model) : Prop where
  zero : ∀ data start stop,
    m.zero data start stop = ok (zeroRange (vals data.val) start.val stop.val)
  flat : ∀ margin solvency pool share wind creator protocol,
    m.flat margin solvency pool share wind creator protocol =
      ok (flat (vals margin.val) (vals solvency.val) (vals pool.val) (vals share.val)
        (vals wind.val) (vals creator.val) (vals protocol.val))

end Shared.Interface.RetirementProof
