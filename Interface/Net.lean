/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.NetM

/-!
# Interface of `accounting::solvency::net_exposure_within_limit`

`accounting::solvency::net_exposure_within_limit` (solvency.rs:782 at d8a4d29f of the Colada
program repository): its signature as Aeneas gives it, and what it returns, stated against
`Spec/NetM.lean`; the number of the error `NetExposureLimitExceeded`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Net
open RealSpec.NetM (within)

/-- The extracted function; the candidate type `C`, read through its gross base `gross` and the
    long base of its side aggregates `long` (`none` without side aggregates); the error type `CE`,
    the number `num` of each error and the variant `NetExposureLimitExceeded`. -/
structure Model where
  C : Type
  gross : C → Std.U128
  long : C → Option Std.U128
  net_exposure_within_limit : C → Bool → Std.U64 → Std.U64 → Std.U16 → Result Bool
  CE : Type
  num : CE → Nat
  net_exposure_limit_exceeded : CE

/-- On every input, `net_exposure_within_limit` returns (no panic, no failed arithmetic check) and
    answers `within`; the error `NetExposureLimitExceeded` has number 131. -/
structure Refines (m : Model) : Prop where
  net_exposure_within_limit : ∀ (c : m.C) (buy : Bool) (point backing : Std.U64)
    (limit : Std.U16), m.net_exposure_within_limit c buy point backing limit =
      ok (within ((m.long c).map (·.val)) (m.gross c).val buy point.val backing.val limit.val)
  net_code : m.num m.net_exposure_limit_exceeded = 131

end Interface.Net
