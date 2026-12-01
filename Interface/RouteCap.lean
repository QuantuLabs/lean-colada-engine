/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.RouteCapM

/-!
# Interface of the extracted `cap_v2_robust_notional`

Interface of the extracted `cap_v2_robust_notional` (`oracle/route.rs:11`), programs/engine at
commit 8f7606dd, stated against `capV2` of `Spec/RouteCapM.lean`; `EngineError` is read as a
code (`Custom(n)` as `n`: the refusals are the matcher codes `InvalidOraclePrice = 8` and
`Overflow = 2`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RouteCap
open RealSpec.RouteCapM (capV2)

/-- The extracted function, with the error type of its extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  cap_v2_robust_notional : Std.U128 → Std.U16 → Std.U16 → Result (core.result.Result Std.U128 E)

/-- On every input, the function returns (no panic, no failed arithmetic check) and its result
    reads as `capV2`. -/
structure Refines (m : Model) : Prop where
  cap_v2_robust_notional : ∀ (f : Std.U128) (d s : Std.U16),
    Interface.Refines m.code (m.cap_v2_robust_notional f d s) (·.val) (capV2 f.val d.val s.val)

end Interface.RouteCap
