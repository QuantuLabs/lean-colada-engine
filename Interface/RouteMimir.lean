/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.RouteMimirM

/-!
# Interface of the extracted `pow10_u128`

Interface of the extracted `pow10_u128` (`oracle/route.rs:83`), `normalize_mimir_price_x64`
(:33) and `normalize_mimir_price_x64_ceil` (:61), programs/engine at commit 8f7606dd, stated
against `Spec/RouteMimirM.lean`; `EngineError` is read as a code (`Custom(n)` as `n`: the
refusals are the matcher codes `InvalidOraclePrice = 8` and `Overflow = 2`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RouteMimir
open RealSpec.RouteMimirM (pow10 normalizeMimir normalizeMimirCeil)

/-- The extracted functions, with the error type of their extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  pow10_u128 : Std.U32 → Result (core.result.Result Std.U128 E)
  normalize_mimir_price_x64 : Std.U128 → Std.I32 → Std.I32 →
    Result (core.result.Result Std.U64 E)
  normalize_mimir_price_x64_ceil : Std.U128 → Std.I32 → Std.I32 →
    Result (core.result.Result Std.U64 E)

/-- On every input, each function returns (no panic, no failed arithmetic check) and its result
    reads as the specification: `pow10`, `normalizeMimir` and `normalizeMimirCeil`. -/
structure Refines (m : Model) : Prop where
  pow10_u128 : ∀ (exp : Std.U32),
    Interface.Refines m.code (m.pow10_u128 exp) (·.val) (pow10 exp.val)
  normalize_mimir_price_x64 : ∀ (p : Std.U128) (x y : Std.I32),
    Interface.Refines m.code (m.normalize_mimir_price_x64 p x y) (·.val)
      (normalizeMimir p.val x.val y.val)
  normalize_mimir_price_x64_ceil : ∀ (p : Std.U128) (x y : Std.I32),
    Interface.Refines m.code (m.normalize_mimir_price_x64_ceil p x y) (·.val)
      (normalizeMimirCeil p.val x.val y.val)

end Interface.RouteMimir
