/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.CandOpenM

/-!
# Interface of the extracted open cost of the candidate engine source

Interface of the extracted open cost of the CANDIDATE engine source (program integration
branch, programs/engine at commit c28dc4d3): `quote::execution::open_cost_quote_e6`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CandOpen

/-- `ColadaError::Overflow` at c28dc4d3, read through `EngineError::Custom`. -/
def OVERFLOW : Nat := 12
/-- `ColadaError::InvalidOraclePrice` at c28dc4d3, read through `EngineError::Custom`. -/
def INVALID_ORACLE_PRICE : Nat := 29

/-- The extracted function `(signed_delta_quote_e6, point_price, execution_price)`, with the
    error type of the extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  open_cost_quote_e6 : Std.I64 → Std.U64 → Std.U64 → Result (core.result.Result Std.U64 E)

/-- On every input: `InvalidOraclePrice` for a zero point; otherwise the spread cost
    `RealSpec.CandOpenM.openCost` when it fits `u64`, else `Overflow`. Never panics or fails. -/
structure Refines (m : Model) : Prop where
  open_cost_quote_e6 : ∀ (delta : Std.I64) (point exec : Std.U64),
    Interface.Refines m.code (m.open_cost_quote_e6 delta point exec) (·.val)
      (if point.val = 0 then .error INVALID_ORACLE_PRICE
       else if RealSpec.CandOpenM.openCost delta.val point.val exec.val ≤ 2 ^ 64 - 1 then
         .ok (RealSpec.CandOpenM.openCost delta.val point.val exec.val)
       else .error OVERFLOW)

end Interface.CandOpen
