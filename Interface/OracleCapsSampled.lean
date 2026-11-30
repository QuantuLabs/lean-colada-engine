/-
  Interface of the extracted conversion of a sampled floor to USDC of `oracle::caps`
  (programs/engine/src/oracle/caps.rs:55, engine tree d8a4d29f): `sampled_floor_usdc`. The
  extraction is made from a copy of the engine whose limb loops run over index ranges and whose
  division loop is a separate function (`TRUST.md`, scratch forms).
-/
module
public import Interface.OracleCaps
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleCapsSampled

/-- The extracted function, with the error type of the extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  sampled_floor_usdc : Std.U128 → Std.U128 → Std.U8 → Result (core.result.Result Std.U128 E)

/-- On every input `sampled_floor_usdc` returns (never panics, never fails an arithmetic check)
    `RealSpec.OracleCaps.sampledFloorUsdc` of its three numbers, and `InvalidAccountData` when that
    is none. -/
structure Refines (m : Model) : Prop where
  sampled_floor_usdc : ∀ (floor lower : Std.U128) (d : Std.U8),
    Interface.Refines m.code (m.sampled_floor_usdc floor lower d) (·.val)
      (Interface.OracleCaps.orBad (RealSpec.OracleCaps.sampledFloorUsdc floor.val lower.val d.val))

end Interface.OracleCapsSampled
