/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.ProtectiveTimeout

/-!
# Interface of the protective settlement timeout of `accounting::liquidation`

The protective settlement timeout of `accounting::liquidation` at the program candidate
d8a4d29f: `validate_protective_settlement_timeout_vnext` (liquidation.rs:138), with the signature
Aeneas gives it, stated against `Spec/ProtectiveTimeout.lean`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.ProtectiveTimeout
open RealSpec.ProtectiveTimeout

/-- The extracted function, with the error type of the extraction (`EngineError`, read through
    `code`), and the market margin account abstract, read through its status (a
    `MarketLifecycleVNext`, read as a `Lifecycle` through `spec_status`) and its three incident
    fields. -/
structure Model where
  E : Type
  code : E → Nat
  Margin : Type
  Status : Type
  spec_status : Status → Lifecycle
  status : Margin → Status
  non_oracle_incident_active : Margin → Bool
  non_oracle_incident_entered_slot : Margin → Std.U64
  non_oracle_incident_entered_unix_ts : Margin → Std.I64
  validate_protective_settlement_timeout_vnext :
    Margin → Std.U64 → Std.I64 → Result (core.result.Result Unit E)

/-- The reading of a status tells the eight states apart, and on every input the function returns
    (no panic, no failed arithmetic check) the rule of `Spec/ProtectiveTimeout.lean` on the values
    of its arguments: `Ok` when admitted, an `Err` of code `NOT_ELIGIBLE` (109) otherwise. -/
structure Refines (m : Model) : Prop where
  spec_status_injective : ∀ a b, m.spec_status a = m.spec_status b → a = b
  validate : ∀ g (slot : Std.U64) (now : Std.I64),
    Interface.Refines m.code (m.validate_protective_settlement_timeout_vnext g slot now) id
      (rule (m.spec_status (m.status g)) (m.non_oracle_incident_active g) slot.val
        (m.non_oracle_incident_entered_slot g).val now.val
        (m.non_oracle_incident_entered_unix_ts g).val)

end Interface.ProtectiveTimeout
