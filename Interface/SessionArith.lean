/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.SessionArithM
public import Spec.SessionM

/-!
# Interface of the extracted session arithmetic of `session.rs`

Interface of the extracted session arithmetic of `session.rs`, programs/engine at the program
candidate d8a4d29f: the magnitude of a loss, the net return in basis points, the terminal value,
the long-lived duration test, the non-negative reading of a metric and the legitimacy status
code.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SessionArith
open RealSpec.SessionArithM

/-- `ColadaError::Overflow`, read through `EngineError::Custom`. -/
def OVERFLOW : Nat := 12
/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- The extracted functions; the legitimacy state `Legit` read through its flags and its count of
    resolved qualifying cycles. -/
structure Model where
  E : Type
  code : E → Nat
  Legit : Type
  flags : Legit → Std.U64
  count : Legit → Std.U64
  negative_pnl_abs : Std.I128 → Result (core.result.Result Std.U128 E)
  net_return_bps : Std.U128 → Std.I128 → Result (core.result.Result Std.I32 E)
  effective_terminal_value : Std.U128 → Std.I128 → Result (core.result.Result Std.U128 E)
  duration_is_long_lived : Std.U64 → Std.I64 → Result Bool
  nonnegative : Std.I64 → Result (core.result.Result Std.U128 E)
  legit_status_code : Legit → Result (core.result.Result Std.U16 E)

/-- What each function returns, on every input of the Rust types. -/
structure Refines (m : Model) : Prop where
  /-- `negative_pnl_abs` (session.rs:44): `negAbs`, and `Overflow` at `i128::MIN`. -/
  negative_pnl_abs : ∀ p, Interface.Refines m.code (m.negative_pnl_abs p) (·.val)
    (if p.val = -2 ^ 127 then .error OVERFLOW else .ok (negAbs p.val))
  /-- `net_return_bps` (session.rs:15): `0` for a zero basis; `Overflow` when `|p| · 10000` passes
      `u128::MAX`; otherwise `netReturnBps`. -/
  net_return_bps : ∀ basis p, Interface.Refines m.code (m.net_return_bps basis p) (·.val)
    (if basis.val = 0 then .ok 0
     else if 2 ^ 128 - 1 < p.val.natAbs * 10000 then .error OVERFLOW
     else .ok (netReturnBps basis.val p.val))
  /-- `effective_terminal_value` (session.rs:33): `basis + p` for a gain, `Overflow` above
      `u128::MAX`; `effTerminal` for a loss, and `Overflow` at `i128::MIN`. -/
  effective_terminal_value : ∀ basis p,
    Interface.Refines m.code (m.effective_terminal_value basis p) (·.val)
      (if 0 ≤ p.val then
        (if basis.val + p.val.toNat ≤ 2 ^ 128 - 1 then .ok (basis.val + p.val.toNat)
         else .error OVERFLOW)
       else if p.val = -2 ^ 127 then .error OVERFLOW
       else .ok (effTerminal basis.val p.val))
  /-- `duration_is_long_lived` (session.rs:165) is `longLived`; it never fails. -/
  duration_is_long_lived : ∀ s u, m.duration_is_long_lived s u = ok (longLived s.val u.val)
  /-- `nonnegative` (session.rs:299): `InvalidAccountData` below zero, else the value. -/
  nonnegative : ∀ v, Interface.Refines m.code (m.nonnegative v) (·.val)
    (if v.val < 0 then .error INVALID_ACCOUNT_DATA else .ok v.val.toNat)
  /-- `legit_status_code` (session.rs:324): `statusCode` of the flags and the resolved cycle
      count; it never fails. -/
  legit_status_code : ∀ l, Interface.Refines m.code (m.legit_status_code l) (·.val)
    (.ok (RealSpec.SessionM.statusCode (m.flags l).val (m.count l).val))

end Interface.SessionArith
