/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Aeneas.Std.Array

/-!
# Interface of the byte helpers of `state/accounts.rs` not stated in `Interface.AccountsRead`

Interface of the extracted byte helpers of `state/accounts.rs` that `Interface/AccountsRead.lean`
does not state, programs/engine at commit 8f7606dd: `validate_locked_fee_bps`, `decode_bool`,
the four enum decoders `MarketLifecycleVNext::decode`, `RuntimeStatusVNext::decode`,
`PositionStatusVNext::decode` and `TerminalPhaseVNext::decode`, `U192VNext::from_le_limbs` and
`to_le_limbs`, `read_u8` and `is_zero32`. The enum and `U192VNext` types are abstract.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.AccountsBytes

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- The extracted functions, with the error type of the extraction and its reading as a code;
    `Lifecycle`, `Runtime`, `PositionStatus`, `Phase` and `U192` are the types
    `MarketLifecycleVNext`, `RuntimeStatusVNext`, `PositionStatusVNext`, `TerminalPhaseVNext` and
    `U192VNext`. -/
structure Model where
  E : Type
  code : E → Nat
  Lifecycle : Type
  Runtime : Type
  PositionStatus : Type
  Phase : Type
  U192 : Type
  validate_locked_fee_bps : Std.U16 → Result (core.result.Result Unit E)
  decode_bool : Std.U8 → Result (core.result.Result Bool E)
  lifecycle_decode : Std.U8 → Result (core.result.Result Lifecycle E)
  runtime_decode : Std.U8 → Result (core.result.Result Runtime E)
  position_status_decode : Std.U8 → Result (core.result.Result PositionStatus E)
  phase_decode : Std.U8 → Result (core.result.Result Phase E)
  from_le_limbs : Array Std.U64 3#usize → Result U192
  to_le_limbs : U192 → Result (Array Std.U64 3#usize)
  read_u8 : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U8 E)
  is_zero32 : Array Std.U8 32#usize → Result Bool

/-- The statements. `validate_locked_fee_bps` accepts `0` and the values from 100 to 5,000, and
    refuses any other value with `InvalidAccountData`; `decode_bool` reads `0` as `false` and `1`
    as `true`, and refuses any other byte with `InvalidAccountData`; each enum decoder accepts
    exactly the bytes below its number of variants (8, 3, 6, 3); `to_le_limbs` gives back the
    limbs given to `from_le_limbs`; `read_u8` returns the byte at the offset, or
    `InvalidAccountData` past the end; `is_zero32` returns whether the 32 bytes are all zero. -/
structure Refines (m : Model) : Prop where
  validate_locked_fee_bps : ∀ v,
    Interface.Refines m.code (m.validate_locked_fee_bps v) (fun _ => ())
      (if v.val = 0 ∨ (100 ≤ v.val ∧ v.val ≤ 5000) then .ok () else .error INVALID_ACCOUNT_DATA)
  decode_bool : ∀ v, Interface.Refines m.code (m.decode_bool v) id
    (if v.val = 0 then .ok false else if v.val = 1 then .ok true else .error INVALID_ACCOUNT_DATA)
  lifecycle_decode : ∀ v, (∃ x, m.lifecycle_decode v = ok (.Ok x)) ↔ v.val < 8
  runtime_decode : ∀ v, (∃ x, m.runtime_decode v = ok (.Ok x)) ↔ v.val < 3
  position_status_decode : ∀ v, (∃ x, m.position_status_decode v = ok (.Ok x)) ↔ v.val < 6
  phase_decode : ∀ v, (∃ x, m.phase_decode v = ok (.Ok x)) ↔ v.val < 3
  limbs : ∀ l, ∃ u, m.from_le_limbs l = ok u ∧ m.to_le_limbs u = ok l
  read_u8 : ∀ input off, Interface.Refines m.code (m.read_u8 input off) id
    (match input.val[off.val]? with
     | some b => .ok b
     | none => .error INVALID_ACCOUNT_DATA)
  is_zero32 : ∀ v, m.is_zero32 v = ok (v.val.all (fun b => b == 0#u8))

end Interface.AccountsBytes
