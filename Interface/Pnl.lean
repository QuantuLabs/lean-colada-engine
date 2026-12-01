/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.PnlCloseM

/-!
# Interface of the pnl functions

The pnl functions at the program candidate 006d4f53 (`006d4f53` of the Colada program
repository; the same source at 3131d3ec): `num::i128::div_i128_floor` (num/i128.rs:14),
`funding::funding_pnl_for_signed_size_values` (funding.rs:92), `pnl::funded_signed_floor`
(pnl.rs:8), `pnl::funded_net_and_capped` (pnl.rs:16), `pnl::price_pnl_for_quote_notional`
(pnl.rs:48) and `pnl::close_owner_delta` (pnl.rs:73). Their signatures as Aeneas gives them, and
what they return, stated against `Spec/FundingM.lean` and `Spec/PnlCloseM.lean`, the errors of the
specifications read as the codes of `EngineError` (`Custom(n)` as `n`, the other variants as `2^32 +
k`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Pnl
open ColadaEngineM (MathError)
open ColadaEngineM.Funding (FundingError divFloor fundingPnl pricePnl fundedNet fundedSignedFloor)
open RealSpec.PnlCloseM (CloseError closeOwnerDelta)

/-- The `EngineError` code of a funding error: `Overflow` is `Custom(12)` (`ColadaError::Overflow`),
    `InvalidInput` is `InvalidInstructionData`. -/
def fundingCode : FundingError → Nat
  | .overflow => 12
  | .invalidInput => 2 ^ 32 + 1

/-- The `EngineError` code `From<MathError>` gives each `MathError`: the number of the
    `ColadaError` it becomes, `InvalidCollateralProfile = 72`, `InvalidOraclePrice = 29`,
    `Overflow = 12`, `Underflow = 13` or `InsufficientBalance = 22`. -/
def mathCode : MathError → Nat
  | .invalidDecimals => 72
  | .zeroPrice => 29
  | .invertedPriceBounds => 29
  | .defaultValueRejected => 12
  | .identityAddressMismatch => 12
  | .outOfEnvelope => 12
  | .u256Overflow => 12
  | .u256Underflow => 13
  | .zeroDenominator => 12
  | .invalidNarrowing => 12
  | .insufficientFreeAtoms => 22

/-- The `EngineError` code of an error of `close_owner_delta`. -/
def closeCode : CloseError → Nat
  | .math e => mathCode e
  | .funding e => fundingCode e
  | .invalidAccountData => 2 ^ 32 + 2
  | .arithmeticOverflow => 2 ^ 32 + 3

/-- The extracted functions, with the error types of the extraction (`EngineError` read through
    `code`, `MathError` read as `ColadaEngineM.MathError` through `math`), the two fields of
    `MarketSolvencyVNext` that `close_owner_delta` tests (`funded_loss.is_some()`,
    `secure_reference.is_none()`) and the six fields of `PositionVNext` it reads. -/
structure Model where
  E : Type
  code : E → Nat
  ME : Type
  math : ME → MathError
  S : Type
  funded_loss_is_some : S → Bool
  secure_reference_is_none : S → Bool
  P : Type
  signed_size_quote_e6 : P → Std.I64
  entry_price_parent_mantissa : P → Std.U64
  entry_notional_quote_e6 : P → Std.U64
  funding_checkpoint : P → Std.I128
  funding_remainder : P → Std.I128
  allocated_atoms : P → Std.U64
  div_i128_floor : Std.I128 → Std.I128 → Result (core.result.Result Std.I128 E)
  funding_pnl_for_signed_size_values : Std.I64 → Std.I128 → Std.I128 → Std.U64 →
    Result (core.result.Result (Std.I64 × Std.U64) E)
  funded_signed_floor : Bool → Std.U128 → Bool → Result Std.I128
  funded_net_and_capped : Std.I64 → Std.U64 → Std.U64 → Std.I128 → Std.I128 → Std.U64 → Bool →
    Result (core.result.Result (Std.I128 × Std.I128) ME)
  price_pnl_for_quote_notional : Std.I64 → Std.U64 → Std.U64 → Std.U64 →
    Result (core.result.Result Std.I64 E)
  close_owner_delta : S → P → Std.U64 → Std.I128 → Result (core.result.Result Std.I128 E)

/-- A `PositionVNext` read through its six fields. -/
def Model.position (m : Model) (p : m.P) : RealSpec.PnlCloseM.Pos :=
  ⟨(m.signed_size_quote_e6 p).val, (m.entry_price_parent_mantissa p).val,
    (m.entry_notional_quote_e6 p).val, (m.funding_checkpoint p).val, (m.funding_remainder p).val,
    (m.allocated_atoms p).val⟩

/-- A Rust `Result<(i128, i128), MathError>` read as an `Except` over integer pairs. -/
def Model.readNet (m : Model) : core.result.Result (Std.I128 × Std.I128) m.ME →
    Except MathError (Int × Int)
  | .Ok p => .ok (p.1.val, p.2.val)
  | .Err e => .error (m.math e)

/-- On every input, each function returns (no panic, no failed arithmetic check) and its Rust
    result reads as the specification of the same name; `funded_signed_floor` when its quotient
    plus one is below `2^127`. `MathError` is read one to one. -/
structure Refines (m : Model) : Prop where
  div_i128_floor : ∀ (n d : Std.I128),
    Interface.Refines m.code (m.div_i128_floor n d) (·.val)
      ((divFloor n.val d.val).mapError fundingCode)
  funding_pnl_for_signed_size_values : ∀ (size : Std.I64) (entry current : Std.I128)
    (carry : Std.U64),
    Interface.Refines m.code (m.funding_pnl_for_signed_size_values size entry current carry)
      (fun p => (p.1.val, p.2.val))
      ((fundingPnl size.val entry.val current.val carry.val).mapError fundingCode)
  funded_signed_floor : ∀ (neg : Bool) (q : Std.U128) (rem : Bool), q.val + 1 < 2 ^ 127 →
    ∃ z, m.funded_signed_floor neg q rem = ok z ∧ z.val = fundedSignedFloor neg q.val rem
  funded_net_and_capped : ∀ (size : Std.I64) (entry exit : Std.U64) (checkpoint current : Std.I128)
    (alloc : Std.U64) (credit : Bool),
    ∃ r, m.funded_net_and_capped size entry exit checkpoint current alloc credit = ok r ∧
      m.readNet r = fundedNet size.val entry.val exit.val checkpoint.val
          current.val alloc.val credit
  math_inj : ∀ a b, m.math a = m.math b → a = b
  price_pnl_for_quote_notional : ∀ (size : Std.I64) (closeAbs entry exec : Std.U64),
    Interface.Refines m.code (m.price_pnl_for_quote_notional size closeAbs entry exec) (·.val)
      ((pricePnl size.val closeAbs.val entry.val exec.val).mapError fundingCode)
  close_owner_delta : ∀ (s : m.S) (p : m.P) (exec : Std.U64) (cur : Std.I128),
    Interface.Refines m.code (m.close_owner_delta s p exec cur) (·.val)
      ((closeOwnerDelta (m.funded_loss_is_some s) (m.secure_reference_is_none s) (m.position p)
        exec.val cur.val).mapError closeCode)

end Interface.Pnl
