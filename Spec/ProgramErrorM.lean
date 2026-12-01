/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the four conversions to `solana_program_error::ProgramError`

Hand specification of the four conversions to `solana_program_error::ProgramError` (3.0.1) of
`error.rs` at the program candidate d8a4d29f, compiled with the feature `solana`:
`From<MatcherError>` (error.rs:171), `From<ColadaError>` (error.rs:197), `From<EngineError>`
(error.rs:204) and `From<MathError>` (error.rs:236). No extracted code. A `MatcherError`, a
`ColadaError` or a `MathError` becomes `Custom` of its code (`Interface.Error`); an `EngineError`
becomes the variant of the same name.

A hand-written model: `Interface.ProgramError` states the equality of the extracted functions with
it.
-/

@[expose] public section
namespace Spec.ProgramErrorM

/-- `solana_program_error::ProgramError` (3.0.1), its 26 variants in declaration order;
    `Custom` carries a `u32`. -/
inductive Prog where
  | custom (c : Nat)
  | invalidArgument
  | invalidInstructionData
  | invalidAccountData
  | accountDataTooSmall
  | insufficientFunds
  | incorrectProgramId
  | missingRequiredSignature
  | accountAlreadyInitialized
  | uninitializedAccount
  | notEnoughAccountKeys
  | accountBorrowFailed
  | maxSeedLengthExceeded
  | invalidSeeds
  | borshIoError
  | accountNotRentExempt
  | unsupportedSysvar
  | illegalOwner
  | maxAccountsDataAllocationsExceeded
  | invalidRealloc
  | maxInstructionTraceLengthExceeded
  | builtinProgramsMustConsumeComputeUnits
  | invalidAccountOwner
  | arithmeticOverflow
  | immutable
  | incorrectAuthority
  deriving DecidableEq

/-- `EngineError` (error.rs:5), its six variants in declaration order; `Custom` carries a
    `u32`. -/
inductive Eng where
  | invalidArgument
  | invalidInstructionData
  | invalidAccountData
  | arithmeticOverflow
  | uninitializedAccount
  | custom (c : Nat)
  deriving DecidableEq

/-- The code of an `EngineError` as the other interfaces read it: `Custom(c)` reads `c`, the five
    built-in errors `2^32` to `2^32 + 4` in declaration order. -/
def Eng.code : Eng → Nat
  | .invalidArgument => 2 ^ 32
  | .invalidInstructionData => 2 ^ 32 + 1
  | .invalidAccountData => 2 ^ 32 + 2
  | .arithmeticOverflow => 2 ^ 32 + 3
  | .uninitializedAccount => 2 ^ 32 + 4
  | .custom c => c

/-- `From<EngineError> for ProgramError` (error.rs:204): each built-in error becomes the variant
    of the same name, `Custom(c)` becomes `Custom(c)`. -/
def ofEngine : Eng → Prog
  | .invalidArgument => .invalidArgument
  | .invalidInstructionData => .invalidInstructionData
  | .invalidAccountData => .invalidAccountData
  | .arithmeticOverflow => .arithmeticOverflow
  | .uninitializedAccount => .uninitializedAccount
  | .custom c => .custom c

end Spec.ProgramErrorM
