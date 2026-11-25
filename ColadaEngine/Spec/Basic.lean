/-
  Shared constants, the engine's error type and the integer bounds every specification uses.
  Rust source: colada-engine/src/math.rs (constants, `MathError`).
-/
namespace ColadaEngine

/-- `Q64_ONE`: prices are Q64.64 fixed point. -/
def Q64 : Nat := 2 ^ 64
/-- `SECURE_ONE_Q32` / `Q32_ONE_I64`. -/
def Q32 : Nat := 2 ^ 32
/-- `QUOTE_E6_SCALE`: quote amounts carry six decimals. -/
def E6 : Nat := 1000000
/-- `BPS_DENOMINATOR`. -/
def BPS : Nat := 10000
/-- `COLLATERAL_FACTOR_BPS`: token margin is credited at 50 %. -/
def CF_BPS : Nat := 5000

def U64_MAX : Nat := 2 ^ 64 - 1
def U128_MAX : Nat := 2 ^ 128 - 1
def U256_MAX : Nat := 2 ^ 256 - 1

/-- `MathError`, same variants and order as the Rust enum. -/
inductive MathError where
  | invalidDecimals
  | zeroPrice
  | invertedPriceBounds
  | defaultValueRejected
  | identityAddressMismatch
  | outOfEnvelope
  | u256Overflow
  | u256Underflow
  | zeroDenominator
  | invalidNarrowing
  | insufficientFreeAtoms
  deriving DecidableEq, Repr

/-- Ceiling division on naturals, `0` when the divisor is `0`. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

end ColadaEngine
