/-
  Reading the inputs of a differential vector (`docs/VECTORS.md`) and writing a specification's
  result in the same JSON shape as the Rust outcome, so the two can be compared as values.
-/
import Lean.Data.Json
import ColadaEngine.Spec.Basic
import ColadaEngine.Spec.Funding
import ColadaEngine.Spec.Margin
import ColadaEngine.Spec.Solvency
import ColadaEngine.Spec.Discovery

namespace ColadaEngine.Diff

open Lean (Json)

/-- A field of the `in` object. -/
def field (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error s!"missing field {k}"

/-- An unsigned Rust integer or `U256`, written as a decimal string. -/
def asNat (j : Json) : Except String Nat := do
  let s ← j.getStr?
  match s.toNat? with
  | some n => .ok n
  | none => .error s!"not an unsigned decimal: {s}"

/-- A signed Rust integer, written as a decimal string. -/
def asInt (j : Json) : Except String Int := do
  let s ← j.getStr?
  match s.toInt? with
  | some n => .ok n
  | none => .error s!"not a signed decimal: {s}"

def asBool (j : Json) : Except String Bool := j.getBool?

def natF (j : Json) (k : String) : Except String Nat := field j k >>= asNat
def intF (j : Json) (k : String) : Except String Int := field j k >>= asInt
def boolF (j : Json) (k : String) : Except String Bool := field j k >>= asBool

def arr (j : Json) : Except String (Array Json) := j.getArr?

/-- Rust integers are written as decimal strings. -/
def nat (n : Nat) : Json := .str (toString n)
def int (n : Int) : Json := .str (toString n)
def pair (a b : Json) : Json := .arr #[a, b]

def okJ (v : Json) : Json := Json.mkObj [("ok", v)]
def errJ (variant : String) : Json := Json.mkObj [("err", variant)]

/-- A specification result as an outcome: `{"ok": v}` or `{"err": "Variant"}`. -/
def outcome {ε α : Type} (name : ε → String) (enc : α → Json) : Except ε α → Json
  | .ok v => okJ (enc v)
  | .error e => errJ (name e)

/-- The Rust names of `MathError` (math.rs). -/
def mathErr : MathError → String
  | .invalidDecimals => "InvalidDecimals"
  | .zeroPrice => "ZeroPrice"
  | .invertedPriceBounds => "InvertedPriceBounds"
  | .defaultValueRejected => "DefaultValueRejected"
  | .identityAddressMismatch => "IdentityAddressMismatch"
  | .outOfEnvelope => "OutOfEnvelope"
  | .u256Overflow => "U256Overflow"
  | .u256Underflow => "U256Underflow"
  | .zeroDenominator => "ZeroDenominator"
  | .invalidNarrowing => "InvalidNarrowing"
  | .insufficientFreeAtoms => "InsufficientFreeAtoms"

/-- The Rust names of `FundingError` (funding.rs). -/
def fundingErr : Funding.FundingError → String
  | .overflow => "Overflow"
  | .invalidInput => "InvalidInput"

/-- The Rust names of `MarginError` (margin.rs). -/
def marginErr : MarginError → String
  | .overflow => "Overflow"
  | .initialMarginOutOfRange => "InitialMarginOutOfRange"

/-- The Rust names of `SolvencyError` (solvency.rs). -/
def solvencyErr : SolvencyError → String
  | .invalidAccountData => "InvalidAccountData"
  | .arithmeticOverflow => "ArithmeticOverflow"

/-- The Rust names of `DiscoveryError` (discovery.rs). -/
def discoveryErr : DiscoveryError → String
  | .invalidInput => "InvalidInput"
  | .overflow => "Overflow"
  | .invalidConfig => "InvalidConfig"
  | .boundsExceeded => "BoundsExceeded"

/-- `Support`: `null` or `["start","end"]`. -/
def asSupport (j : Json) : Except String Support :=
  match j with
  | .null => .ok none
  | _ => do
    let a ← arr j
    if h : a.size = 2 then
      .ok (some (← asNat a[0], ← asNat a[1]))
    else .error "support is not a pair"

def support : Support → Json
  | none => .null
  | some (s, e) => pair (nat s) (nat e)

def unitJ (_ : Unit) : Json := .null

end ColadaEngine.Diff
