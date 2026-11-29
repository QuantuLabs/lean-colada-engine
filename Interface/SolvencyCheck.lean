/-
  Interface of extracted checks of `accounting/solvency.rs`, programs/engine at commit d8a4d29f,
  that a full close makes on the solvency account and its plan: `observation_is_identity_shape`
  (solvency.rs:4), `validate_live_liability_candidate` (:41), `u192_lt` (:343) and
  `validate_aggregate_shape` (:388). The observation, the live liability candidate and the 192-bit
  number are abstract, read through the fields these functions read; an `EngineError` is read as
  its code. Each function returns on every input.
-/
module
public import Interface.Basic
public import Spec.SolvencyCheck
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SolvencyCheck
open RealSpec.SolvencyCheck

/-- The extracted functions, with an abstract `EngineError` `E` read through `code`, and abstract
    values read through their fields: a joint observation `O` (`obs`), a live liability candidate
    `L` (its floor base, entry notional, funding product, obligation count and open positive
    liability upper bound) and a 192-bit number `W` (`value`, the number its three limbs make,
    least significant first). -/
structure Model where
  E : Type
  code : E → Nat
  O : Type
  L : Type
  W : Type
  obs : O → Obs
  base : L → Std.U128
  entry : L → Std.U64
  funding : L → W
  count : L → Std.U32
  upper : L → Std.U64
  value : W → Nat
  observation_is_identity_shape : O → Result (core.result.Result Unit E)
  u192_lt : W → W → Result Bool
  validate_aggregate_shape :
    Std.U128 → Std.U64 → W → Std.U32 → Result (core.result.Result Unit E)
  validate_live_liability_candidate : L → Result (core.result.Result Unit E)

/-- The specification of `validate_live_liability_candidate` on a candidate. -/
def Model.liabSpec (m : Model) (l : m.L) : Except Nat Unit :=
  liabilityShape (m.base l).val (m.entry l).val (m.value (m.funding l)) (m.count l).val
    (m.upper l).val

/-- What each function returns, on every input: `observation_is_identity_shape` is
    `identityShape`; `u192_lt` is the order of the two numbers; `validate_aggregate_shape` is
    `aggregateShape`; `validate_live_liability_candidate` is `liabilityShape`. -/
structure Refines (m : Model) : Prop where
  identity : ∀ o, Interface.Refines m.code (m.observation_is_identity_shape o) (fun _ => ())
    (identityShape (m.obs o))
  lt : ∀ a b, m.u192_lt a b = ok (decide (m.value a < m.value b))
  aggregate : ∀ base entry w count, Interface.Refines m.code
    (m.validate_aggregate_shape base entry w count) (fun _ => ())
    (aggregateShape base.val entry.val (m.value w) count.val)
  liability : ∀ l, Interface.Refines m.code (m.validate_live_liability_candidate l) (fun _ => ())
    (m.liabSpec l)

end Interface.SolvencyCheck
