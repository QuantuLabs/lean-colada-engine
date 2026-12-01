/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.SolvencyCheck

/-!
# Interface of extracted checks of `accounting/solvency.rs`

Interface of extracted checks of `accounting/solvency.rs`, programs/engine at commit d8a4d29f,
that a full close makes on the solvency account and its plan: `observation_is_identity_shape`
(solvency.rs:4), `validate_live_liability_candidate` (:41), `u192_lt` (:343),
`validate_aggregate_shape` (:388), `validate_close_full_solvency_plan_at` (:221) and its two
callers, the live check `validate_live_close_full_solvency_plan` (:192) and the degraded check
`validate_degraded_close_full_solvency_plan` (:202). The solvency account, the observation,
the funding candidate, the plan, the live liability candidate and the 192-bit number are
abstract, read through the fields these functions read; an `EngineError` is read as its code.
Each function returns on every input.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SolvencyCheck
open RealSpec.SolvencyCheck

/-- The extracted functions, with an abstract `EngineError` `E` read through `code`, and abstract
    values read through their fields: a solvency account `S` (`solv`, and its last joint
    observation `last`), a joint observation `O` (`obs`, its represented funding revision and its
    acceptance slot; `agrees o l` is the test that `o` equals `l` on every field but the joint
    observation hash, the represented funding revision and the accepted feed OI revision), a
    funding accrual candidate `F` (`fund`), a full-close plan `P` (its live
    liability and its next solvency revision), a live liability candidate `L` (its floor base,
    entry notional, funding product, obligation count and open positive liability upper bound)
    and a 192-bit number `W` (`value`, the number its three limbs make, least significant
    first). -/
structure Model where
  E : Type
  code : E → Nat
  S : Type
  O : Type
  F : Type
  P : Type
  L : Type
  W : Type
  solv : S → Solv
  last : S → O
  obs : O → Obs
  represented : O → Std.U64
  acceptance : O → Std.U64
  agrees : O → O → Bool
  fund : F → Fund
  planLive : P → L
  planRevision : P → Std.U64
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
  validate_close_full_solvency_plan_at :
    S → O → F → P → Std.U64 → Result (core.result.Result Unit E)
  validate_live_close_full_solvency_plan : S → O → F → P → Result (core.result.Result Unit E)
  validate_degraded_close_full_solvency_plan :
    S → O → F → P → Std.U64 → Result (core.result.Result Unit E)

/-- The specification of `validate_live_liability_candidate` on a candidate. -/
def Model.liabSpec (m : Model) (l : m.L) : Except Nat Unit :=
  liabilityShape (m.base l).val (m.entry l).val (m.value (m.funding l)) (m.count l).val
    (m.upper l).val

/-- The specification of `validate_close_full_solvency_plan_at` at the accrual slot `slot`. -/
def Model.closeSpec (m : Model) (s : m.S) (o : m.O) (f : m.F) (p : m.P) (slot : Nat) :
    Except Nat Unit :=
  closeAt (m.solv s) (m.obs (m.last s)) (m.obs o) (m.represented o).val (m.fund f)
    (m.liabSpec (m.planLive p)) (m.planRevision p).val slot

/-- The specification of `validate_degraded_close_full_solvency_plan` at the issue slot `slot`:
    `StateVersionMismatch` unless the observation agrees with the account's last joint
    observation, then `closeSpec` at that slot. -/
def Model.degradedSpec (m : Model) (s : m.S) (o : m.O) (f : m.F) (p : m.P) (slot : Nat) :
    Except Nat Unit :=
  if m.agrees o (m.last s) = true then m.closeSpec s o f p slot else .error STATE_VERSION

/-- What each function returns, on every input: `observation_is_identity_shape` is
    `identityShape`; `u192_lt` is the order of the two numbers; `validate_aggregate_shape` is
    `aggregateShape`; `validate_live_liability_candidate` is `liabilityShape`;
    `validate_close_full_solvency_plan_at` is `closeAt`, with the answer of
    `validate_live_liability_candidate` on the plan's live liability; and
    `validate_live_close_full_solvency_plan` is the same at the observation's acceptance slot;
    `validate_degraded_close_full_solvency_plan` is `degradedSpec` at the issue slot. -/
structure Refines (m : Model) : Prop where
  identity : ∀ o, Interface.Refines m.code (m.observation_is_identity_shape o) (fun _ => ())
    (identityShape (m.obs o))
  lt : ∀ a b, m.u192_lt a b = ok (decide (m.value a < m.value b))
  aggregate : ∀ base entry w count, Interface.Refines m.code
    (m.validate_aggregate_shape base entry w count) (fun _ => ())
    (aggregateShape base.val entry.val (m.value w) count.val)
  liability : ∀ l, Interface.Refines m.code (m.validate_live_liability_candidate l) (fun _ => ())
    (m.liabSpec l)
  close_at : ∀ s o f p slot, Interface.Refines m.code
    (m.validate_close_full_solvency_plan_at s o f p slot) (fun _ => ())
    (m.closeSpec s o f p slot.val)
  close_live : ∀ s o f p, Interface.Refines m.code
    (m.validate_live_close_full_solvency_plan s o f p) (fun _ => ())
    (m.closeSpec s o f p (m.acceptance o).val)
  close_degraded : ∀ s o f p slot, Interface.Refines m.code
    (m.validate_degraded_close_full_solvency_plan s o f p slot) (fun _ => ())
    (m.degradedSpec s o f p slot.val)

end Interface.SolvencyCheck
