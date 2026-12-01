/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.CrowdPremium
public import Spec.CrowdPremiumClosure

/-!
# Interface of the crowd premium with the program's closure

The engine's crowd premium (`Interface.CrowdPremium.Model`, the functions of
`programs/engine/src/accounting/solvency.rs` at program commit 5b65de6c) together with a model
of the closure `own_after` that the wrapper's `open_crowd_premium`
(`programs/colada-wrapper/src/instructions/collateral_vnext.rs:3385-3430`) passes to
`crowd_premium_quote_e6`: the closure's type, its `FnOnce` instance, the closure built from what
it captures, and the value it assigns to the wrapper's `merged_entry`.

`Refines` states that the engine's functions satisfy `Interface.CrowdPremium.Refines`, that the
closure returns on every capture and every base and reads as
`Spec.CrowdPremiumClosure.ownAfter`, and that the value it assigns is
`Spec.CrowdPremiumClosure.mergedAfter`. The wrapper is not translated: an instance of this
structure models the closure by hand. This file does not establish that any model satisfies
`Refines`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CrowdPremiumClosure
open Spec.CrowdPremium Spec.CrowdPremiumClosure

/-- The engine's crowd premium and a model of the closure the program passes to it. -/
structure Model where
  /-- The engine's functions, as `Interface.CrowdPremium` lists them. -/
  base : Interface.CrowdPremium.Model
  /-- The closure's type. -/
  C : Type
  /-- The closure's `FnOnce(u128) -> Result<u128, EngineError>` instance. -/
  inst : core.ops.function.FnOnce C Std.U128 (core.result.Result Std.U128 base.E)
  /-- The closure built from its captures: whether the trade is an Increase, its side, its
      notional, the Mimir point and, for an Increase, the position account's signed size and
      entry price (`none`: the account cannot be borrowed or read). -/
  make : Bool → Bool → Std.U64 → Std.U64 → Option (Std.I64 × Std.U64) → C
  /-- The value a call of the closure assigns to `merged_entry`. -/
  merged : C → Std.U64

/-- The closure's captures as numbers. -/
def closureIn (increase buy : Bool) (notional point : Std.U64)
    (read : Option (Std.I64 × Std.U64)) : In :=
  ⟨increase, buy, notional.val, point.val, read.map (fun r => (r.1.val, r.2.val))⟩

/-- The statements: the engine's functions satisfy `Interface.CrowdPremium.Refines`; the closure
    returns on every capture and every base `own`, and its answer reads as `ownAfter` of the
    captures at `own`; the value it assigns to `merged_entry` is `mergedAfter` of the
    captures. -/
structure Refines (m : Model) : Prop where
  base : Interface.CrowdPremium.Refines m.base
  closure : ∀ (increase buy : Bool) (notional point : Std.U64)
    (read : Option (Std.I64 × Std.U64)) (own : Std.U128),
    Interface.Refines m.base.code (m.inst.call_once (m.make increase buy notional point read) own)
      (fun v => v.val) (ownAfter (closureIn increase buy notional point read) own.val)
  merged : ∀ (increase buy : Bool) (notional point : Std.U64)
    (read : Option (Std.I64 × Std.U64)),
    (m.merged (m.make increase buy notional point read)).val =
      mergedAfter (closureIn increase buy notional point read)

end Interface.CrowdPremiumClosure
