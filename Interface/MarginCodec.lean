/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.MarginCodecM

/-!
# Interface of the margin account codec `MarketMarginVNext` of `state/accounts.rs`

Interface of the margin account `MarketMarginVNext` of `state/accounts.rs` at the program
candidate edba36ea (engine d8a4d29f): `free_user_atoms_total` (:393), `validate_intrinsic`
(:409), `encode` (:328) and `decode` (:359). Their signatures as Aeneas gives them, and what they
return, stated against `Spec/MarginCodecM.lean`, the errors of the extraction read as the codes
of `EngineError`. The account type is abstract; `view` reads an account as numbers.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.MarginCodec
open RealSpec.MarginCodecM

/-- The extracted functions, with the error type of the extraction read through `code`, and the
    reading `view` of the account type `Account` (`MarketMarginVNext`) as numbers: the lifecycle
    as its discriminant, each key as its byte values, every other field as its value. -/
structure Model where
  E : Type
  code : E → Nat
  Account : Type
  view : Account → Margin
  free_user_atoms_total : Account → Std.U64 → Result (core.result.Result Std.U64 E)
  validate_intrinsic : Account → Result (core.result.Result Unit E)
  encode : Account → Result (core.result.Result (Array Std.U8 256#usize) E)
  decode : Slice Std.U8 → Result (core.result.Result Account E)

/-- The statements. `view` reads every account as values a `MarketMarginVNext` can hold, and two
    accounts read the same only when they are equal. On every account, vault amount and input
    slice, each function returns (no panic, no failed arithmetic check) and its answer reads as
    the specification of the same name: the bytes `encode` returns as their values, the input of
    `decode` as its byte values. -/
structure Refines (m : Model) : Prop where
  view_shaped : ∀ a, Shaped (m.view a)
  view_inj : ∀ a b, m.view a = m.view b → a = b
  free_user_atoms_total : ∀ a (vault : Std.U64),
    Interface.Refines m.code (m.free_user_atoms_total a vault) (·.val)
      (freeUserAtoms (m.view a) vault.val)
  validate_intrinsic : ∀ a,
    Interface.Refines m.code (m.validate_intrinsic a) (fun _ => ()) (validate (m.view a))
  encode : ∀ a,
    Interface.Refines m.code (m.encode a) (fun out => out.val.map (·.val)) (encode (m.view a))
  decode : ∀ input : Slice Std.U8,
    Interface.Refines m.code (m.decode input) m.view (decode (input.val.map (·.val)))

end Interface.MarginCodec
