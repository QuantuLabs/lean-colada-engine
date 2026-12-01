/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.CloseExit
public import Aeneas.Std.Array

/-!
# Interface of two extracted exit-path functions of `accounting/close.rs`

Interface of two extracted exit-path functions of `accounting/close.rs`, programs/engine at
commit d8a4d29f: `decrease_remaining_allocated_atoms` (close.rs:455) and `degraded_close_price`
(close.rs:806). The position is abstract, read through its allocated atoms and signed size.
`degraded_close_price` calls the secure fill `secure::checked_secure_fill` (secure.rs:98), kept
opaque at extraction: the statements on a call with a reference take what the secure fill
returns as a hypothesis. What each function returns is stated against `Spec/CloseExit.lean`,
an `EngineError` read as its code (`Custom(n)` as `n`, `InvalidArgument` as `2^32`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CloseExit
open RealSpec.CloseExit (DegErr remaining price)

/-- The `EngineError` code of each error of `degraded_close_price`: `Custom` of
    `ColadaError::Overflow` (12) and `ExecutionBoundsExceeded` (36). -/
def degCode : DegErr → Nat
  | .overflow => 12
  | .boundsExceeded => 36

/-- An optional answer read as an `Except`: `none` as the error code `c`. -/
def optE {α : Type} (c : Nat) : Option α → Except Nat α
  | none => .error c
  | some v => .ok v

/-- The extracted functions; the position `Pos`, read through its allocated atoms and its signed
    size; the secure fill and its error type `ME`. -/
structure Model where
  E : Type
  code : E → Nat
  Pos : Type
  allocated : Pos → Std.U64
  size : Pos → Std.I64
  ME : Type
  secure_fill : Std.U64 → Std.U64 → Std.U128 → Bool → Result (core.result.Result Std.U64 ME)
  decrease_remaining_allocated_atoms : Pos → Std.U64 → Result (core.result.Result Std.U64 E)
  degraded_close_price : Std.U64 → Std.U64 → Array Std.U64 3#usize → Option Std.U128 → Bool →
    Std.U64 → Bool → Result (core.result.Result (Std.U64 × Std.U64) E)

/-- On every input, `decrease_remaining_allocated_atoms` returns and reads as `remaining` on the
    allocation and the absolute size (`InvalidArgument` for `none`); `degraded_close_price` on the
    carried band `[lower, point, upper]` returns and reads as `price` with the quote as the fill
    without a reference, and with a reference, whatever the secure fill answers at the quote, the
    carried point and the reference: its value when it answers one, no fill when it refuses. -/
structure Refines (m : Model) : Prop where
  decrease : ∀ p r, Interface.Refines m.code (m.decrease_remaining_allocated_atoms p r) (·.val)
    (optE (2 ^ 32) (remaining (m.allocated p).val (m.size p).val.natAbs r.val))
  degraded_no_reference : ∀ q b c lo pt up buy lim rec, c.val = [lo, pt, up] →
    Interface.Refines m.code (m.degraded_close_price q b c none buy lim rec)
      (fun r => (r.1.val, r.2.val))
      ((price b.val lo.val up.val (some q.val) buy lim.val rec).mapError degCode)
  degraded_fill : ∀ q b c lo pt up ref buy lim rec f, c.val = [lo, pt, up] →
    m.secure_fill q pt ref buy = ok (.Ok f) →
    Interface.Refines m.code (m.degraded_close_price q b c (some ref) buy lim rec)
      (fun r => (r.1.val, r.2.val))
      ((price b.val lo.val up.val (some f.val) buy lim.val rec).mapError degCode)
  degraded_fill_refused : ∀ q b c lo pt up ref buy lim rec e, c.val = [lo, pt, up] →
    m.secure_fill q pt ref buy = ok (.Err e) →
    Interface.Refines m.code (m.degraded_close_price q b c (some ref) buy lim rec)
      (fun r => (r.1.val, r.2.val))
      ((price b.val lo.val up.val none buy lim.val rec).mapError degCode)

end Interface.CloseExit
