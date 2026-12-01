/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Shared.RustCore.Basic

/-!
# Shared models of the `Result` methods of Rust `core::result`

Each method is a case analysis on the result. Its characterisation is one equation per
constructor (`Ok`, `Err`), each proved by `rfl`.
-/

@[expose] public section

namespace RustCore

open Aeneas Aeneas.Std Result

/-- `Result::and_then`: "Calls `op` if the result is `Ok`, otherwise returns the `Err` value of
    `self`." -/
def core.result.Result.and_then {T : Type _} {E : Type _} {U : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F T (core.result.Result U E)) (r : core.result.Result T E)
    (f : F) : Result (core.result.Result U E) :=
  match r with
  | .Ok x => inst.call_once f x
  | .Err e => .ok (.Err e)

/-- `Result::is_err`: "Returns `true` if the result is `Err`." -/
def core.result.Result.is_err {T : Type _} {E : Type _} (r : core.result.Result T E) :
    Result Bool :=
  match r with
  | .Ok _ => .ok false
  | .Err _ => .ok true

/-- `Result::is_ok_and`: "Returns `true` if the result is `Ok` and the value inside of it matches
    a predicate." -/
def core.result.Result.is_ok_and {T : Type _} {E : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F T Bool) (r : core.result.Result T E) (f : F) :
    Result Bool :=
  match r with
  | .Ok x => inst.call_once f x
  | .Err _ => .ok false

/-- `Result::map_or`: "Returns the provided default (if `Err`), or applies a function to the
    contained value (if `Ok`)." -/
def core.result.Result.map_or {T : Type _} {E : Type _} {U : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F T U) (r : core.result.Result T E) (default : U) (f : F) :
    Result U :=
  match r with
  | .Ok x => inst.call_once f x
  | .Err _ => .ok default

/-- `Result::ok`: "Converts from `Result<T, E>` to `Option<T>`. Converts `self` into an
    `Option<T>`, consuming `self`, and discarding the error, if any." -/
def core.result.Result.ok {T : Type _} {E : Type _} (r : core.result.Result T E) :
    Result (Option T) :=
  match r with
  | .Ok x => .ok (some x)
  | .Err _ => .ok none

/-- `Result::or`: "Returns `res` if the result is `Err`, otherwise returns the `Ok` value of
    `self`." -/
def core.result.Result.or {T : Type _} {E : Type _} {F : Type _} (r : core.result.Result T E)
    (res : core.result.Result T F) : Result (core.result.Result T F) :=
  match r with
  | .Ok v => .ok (.Ok v)
  | .Err _ => .ok res

/-- `Result::unwrap_or_else`: "Returns the contained `Ok` value or computes it from a closure." -/
def core.result.Result.unwrap_or_else {T : Type _} {E : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F E T) (r : core.result.Result T E) (f : F) : Result T :=
  match r with
  | .Ok v => .ok v
  | .Err e => inst.call_once f e

/-! ## Characterisation: one equation per constructor -/

section
variable {T E U F : Type _}

theorem core.result.Result.and_then_ok
    (inst : core.ops.function.FnOnce F T (core.result.Result U E)) (x : T) (f : F) :
    core.result.Result.and_then inst (.Ok x) f = inst.call_once f x := rfl
theorem core.result.Result.and_then_err
    (inst : core.ops.function.FnOnce F T (core.result.Result U E)) (e : E) (f : F) :
    core.result.Result.and_then inst (.Err e) f = .ok (.Err e) := rfl

theorem core.result.Result.is_err_ok (x : T) :
    core.result.Result.is_err (E := E) (.Ok x) = .ok false := rfl
theorem core.result.Result.is_err_err (e : E) :
    core.result.Result.is_err (T := T) (.Err e) = .ok true := rfl

theorem core.result.Result.is_ok_and_ok (inst : core.ops.function.FnOnce F T Bool) (x : T) (f : F) :
    core.result.Result.is_ok_and (E := E) inst (.Ok x) f = inst.call_once f x := rfl
theorem core.result.Result.is_ok_and_err (inst : core.ops.function.FnOnce F T Bool) (e : E)
    (f : F) : core.result.Result.is_ok_and inst (.Err e) f = .ok false := rfl

theorem core.result.Result.map_or_ok (inst : core.ops.function.FnOnce F T U) (x : T) (d : U)
    (f : F) : core.result.Result.map_or (E := E) inst (.Ok x) d f = inst.call_once f x := rfl
theorem core.result.Result.map_or_err (inst : core.ops.function.FnOnce F T U) (e : E) (d : U)
    (f : F) : core.result.Result.map_or inst (.Err e) d f = .ok d := rfl

theorem core.result.Result.ok_ok (x : T) :
    core.result.Result.ok (E := E) (.Ok x) = .ok (some x) := rfl
theorem core.result.Result.ok_err (e : E) :
    core.result.Result.ok (T := T) (.Err e) = .ok none := rfl

theorem core.result.Result.or_ok (v : T) (res : core.result.Result T F) :
    core.result.Result.or (E := E) (.Ok v) res = .ok (.Ok v) := rfl
theorem core.result.Result.or_err (e : E) (res : core.result.Result T F) :
    core.result.Result.or (.Err e) res = .ok res := rfl

theorem core.result.Result.unwrap_or_else_ok (inst : core.ops.function.FnOnce F E T) (v : T)
    (f : F) : core.result.Result.unwrap_or_else inst (.Ok v) f = .ok v := rfl
theorem core.result.Result.unwrap_or_else_err (inst : core.ops.function.FnOnce F E T) (e : E)
    (f : F) : core.result.Result.unwrap_or_else inst (.Err e) f = inst.call_once f e := rfl

end

/-! ## `Try::branch` on a `Result<&mut T, E>`, with its backward function

A function that takes a mutable borrow is translated with a backward function as well: it maps
the value given back through the control flow to the value written back into the borrowed
result. The characterisation is one equation per constructor, giving the result and the
backward function. -/

/-- `Try::branch` on a `Result<&mut T, E>` (the `?` operator): "Used in `?` to decide whether the
    operator should produce a value (because this returned `ControlFlow::Continue`) or propagate a
    value back to the caller (because this returned `ControlFlow::Break`)." Forward: the `branch`
    of the translator's library (`Ok v` to `Continue v`, `Err e` to `Break (Err e)`). Backward:
    `Continue v` gives back `Ok v` when the result was `Ok`; otherwise the result is given back
    unchanged. -/
def branchBack {T E : Type _} (r : core.result.Result T E) :
    Result (core.ops.control_flow.ControlFlow (core.result.Result Never E) T ×
      (core.ops.control_flow.ControlFlow (core.result.Result Never E) T →
        core.result.Result T E)) := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  ok (cf, fun cf' => match r, cf' with
    | .Ok _, .Continue v => .Ok v
    | _, _ => r)

/-- `branchBack` on `Ok v` returns `Continue v`; its backward function gives back `Ok w` for
    `Continue w` and `Ok v` for a `Break`. -/
theorem branchBack_ok {T E : Type _} (v : T) :
    branchBack (.Ok v : core.result.Result T E) = ok (.Continue v, fun cf' => match cf' with
      | .Continue w => .Ok w
      | .Break _ => .Ok v) := by
  simp only [branchBack, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  congr 2
  funext cf'
  cases cf' <;> rfl

/-- `branchBack` on `Err e` returns `Break (Err e)`; its backward function gives back `Err e`. -/
theorem branchBack_err {T E : Type _} (e : E) :
    branchBack (.Err e : core.result.Result T E) = ok (.Break (.Err e), fun _ => .Err e) := by
  simp only [branchBack, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

end RustCore
