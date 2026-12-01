/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Shared.RustCore.Basic

/-!
# Shared models of the `Option` methods of Rust `core::option`

Each method is a case analysis on the option. Its characterisation is one equation per
constructor (`None`, `Some`), each proved by `rfl`. A closure argument is called through the
`FnOnce` instance it comes with, so a model returns whatever the closure returns, failures
included.
-/

@[expose] public section

namespace RustCore

open Aeneas Aeneas.Std Result

/-- `Option::and_then`: "Returns `None` if the option is `None`, otherwise calls `f` with the
    wrapped value and returns the result." -/
def core.option.Option.and_then {T : Type _} {U : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F T (Option U)) (o : Option T) (f : F) :
    Result (Option U) :=
  match o with
  | none => ok none
  | some x => inst.call_once f x

/-- `Option::as_mut`: "Converts from `&mut Option<T>` to `Option<&mut T>`." The mutable borrow
    is the value with the function that writes the borrowed option back. -/
def core.option.Option.as_mut {T : Type _} (o : Option T) :
    Result ((Option T) × (Option T → Option T)) :=
  ok (o, fun o' => o')

/-- `Option::filter`: "Returns `None` if the option is `None`, otherwise calls `predicate` with
    the wrapped value and returns: `Some(t)` if `predicate` returns `true` (where `t` is the
    wrapped value), and `None` if `predicate` returns `false`." -/
def core.option.Option.filter {T : Type _} {P : Type _} (inst : core.ops.function.FnOnce P T Bool)
    (o : Option T) (p : P) : Result (Option T) :=
  match o with
  | none => ok none
  | some x => do
    let b ← inst.call_once p x
    if b then ok (some x) else ok none

/-- `Option::is_none_or`: "Returns `true` if the option is a `None` or the value inside of it
    matches a predicate." -/
def core.option.Option.is_none_or {T : Type _} {T1 : Type _}
    (inst : core.ops.function.FnOnce T1 T Bool) (o : Option T) (f : T1) : Result Bool :=
  match o with
  | none => ok true
  | some v => inst.call_once f v

/-- `Option::map_or`: "Returns the provided default result (if none), or applies a function to
    the contained value (if any)." -/
def core.option.Option.map_or {T : Type _} {U : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F T U) (o : Option T) (default : U) (f : F) : Result U :=
  match o with
  | none => ok default
  | some x => inst.call_once f x

/-- `Option::ok_or_else`: "Transforms the `Option<T>` into a `Result<T, E>`, mapping `Some(v)` to
    `Ok(v)` and `None` to `Err(err())`." -/
def core.option.Option.ok_or_else {T : Type _} {E : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F Unit E) (o : Option T) (f : F) :
    Result (core.result.Result T E) :=
  match o with
  | some v => ok (core.result.Result.Ok v)
  | none => do
    let e ← inst.call_once f ()
    ok (core.result.Result.Err e)

/-- `Option::or_else`: "Returns the option if it contains a value, otherwise calls `f` and
    returns the result." -/
def core.option.Option.or_else {T : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F Unit (Option T)) (o : Option T) (f : F) :
    Result (Option T) :=
  match o with
  | some x => ok (some x)
  | none => inst.call_once f ()

/-- `Option<Result<T, E>>::transpose`: "Transposes an `Option` of a `Result` into a `Result` of
    an `Option`. `None` will be mapped to `Ok(None)`. `Some(Ok(_))` and `Some(Err(_))` will be
    mapped to `Ok(Some(_))` and `Err(_)`." -/
def core.option.OptionResult.transpose {T : Type _} {E : Type _} :
    Option (core.result.Result T E) → Result (core.result.Result (Option T) E)
  | none => ok (.Ok none)
  | some (.Ok x) => ok (.Ok (some x))
  | some (.Err e) => ok (.Err e)

/-- `Option<&T>::copied`: "Maps an `Option<&T>` to an `Option<T>` by copying the contents of the
    option." A shared borrow is its value. -/
def core.option.OptionShared0T.copied {T : Type _} (_markerCopyInst : core.marker.Copy T)
    (o : Option T) : Result (Option T) :=
  ok o

/-- `impl Clone for Option<T>`: `None` clones to `None`, `Some(v)` to `Some(v.clone())`. -/
def core.option.Option.Insts.CoreCloneClone.clone {T : Type _} (inst : core.clone.Clone T) :
    Option T → Result (Option T)
  | none => ok none
  | some v => do
    let w ← inst.clone v
    ok (some w)

/-- `impl PartialEq for Option<T>` (derived): two options are equal when both are `None`, or both
    are `Some` with equal contents. -/
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type _}
    (cmpPartialEqInst : core.cmp.PartialEq T T) (a b : Option T) : Result Bool :=
  match a, b with
  | some x, some y => cmpPartialEqInst.eq x y
  | none, none => ok true
  | _, _ => ok false

/-- `impl FromResidual<Option<Infallible>> for Option<T>`: the `?` operator turns the residual
    `None` back into `None`. -/
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type _)
    (_ : Option Never) : Result (Option T) :=
  ok none

/-- `impl Try for Option<T>`, `branch`: `Some(v)` continues with `v`, `None` breaks with the
    residual `None`. -/
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} (o : Option T) :
    Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  match o with
  | some v => ok (.Continue v)
  | none => ok (.Break none)

/-- `bool::then_some`: "Returns `Some(t)` if the `bool` is `true`, or `None` otherwise." -/
def core.bool.Bool.then_some {T : Type _} (b : Bool) (t : T) : Result (Option T) :=
  ok (if b then some t else none)

/-! ## Characterisation: one equation per constructor -/

section
variable {T U E F P T1 : Type _}

theorem core.option.Option.and_then_none (inst : core.ops.function.FnOnce F T (Option U))
    (f : F) : core.option.Option.and_then inst none f = ok none := rfl
theorem core.option.Option.and_then_some (inst : core.ops.function.FnOnce F T (Option U)) (x : T)
    (f : F) : core.option.Option.and_then inst (some x) f = inst.call_once f x := rfl

theorem core.option.Option.as_mut_eq (o : Option T) :
    core.option.Option.as_mut o = ok (o, fun o' => o') := rfl

theorem core.option.Option.filter_none (inst : core.ops.function.FnOnce P T Bool) (p : P) :
    core.option.Option.filter inst none p = ok none := rfl
theorem core.option.Option.filter_some (inst : core.ops.function.FnOnce P T Bool) (x : T) (p : P) :
    core.option.Option.filter inst (some x) p =
      (do let b ← inst.call_once p x; if b then ok (some x) else ok none) := rfl
theorem core.option.Option.filter_some_ok (inst : core.ops.function.FnOnce P T Bool) (x : T)
    (p : P) (b : Bool) (h : inst.call_once p x = ok b) :
    core.option.Option.filter inst (some x) p = ok (if b then some x else none) := by
  rw [core.option.Option.filter_some, h]
  cases b <;> simp

theorem core.option.Option.is_none_or_none (inst : core.ops.function.FnOnce T1 T Bool) (f : T1) :
    core.option.Option.is_none_or inst none f = ok true := rfl
theorem core.option.Option.is_none_or_some (inst : core.ops.function.FnOnce T1 T Bool) (v : T)
    (f : T1) : core.option.Option.is_none_or inst (some v) f = inst.call_once f v := rfl

theorem core.option.Option.map_or_none (inst : core.ops.function.FnOnce F T U) (d : U) (f : F) :
    core.option.Option.map_or inst none d f = ok d := rfl
theorem core.option.Option.map_or_some (inst : core.ops.function.FnOnce F T U) (x : T) (d : U)
    (f : F) : core.option.Option.map_or inst (some x) d f = inst.call_once f x := rfl

theorem core.option.Option.ok_or_else_some (inst : core.ops.function.FnOnce F Unit E) (v : T)
    (f : F) : core.option.Option.ok_or_else inst (some v) f = ok (.Ok v) := rfl
theorem core.option.Option.ok_or_else_none (inst : core.ops.function.FnOnce F Unit E) (f : F) :
    core.option.Option.ok_or_else (T := T) inst none f =
      (do let e ← inst.call_once f (); ok (.Err e)) := rfl

theorem core.option.Option.or_else_some (inst : core.ops.function.FnOnce F Unit (Option T)) (x : T)
    (f : F) : core.option.Option.or_else inst (some x) f = ok (some x) := rfl
theorem core.option.Option.or_else_none (inst : core.ops.function.FnOnce F Unit (Option T))
    (f : F) : core.option.Option.or_else inst none f = inst.call_once f () := rfl

theorem core.option.OptionResult.transpose_none :
    core.option.OptionResult.transpose (T := T) (E := E) none = ok (.Ok none) := rfl
theorem core.option.OptionResult.transpose_ok (x : T) :
    core.option.OptionResult.transpose (E := E) (some (.Ok x)) = ok (.Ok (some x)) := rfl
theorem core.option.OptionResult.transpose_err (e : E) :
    core.option.OptionResult.transpose (T := T) (some (.Err e)) = ok (.Err e) := rfl

theorem core.option.OptionShared0T.copied_eq (inst : core.marker.Copy T) (o : Option T) :
    core.option.OptionShared0T.copied inst o = ok o := rfl

theorem core.option.Option.Insts.CoreCloneClone.clone_none (inst : core.clone.Clone T) :
    core.option.Option.Insts.CoreCloneClone.clone inst none = ok none := rfl
theorem core.option.Option.Insts.CoreCloneClone.clone_some (inst : core.clone.Clone T) (v : T) :
    core.option.Option.Insts.CoreCloneClone.clone inst (some v) =
      (do let w ← inst.clone v; ok (some w)) := rfl

theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_none_none
    (inst : core.cmp.PartialEq T T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq inst none none = ok true := rfl
theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_some
    (inst : core.cmp.PartialEq T T) (x y : T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq inst (some x) (some y) = inst.eq x y := rfl
theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_some_none
    (inst : core.cmp.PartialEq T T) (x : T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq inst (some x) none = ok false := rfl
theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_none_some
    (inst : core.cmp.PartialEq T T) (y : T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq inst none (some y) = ok false := rfl

theorem core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual_eq
    (r : Option Never) :
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual T r =
      ok none := rfl

theorem core.option.Option.Insts.CoreOpsTry_traitTry.branch_some (v : T) :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some v) = ok (.Continue v) := rfl
theorem core.option.Option.Insts.CoreOpsTry_traitTry.branch_none :
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (T := T) none = ok (.Break none) := rfl

theorem core.bool.Bool.then_some_true (t : T) : core.bool.Bool.then_some true t = ok (some t) :=
  rfl
theorem core.bool.Bool.then_some_false (t : T) : core.bool.Bool.then_some false t = ok none := rfl

end

/-! ## The other spellings found in the extractions, equal to the models above -/

theorem core.option.Option.Insts.CoreCmpPartialEqOption.eq_eq_alt {T : Type _}
    (inst : core.cmp.PartialEq T T) (a b : Option T) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq inst a b =
      match a, b with
      | none, none => ok true
      | some x, some y => inst.eq x y
      | some _, none => ok false
      | none, some _ => ok false := by
  cases a <;> cases b <;> rfl

/-! ## `Option::ok_or` on an `Option<&mut T>`, with its backward function

A function that takes a mutable borrow is translated with a backward function as well: it maps
the value given back through the result to the value written back into the borrowed option. The
characterisation is one equation per constructor, giving the result and the backward function. -/

/-- `Option::ok_or` on an `Option<&mut T>`: "Transforms the `Option<T>` into a `Result<T, E>`,
    mapping `Some(v)` to `Ok(v)` and `None` to `Err(err)`." Forward: the `ok_or` of the
    translator's library (`core.option.Option.ok_or`). Backward: `Ok v` gives back `Some v` when
    the option was `Some`; otherwise the option is given back unchanged. -/
def okOrBack {T E : Type _} (x : Option T) (e : E) :
    Result (core.result.Result T E × (core.result.Result T E → Option T)) := do
  let r ← core.option.Option.ok_or x e
  ok (r, fun r' => match x, r' with
    | some _, .Ok v => some v
    | _, _ => x)

/-- `okOrBack` on `Some v` returns `Ok v`; its backward function gives back `Some w` for `Ok w`
    and `Some v` for an `Err`. -/
theorem okOrBack_some {T E : Type _} (v : T) (e : E) :
    okOrBack (some v) e = ok (.Ok v, fun r' => match r' with
      | .Ok w => some w
      | .Err _ => some v) := by
  simp only [okOrBack, core.option.Option.ok_or_some, bind_ok]
  congr 2
  funext r'
  cases r' <;> rfl

/-- `okOrBack` on `None` returns `Err e`; its backward function gives back `None`. -/
theorem okOrBack_none {T E : Type _} (e : E) :
    okOrBack (none : Option T) e = ok (.Err e, fun _ => none) := by
  simp only [okOrBack, core.option.Option.ok_or_none, bind_ok]

end RustCore
