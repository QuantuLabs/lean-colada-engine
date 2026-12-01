/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Aeneas.Std.Slice

/-!
# Bytes read as numbers, for the interfaces of the byte readers

Bytes read as numbers, for the Interface files of the byte readers. `leNum` is the little-endian
value of a list of bytes, first byte least significant. `ReadsAt` is the reading of a checked
reader: it returns the `n` bytes at an offset when they are inside the data, else an error.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface

/-- The little-endian value of a list of byte values, first byte least significant. -/
def leValue : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leValue bs

/-- The little-endian value of a list of bytes. -/
def leNum (l : List Std.U8) : Nat := leValue (l.map (·.val))

/-- A checked reader `x` of the `n` bytes at `off` in `data`: it returns (never panics) `read` of
    those bytes, through `f`, when they are inside the data, and the error code `c` otherwise. -/
def ReadsAt {T E V : Type} (code : E → Nat) (f : T → V) (read : List Std.U8 → V) (n : Nat)
    (data : Slice Std.U8) (off : Std.Usize) (x : Result (core.result.Result T E)) (c : Nat) :
    Prop :=
  Refines code x f
    (if off.val + n ≤ data.val.length then .ok (read (data.val.slice off.val (off.val + n)))
     else .error c)

namespace ReadsAt
variable {T E V : Type} {code : E → Nat} {f : T → V} {read : List Std.U8 → V} {n : Nat}
  {data : Slice Std.U8} {off : Std.Usize} {x : Result (core.result.Result T E)} {c : Nat}

theorem fits (h : ReadsAt code f read n data off x c) (hf : off.val + n ≤ data.val.length) :
    ∃ v, x = ok (.Ok v) ∧ f v = read (data.val.slice off.val (off.val + n)) :=
  Refines.spec_ok h (ite_eq_left hf)

theorem short (h : ReadsAt code f read n data off x c) (hs : data.val.length < off.val + n) :
    ∃ e, x = ok (.Err e) ∧ code e = c :=
  Refines.spec_err h (ite_eq_right (by omega))

end ReadsAt
end Interface
