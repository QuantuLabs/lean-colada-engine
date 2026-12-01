/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of the byte writers of `state/accounts.rs`

Specification of the byte writers, readers and checks of `state/accounts.rs` that the account
encoders and decoders call, at the program candidate d8a4d29f: the bytes a writer puts at an
offset (`leBytes`, a number as little-endian bytes; `twos`, a signed number as its two's
complement), what a sequence of writes leaves in the output when one of them does not fit
(`putAll`), the signed value of little-endian bytes (`signed`), and the two checks
`require_zero` (`requireZero`) and `decode_header` (`decodeHeader`). Bytes are their values. A
refusal is the code of its error.
-/

@[expose] public section

namespace RealSpec.AccountsWrite

/-- `InvalidAccountData`. -/
def INVALID_DATA : Nat := 2 ^ 32 + 2

/-- The little-endian value of a list of bytes, first byte least significant. -/
def leValue : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leValue bs

/-- The `n` little-endian bytes of `x % 256 ^ n`, first byte least significant. -/
def leBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % 256 :: leBytes n (x / 256)

/-- A signed number as the number its `bits` bits make in two's complement (`x mod 2 ^ bits`). -/
def twos (bits : Nat) (x : Int) : Nat := (x % (2 ^ bits : Int)).toNat

/-- The signed number whose `bits` bits in two's complement make the number `x < 2 ^ bits`. -/
def signed (bits x : Nat) : Int := if 2 * x < 2 ^ bits then (x : Int) else (x : Int) - 2 ^ bits

/-- `out` with the bytes `w` at `off`: the bytes of `out` before `off`, then `w`, then the bytes
    of `out` after the `w.length` bytes at `off`. -/
def put (out : List Nat) (off : Nat) (w : List Nat) : List Nat :=
  out.take off ++ w ++ out.drop (off + w.length)

/-- The pieces `(offset, bytes)` written in order into `out`, stopping at the first piece that
    does not fit inside `out`: whether every piece was written, and the bytes after the pieces
    written. -/
def putAll : List (Nat × List Nat) → List Nat → Bool × List Nat
  | [], out => (true, out)
  | (o, w) :: ps, out => if o + w.length ≤ out.length then putAll ps (put out o w) else (false, out)

/-- `write_u192`: limb `i` of the number (least significant first) as 8 little-endian bytes at
    `off + 8 i`, in the order of the limbs. -/
def limbPieces (off : Nat) (limbs : List Nat) : List (Nat × List Nat) :=
  limbs.mapIdx fun i l => (off + 8 * i, leBytes 8 l)

/-- `encode_header`: the 8-byte magic at 0, the layout version 1 at 8, the domain at 9 and the
    bump at 10, in this order. -/
def headerPieces (magic : List Nat) (domain bump : Nat) : List (Nat × List Nat) :=
  [(0, magic), (8, [1]), (9, [domain]), (10, [bump])]

/-- `encode_prefix`: the market at 16, the incarnation as 8 bytes at 48, the descriptor at 56 and
    the descriptor hash at 88, in this order. -/
def prefixPieces (market : List Nat) (incarnation : Nat) (descriptor hash : List Nat) :
    List (Nat × List Nat) :=
  [(16, market), (48, leBytes 8 incarnation), (56, descriptor), (88, hash)]

/-- `require_zero input start end`: accepted when `start ≤ end ≤ input.length` and the bytes from
    `start` to `end` are all zero; refused with `InvalidAccountData` otherwise. -/
def requireZero (input : List Nat) (start stop : Nat) : Except Nat Unit :=
  if start ≤ stop ∧ stop ≤ input.length ∧ ((input.drop start).take (stop - start)).all (· == 0)
  then .ok () else .error INVALID_DATA

/-- `decode_header input len magic`: accepted when the input has `len` bytes, its first 8 bytes
    are the magic and its byte 8 is the layout version 1; refused with `InvalidAccountData`
    otherwise (also when the input has fewer than 9 bytes). -/
def decodeHeader (input : List Nat) (len : Nat) (magic : List Nat) : Except Nat Unit :=
  if input.length = len ∧ input.take 9 = magic ++ [1] then .ok () else .error INVALID_DATA

end RealSpec.AccountsWrite
