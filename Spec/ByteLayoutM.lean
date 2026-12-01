/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of the bytes of an account as plain numbers

Bytes of an account as plain numbers, for the hand specifications of the account codecs of
`state/accounts.rs` (`Spec/MarginCodecM.lean`, `Spec/BucketCodecM.lean`): little-endian lists,
ranges of bytes, and the write of a range in place. Plain Lean, no extracted code.
-/

@[expose] public section

namespace Spec.ByteLayoutM

/-- The `n` little-endian bytes of `v`, least significant first (`v` taken modulo `256^n`). -/
def le : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => v % 256 :: le n (v / 256)

/-- The little-endian value of a list of byte values, first byte least significant. -/
def leValue : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leValue bs

/-- An `i64` as its 64 bits (two's complement). -/
def i64Bits (x : Int) : Nat := (x % 2 ^ 64).toNat

/-- The `i64` of 64 bits (two's complement). -/
def i64Of (v : Nat) : Int := if v < 2 ^ 63 then v else (v : Int) - 2 ^ 64

/-- The bytes `i..j` of `b`. -/
def bytes (b : List Nat) (i j : Nat) : List Nat := (b.drop i).take (j - i)

/-- The byte at `i` (0 past the end). -/
def byte (b : List Nat) (i : Nat) : Nat := b.getD i 0

/-- `b` with the bytes `v` written from offset `i` (a `copy_from_slice` on a range). -/
def write (b : List Nat) (i : Nat) (v : List Nat) : List Nat :=
  b.take i ++ v ++ b.drop (i + v.length)

/-- A list of byte values. -/
def Bytes (b : List Nat) : Prop := ∀ x ∈ b, x < 256

end Spec.ByteLayoutM
