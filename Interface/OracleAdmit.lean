/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Aeneas.Std.Array

/-!
# Interface of the extracted admission readers of `oracle/caps.rs` and `oracle/admission.rs`

Interface of the extracted admission readers of `oracle/caps.rs` and `oracle/admission.rs`,
programs/engine at commit 8f7606dd: `caps::read`, `u64a`, `u128a`, `zero`, `bad` and
`canonical_ticker`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleAdmit

/-- `EngineError::InvalidInstructionData`, a built-in variant, read as `2^32 + 1`. -/
def INVALID_INSTRUCTION_DATA : Nat := 2 ^ 32 + 1
/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- An ASCII uppercase letter or an ASCII digit. -/
def tickerChar (x : Std.U8) : Bool :=
  decide (65 ≤ x.val ∧ x.val ≤ 90) || decide (48 ≤ x.val ∧ x.val ≤ 57)

/-- The rule of `canonical_ticker` (admission.rs:119) on the account bytes: kind 0 (u32 at 12..16)
    has 12 zero bytes at 313..325; kind 1 has either a length `n` of 1 to 11 at 313, `n` letters
    or digits at 314.. and zeros up to 325, or 12 letters or digits at 313..325; any other kind
    is refused. -/
def tickerOk (l : List Std.U8) : Bool :=
  if leNum (l.slice 12 16) = 0 then (l.slice 313 325).all (fun x => decide (x = 0#u8))
  else if leNum (l.slice 12 16) = 1 then
    (if 1 ≤ (l[313]!).val ∧ (l[313]!).val ≤ 11 then
      (l.slice 314 (314 + (l[313]!).val)).all tickerChar &&
        (l.slice (314 + (l[313]!).val) 325).all (fun x => decide (x = 0#u8))
    else (l.slice 313 325).all tickerChar)
  else false

/-- The extracted functions, with the error type of the extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  read : (N : Std.Usize) → Slice Std.U8 → Std.Usize → Result (core.result.Result (Array Std.U8 N) E)
  u64a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U64 E)
  u128a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U128 E)
  zero : Slice Std.U8 → Std.Usize → Std.Usize → Result Bool
  bad : Result E
  canonical_ticker : Slice Std.U8 → Result Bool

/-- On every input: the three readers return (never panic) the bytes at the offset, or their
    little-endian value, when they are inside the data, and `InvalidInstructionData` otherwise;
    `zero` says whether the range is inside the data and all zero; `bad` is
    `InvalidAccountData`; on every account of at least 325 bytes, `canonical_ticker` is
    `tickerOk` of its bytes. -/
structure Refines (m : Model) : Prop where
  read : ∀ (N : Std.Usize) data p,
    ReadsAt m.code (·.val) id N.val data p (m.read N data p) INVALID_INSTRUCTION_DATA
  u64a : ∀ x p, ReadsAt m.code (·.val) leNum 8 x p (m.u64a x p) INVALID_INSTRUCTION_DATA
  u128a : ∀ x p, ReadsAt m.code (·.val) leNum 16 x p (m.u128a x p) INVALID_INSTRUCTION_DATA
  zero : ∀ (data : Slice Std.U8) (off w : Std.Usize), off.val + w.val ≤ Usize.max →
    m.zero data off w = ok (decide (off.val + w.val ≤ data.val.length) &&
      (data.val.slice off.val (off.val + w.val)).all (fun x => decide (x = 0#u8)))
  bad : ∃ e, m.bad = ok e ∧ m.code e = INVALID_ACCOUNT_DATA
  canonical_ticker : ∀ data : Slice Std.U8, 325 ≤ data.val.length →
    m.canonical_ticker data = ok (tickerOk data.val)

end Interface.OracleAdmit
