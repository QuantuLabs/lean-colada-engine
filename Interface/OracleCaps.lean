/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Aeneas.Std.Array
public import Spec.OracleCaps

/-!
# Interface of the extracted readers, caps and leg supports of `oracle::caps`

Interface of the extracted readers, caps and leg supports of `oracle::caps`
(programs/engine/src/oracle/caps.rs, engine tree d8a4d29f): `u16a`, `u64a`, `i64a`, `u128a`,
`bad`, `live_cap_mode`, `live_point_market_cap`, `secure_caps`, `point_caps`, `span` and `meet`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleCaps

/-- `EngineError::InvalidInstructionData`, a built-in variant, read as `2^32 + 1`. -/
def INVALID_INSTRUCTION_DATA : Nat := 2 ^ 32 + 1
/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- A leg support of the extraction read with numbers. -/
def supp (a : Option (Std.U32 × Std.U32)) : Spec.OracleCaps.Support :=
  a.map (fun p => (p.1.val, p.2.val))

/-- An answer of a specification that refuses with `InvalidAccountData`, read as `Except`. -/
def orBad {V : Type} : Option V → Except Nat V
  | some v => .ok v
  | none => .error INVALID_ACCOUNT_DATA

/-- The extracted functions, with the error type of the extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  u16a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U16 E)
  u64a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U64 E)
  i64a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.I64 E)
  u128a : Slice Std.U8 → Std.Usize → Result (core.result.Result Std.U128 E)
  bad : Result E
  live_cap_mode : Std.U8 → Result Bool
  live_point_market_cap : Std.U128 → Result Std.U128
  secure_caps : Std.U128 → Result (Std.U128 × Std.U128)
  point_caps : Std.U128 → Bool → Result (Std.U128 × Std.U128)
  span : Std.I64 → Std.I64 → Result (core.result.Result (Std.U32 × Std.U32) E)
  meet : Option (Std.U32 × Std.U32) → Option (Std.U32 × Std.U32) →
    Result (Option (Std.U32 × Std.U32))

/-- On every input: the four readers return (never panic) the little-endian value of the 2, 8, 8
    or 16 bytes at the offset when they are inside the data (the bit pattern for `i64a`), and
    `InvalidInstructionData` otherwise; `bad` is `InvalidAccountData`; the caps, `span` and `meet`
    return (never panic, never fail an arithmetic check) their specification in
    `Spec/OracleCaps.lean`. -/
structure Refines (m : Model) : Prop where
  u16a : ∀ x p, ReadsAt m.code (·.val) leNum 2 x p (m.u16a x p) INVALID_INSTRUCTION_DATA
  u64a : ∀ x p, ReadsAt m.code (·.val) leNum 8 x p (m.u64a x p) INVALID_INSTRUCTION_DATA
  i64a : ∀ x p, ReadsAt m.code (·.bv.toNat) leNum 8 x p (m.i64a x p) INVALID_INSTRUCTION_DATA
  u128a : ∀ x p, ReadsAt m.code (·.val) leNum 16 x p (m.u128a x p) INVALID_INSTRUCTION_DATA
  bad : ∃ e, m.bad = ok e ∧ m.code e = INVALID_ACCOUNT_DATA
  live_cap_mode : ∀ mode : Std.U8,
    m.live_cap_mode mode = ok (Spec.OracleCaps.liveCapMode mode.val)
  live_point_market_cap : ∀ d : Std.U128,
    ∃ y, m.live_point_market_cap d = ok y ∧ y.val = Spec.OracleCaps.livePointMarketCap d.val
  secure_caps : ∀ f : Std.U128,
    ∃ a b, m.secure_caps f = ok (a, b) ∧ (a.val, b.val) = Spec.OracleCaps.secureCaps f.val
  point_caps : ∀ (f : Std.U128) (lift : Bool),
    ∃ a b, m.point_caps f lift = ok (a, b) ∧
      (a.val, b.val) = Spec.OracleCaps.pointCaps f.val lift
  span : ∀ start stop : Std.I64,
    Interface.Refines m.code (m.span start stop) (fun p => (p.1.val, p.2.val))
      (orBad (Spec.OracleCaps.span start.val stop.val))
  meet : ∀ a b : Option (Std.U32 × Std.U32),
    ∃ c, m.meet a b = ok c ∧ supp c = Spec.OracleCaps.meet (supp a) (supp b)

end Interface.OracleCaps
