/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.U256
public import Spec.ConvertWideM
public import Spec.SecureFillM

/-!
# Interface of the `convert` functions that go through `U256`

The `convert` functions of the program candidate d8a4d29f that go through `U256`, and the two
secure fills: `compose_confidence_bps` (convert.rs:17), `quote_e6_floor_wide` (convert.rs:106),
`atom_ratio_wide` (convert.rs:122), `atoms_debit_ceil_wide` (convert.rs:142),
`atoms_payout_floor_wide` (convert.rs:151), `credited_quote_e6_wide` (convert.rs:160),
`cap_quote_wide` (convert.rs:172), `open_pre_haircut_requirement` (convert.rs:183),
`final_debit_partition` (convert.rs:208), `secure::secure_fill` (secure.rs:74) and
`secure::checked_secure_fill` (secure.rs:98). Their signatures as Aeneas gives them, and what
each one returns on every input, stated against `Spec/ConvertM.lean`, `Spec/ConvertWideM.lean`
and `Spec/SecureFillM.lean`. A `U256` is its four 64-bit limbs in increasing significance, worth
`Interface.U256.value`; a `MathError` is read as `ColadaEngineM.MathError`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.ConvertWide
open ColadaEngineM ColadaEngineM.Convert RealSpec.ConvertWide RealSpec.SecureFillM
open Interface.U256 (value)

/-- A `U256`: four 64-bit limbs in increasing significance. -/
abbrev W := Array Std.U64 4#usize

/-- The extracted functions; the error type `ME`, read as `MathError` through `math`; the fields of
    `PriceBoundsQ64`, `OpenRequirement` and `FinalDebitPartition`. -/
structure Model where
  ME : Type
  math : ME → MathError
  PB : Type
  p_lo : PB → Std.U128
  p_hi : PB → Std.U128
  OR : Type
  required_pre_haircut_quote_e6_wide : OR → W
  required_allocation_atoms : OR → Std.U64
  FD : Type
  theoretical_debit_atoms_wide : FD → W
  debited_atoms : FD → Std.U64
  covered_loss_quote_e6 : FD → Std.U64
  uncovered_loss_quote_e6 : FD → Std.U64
  compose_confidence_bps : Std.U128 → Std.U128 → Std.U128 →
    Result (core.result.Result Std.U16 ME)
  quote_e6_floor_wide : Std.U64 → Std.U128 → Std.U8 → Result (core.result.Result W ME)
  atom_ratio_wide : W → Std.U128 → Std.U8 → Result (core.result.Result (W × W) ME)
  atoms_debit_ceil_wide : W → Std.U128 → Std.U8 → Result (core.result.Result W ME)
  atoms_payout_floor_wide : W → Std.U128 → Std.U8 → Result (core.result.Result W ME)
  credited_quote_e6_wide : Std.U64 → Std.U128 → Std.U8 → Result (core.result.Result W ME)
  cap_quote_wide : W → Std.U64 → Result Std.U64
  open_pre_haircut_requirement : Std.U64 → PB → Std.U8 → Std.U64 →
    Result (core.result.Result OR ME)
  final_debit_partition : Std.U64 → PB → Std.U8 → Std.U64 → Result (core.result.Result FD ME)
  secure_fill : Std.U64 → Std.U64 → Std.U128 → Bool → Result Std.U64
  checked_secure_fill : Std.U64 → Std.U64 → Std.U128 → Bool →
    Result (core.result.Result Std.U64 ME)

/-- A Rust `Result<T, MathError>` read as an `Except`, the `Ok` value through `f`. -/
def Model.read (m : Model) {T V : Type} (f : T → V) :
    core.result.Result T m.ME → Except MathError V
  | .Ok x => .ok (f x)
  | .Err e => .error (m.math e)

/-- A `PriceBoundsQ64` read through its two fields. -/
def Model.bounds (m : Model) (b : m.PB) : PriceBoundsQ64 := ⟨(m.p_lo b).val, (m.p_hi b).val⟩

/-- An `OpenRequirement` read through its two fields. -/
def Model.openReq (m : Model) (o : m.OR) : OpenRequirement :=
  ⟨value (m.required_pre_haircut_quote_e6_wide o), (m.required_allocation_atoms o).val⟩

/-- A `FinalDebitPartition` read through its four fields. -/
def Model.partition (m : Model) (f : m.FD) : FinalDebitPartition :=
  ⟨value (m.theoretical_debit_atoms_wide f), (m.debited_atoms f).val,
    (m.covered_loss_quote_e6 f).val, (m.uncovered_loss_quote_e6 f).val⟩

/-- On every input, each function returns (no panic, no failed arithmetic check) and its Rust
    result reads as the specification of the same name; `MathError` is read one to one. -/
structure Refines (m : Model) : Prop where
  compose_confidence_bps : ∀ (point lower upper : Std.U128), ∃ x,
    m.compose_confidence_bps point lower upper = ok x ∧
      m.read (·.val) x = composeConfidence point.val lower.val upper.val
  quote_e6_floor_wide : ∀ (atoms : Std.U64) (p : Std.U128) (d : Std.U8), ∃ x,
    m.quote_e6_floor_wide atoms p d = ok x ∧
      m.read value x = quoteE6FloorWide atoms.val p.val d.val
  atom_ratio_wide : ∀ (q : W) (p : Std.U128) (d : Std.U8), ∃ x,
    m.atom_ratio_wide q p d = ok x ∧
      m.read (fun r => (value r.1, value r.2)) x = atomRatioWide (value q) p.val d.val
  atoms_debit_ceil_wide : ∀ (q : W) (p : Std.U128) (d : Std.U8), ∃ x,
    m.atoms_debit_ceil_wide q p d = ok x ∧
      m.read value x = atomsDebitCeilWide (value q) p.val d.val
  atoms_payout_floor_wide : ∀ (q : W) (p : Std.U128) (d : Std.U8), ∃ x,
    m.atoms_payout_floor_wide q p d = ok x ∧
      m.read value x = atomsPayoutFloorWide (value q) p.val d.val
  credited_quote_e6_wide : ∀ (atoms : Std.U64) (p : Std.U128) (d : Std.U8), ∃ x,
    m.credited_quote_e6_wide atoms p d = ok x ∧
      m.read value x = creditedQuoteE6Wide atoms.val p.val d.val
  cap_quote_wide : ∀ (v : W) (cap : Std.U64), ∃ c,
    m.cap_quote_wide v cap = ok c ∧ c.val = capQuoteWide (value v) cap.val
  open_pre_haircut_requirement : ∀ (im : Std.U64) (pr : m.PB) (d : Std.U8) (free : Std.U64), ∃ x,
    m.open_pre_haircut_requirement im pr d free = ok x ∧
      m.read m.openReq x = openPreHaircutRequirement im.val (m.bounds pr) d.val free.val
  final_debit_partition : ∀ (loss : Std.U64) (pr : m.PB) (d : Std.U8) (eligible : Std.U64), ∃ x,
    m.final_debit_partition loss pr d eligible = ok x ∧
      m.read m.partition x = finalDebitPartition loss.val (m.bounds pr) d.val eligible.val
  secure_fill : ∀ (x p : Std.U64) (ref : Std.U128) (buy : Bool), ∃ w,
    m.secure_fill x p ref buy = ok w ∧ w.val = fill x.val p.val ref.val buy
  checked_secure_fill : ∀ (x p : Std.U64) (ref : Std.U128) (buy : Bool), ∃ r,
    m.checked_secure_fill x p ref buy = ok r ∧
      m.read (·.val) r = checkedFill x.val p.val ref.val buy
  math_inj : ∀ a b, m.math a = m.math b → a = b

end Interface.ConvertWide
