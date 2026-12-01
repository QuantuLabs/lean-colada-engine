/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Interface.Bytes
public import Aeneas.Std.Array

/-!
# Interface of the extracted `session` conversions

The extracted `session` conversions `as_i64` (session.rs:341), `as_i64_u128` (session.rs:346)
and `legit_metric_values` (session.rs:308) at commit 8f7606dd: their signatures and what each
one returns. The trader account `TraderLegitState` is abstract, read through its fields.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.SessionMetrics

/-- `EngineError::InvalidAccountData`, as the error map of the Instance reads it. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- The eight metrics of `legit_metric_values`, in its order: the resolved cycle count, the
    qualifying basis, the terminal value and the loss (16-byte little-endian counters), the worst
    net return (an `i32`), the forced-liquidation and capital-impairment cycle counts, and the
    flags. Every value but the worst return must be below `2^63`; otherwise the answer is
    `InvalidAccountData`. -/
def metrics (count basis terminal loss : Nat) (worst : Int) (forced impaired flags : Nat) :
    Except Nat (List Int) :=
  if count < 2 ^ 63 ∧ basis < 2 ^ 63 ∧ terminal < 2 ^ 63 ∧ loss < 2 ^ 63 ∧ forced < 2 ^ 63 ∧
      impaired < 2 ^ 63 ∧ flags < 2 ^ 63 then
    .ok [count, basis, terminal, loss, worst, forced, impaired, flags]
  else .error INVALID_ACCOUNT_DATA

/-- The extracted functions, with an abstract error type `E` read through `code`, and the fields
    of `TraderLegitState` that `legit_metric_values` reads. -/
structure Model where
  E : Type
  code : E → Nat
  Legit : Type
  count : Legit → Std.U64
  basis : Legit → Array Std.U8 16#usize
  terminal : Legit → Array Std.U8 16#usize
  loss : Legit → Array Std.U8 16#usize
  worst : Legit → Std.I32
  forced : Legit → Std.U64
  impaired : Legit → Std.U64
  flags : Legit → Std.U64
  as_i64 : Std.U64 → Result (core.result.Result Std.I64 E)
  as_i64_u128 : Std.U128 → Result (core.result.Result Std.I64 E)
  legit_metric_values : Legit → Result (core.result.Result (Array Std.I64 8#usize) E)

/-- What each function returns, on every input: the conversions keep a value below `2^63` and
    refuse a larger one with `InvalidAccountData`; `legit_metric_values` returns `metrics` of the
    fields, the 16-byte counters read little-endian (`leNum`). -/
structure Refines (m : Model) : Prop where
  as_i64 : ∀ v : Std.U64, Interface.Refines m.code (m.as_i64 v) (·.val)
    (if v.val < 2 ^ 63 then .ok (v.val : Int) else .error INVALID_ACCOUNT_DATA)
  as_i64_u128 : ∀ v : Std.U128, Interface.Refines m.code (m.as_i64_u128 v) (·.val)
    (if v.val < 2 ^ 63 then .ok (v.val : Int) else .error INVALID_ACCOUNT_DATA)
  legit_metric_values : ∀ l : m.Legit,
    Interface.Refines m.code (m.legit_metric_values l) (fun a => a.val.map (·.val))
      (metrics (m.count l).val (leNum (m.basis l).val) (leNum (m.terminal l).val)
        (leNum (m.loss l).val) (m.worst l).val (m.forced l).val (m.impaired l).val
        (m.flags l).val)

end Interface.SessionMetrics
