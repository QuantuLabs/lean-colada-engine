/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Pnl
public import Spec.FundingRevM

/-!
# Interface of the funding functions of `funding.rs` and `num/i128.rs`

The funding functions of `funding.rs` and `num/i128.rs` at commit 8f7606dd (`8f7606dd` of the
Colada program repository; their extraction is the same at 006d4f53, and their source is the
same at 3131d3ec): `num::i128::div_i128_trunc_toward_zero` (num/i128.rs:4),
`funding::clamp_funding_premium_q32` (funding.rs:21), `funding_rate_q64_64_from_premium_q32`
(funding.rs:34), `funding_index_step_q64_64` (funding.rs:46) and `execution_funding_revision`
(funding.rs:129). Their signatures as Aeneas gives them, and what they return, stated against
`Spec/FundingM.lean` and `Spec/FundingRevM.lean`, the errors of the specifications read as the
codes of `EngineError`. `div_i128_floor` and `funding_pnl_for_signed_size_values` are stated in
`Interface/Pnl.lean`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Funding
open ColadaEngineM.Funding (IndexStep divTrunc clampPremium fundingRate indexStep)
open RealSpec.FundingRevM (RevError executionFundingRevision)

/-- The `EngineError` code of a revision error: `Custom(35)` (`ColadaError::StateVersionMismatch`)
    and `ArithmeticOverflow`. -/
def revCode : RevError → Nat
  | .stateVersionMismatch => 35
  | .arithmeticOverflow => 2 ^ 32 + 3

/-- The extracted functions, with the error type of the extraction read through `code` and the
    five fields of `FundingIndexStepV1`. -/
structure Model where
  E : Type
  code : E → Nat
  St : Type
  cumulative_funding_index_q64_64 : St → Std.I128
  funding_rate_q64_64_per_9000_slots : St → Std.I128
  funding_index_pre_division_remainder : St → Std.I128
  last_funding_accrual_slot : St → Std.U64
  changed : St → Bool
  div_i128_trunc_toward_zero : Std.I128 → Std.I128 → Result (core.result.Result Std.I128 E)
  clamp_funding_premium_q32 : Std.I64 → Result Std.I64
  funding_rate_q64_64_from_premium_q32 : Std.I64 → Result (core.result.Result Std.I128 E)
  funding_index_step_q64_64 : Std.I128 → Std.I128 → Std.U64 → Std.U64 → Std.I128 →
    Result (core.result.Result St E)
  execution_funding_revision : Std.U64 → Std.U64 → Std.U64 → Result (core.result.Result Std.U64 E)

/-- A `FundingIndexStepV1` read through its five fields. -/
def Model.step (m : Model) (s : m.St) : IndexStep :=
  ⟨(m.cumulative_funding_index_q64_64 s).val, (m.funding_rate_q64_64_per_9000_slots s).val,
    (m.funding_index_pre_division_remainder s).val, (m.last_funding_accrual_slot s).val,
    m.changed s⟩

/-- On every input, each function returns (no panic, no failed arithmetic check) and its answer
    reads as the specification of the same name. -/
structure Refines (m : Model) : Prop where
  div_i128_trunc_toward_zero : ∀ (n d : Std.I128),
    Interface.Refines m.code (m.div_i128_trunc_toward_zero n d) (·.val)
      ((divTrunc n.val d.val).mapError Interface.Pnl.fundingCode)
  clamp_funding_premium_q32 : ∀ (p : Std.I64),
    ∃ z, m.clamp_funding_premium_q32 p = ok z ∧ z.val = clampPremium p.val
  funding_rate_q64_64_from_premium_q32 : ∀ (p : Std.I64),
    Interface.Refines m.code (m.funding_rate_q64_64_from_premium_q32 p) (·.val)
      ((fundingRate p.val).mapError Interface.Pnl.fundingCode)
  funding_index_step_q64_64 : ∀ (index carry : Std.I128) (last k : Std.U64) (rate : Std.I128),
    Interface.Refines m.code (m.funding_index_step_q64_64 index carry last k rate) m.step
      ((indexStep index.val carry.val last.val k.val rate.val).mapError Interface.Pnl.fundingCode)
  execution_funding_revision : ∀ (f0 last slot : Std.U64),
    Interface.Refines m.code (m.execution_funding_revision f0 last slot) (·.val)
      ((executionFundingRevision f0.val last.val slot.val).mapError revCode)

end Interface.Funding
