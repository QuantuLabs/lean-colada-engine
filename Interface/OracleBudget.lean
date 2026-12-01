/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Aeneas.Std.Array
public import Aeneas.Std.Slice
public import Spec.OracleBudget

/-!
# Interface of the extracted FeedOI budget and quality marker of `oracle::admission`

Interface of the extracted FeedOI budget and quality marker of `oracle::admission`
(admission.rs:31-53), programs/engine at commit 8f7606dd.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleBudget

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2

/-- The byte values of a list of bytes. -/
def vals (l : List Std.U8) : List Nat := l.map (·.val)

/-- The extracted functions, with the error type of the extraction and its reading as a code. -/
structure Model where
  E : Type
  code : E → Nat
  depth_multiple_bps : Std.Usize → Result Std.U128
  depth_budget : Std.U128 → Std.U128 → Result (core.result.Result Std.U128 E)
  quality_policy_hash : Array Std.U8 32#usize → Result (Array Std.U8 32#usize)
  is_quality : Slice Std.U8 → Result Bool

/-- On every input, each function returns (never panics or fails) its specification in
    `Spec/OracleBudget.lean`. -/
structure Refines (m : Model) : Prop where
  depth_multiple_bps : ∀ rows : Std.Usize,
    ∃ v, m.depth_multiple_bps rows = ok v ∧ v.val = RealSpec.OracleBudget.multiple rows.val
  depth_budget : ∀ depth mult : Std.U128,
    Interface.Refines m.code (m.depth_budget depth mult) (·.val)
      (match RealSpec.OracleBudget.budget depth.val mult.val with
       | some b => .ok b
       | none => .error INVALID_ACCOUNT_DATA)
  quality_policy_hash : ∀ binding : Array Std.U8 32#usize,
    ∃ out, m.quality_policy_hash binding = ok out ∧
      vals out.val = RealSpec.OracleBudget.qualityHash (vals binding.val)
  is_quality : ∀ h : Slice Std.U8,
    m.is_quality h = ok (RealSpec.OracleBudget.isQuality (vals h.val))

end Interface.OracleBudget
