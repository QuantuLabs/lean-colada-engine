/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Interface.EvidenceHelpers
public import Spec.MemberFlags
/-!
# Interface of the member flag test `flag_above_one` of `oracle/evidence.rs`

`flag_above_one` (`programs/engine/src/oracle/evidence.rs:349`, program commit 5b65de6c, engine
tree 35112c97) with the signature Aeneas gives it, and `Refines`: on every input it panics with an
index outside a slice exactly where `flagAboveOneAt` of `Spec/MemberFlags.lean` is `none`, and
otherwise returns its answer. The record is read as the list of its byte values
(`Interface.OracleEvidence.bytes`). This file states the property; it does not prove it and does
not establish what the caller passes.
-/
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.MemberFlags
open RealSpec.MemberFlags
open Interface.OracleEvidence (bytes)

/-- `flag_above_one` as Aeneas extracts it: the record and its member count. -/
structure Model where
  flag_above_one : Slice Std.U8 → Std.U8 → Result Bool

/-- On every input, `flag_above_one` answers `flagAboveOneAt` and panics where it is `none`. -/
structure Refines (m : Model) : Prop where
  flag_above_one : ∀ rec k,
    Interface.EvidenceHelpers.RefinesB (m.flag_above_one rec k) (flagAboveOneAt (bytes rec) k.val)

end Interface.MemberFlags
