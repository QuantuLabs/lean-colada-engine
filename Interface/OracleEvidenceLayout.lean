/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleEvidence

/-!
# Interface of `layout` and `classic_live_depth` of `oracle/evidence.rs`

The statements of `layout` (evidence.rs:225) and `classic_live_depth` (evidence.rs:272) of
`oracle/evidence.rs` as one structure: the propositions `RefinesLayout` and `RefinesLiveDepth` of
`Interface/OracleEvidence.lean`, on the same model.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section

namespace Interface.OracleEvidenceLayout
open Interface.OracleEvidence

/-- `layout` and `classic_live_depth` of the model return the specification's answers on their
    domains: `RefinesLayout` (at most 10 rows in all, on an account of at most 10,485,760 bytes) and
    `RefinesLiveDepth` (an account of 651 to 10,485,760 bytes whose bytes 649 and 650 add up to at
    most 10). -/
structure Refines (m : Model) : Prop where
  layout : RefinesLayout m
  live_depth : RefinesLiveDepth m

end Interface.OracleEvidenceLayout
