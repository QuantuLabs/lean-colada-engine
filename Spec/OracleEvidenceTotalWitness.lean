/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.OracleEvidenceTotal
/-!
# Witnesses and negative controls for `Spec/OracleEvidenceTotal.lean`

Each agreement theorem of `Spec/OracleEvidenceTotal.lean` (`…Total_long`: the every-input
specification of a function of `programs/engine/src/oracle/evidence.rs`, program commit 5b65de6c,
equals the earlier specification inside a length, row-count or `usize` premise) applied to a
concrete input whose premises are closed by evaluation, and, next to it, a concrete input outside
the premise on which the every-input specification stops instead of answering. The inputs are
lists of zero bytes; nothing here is about the extracted functions.
-/
@[expose] public section

namespace RealSpec.OracleEvidenceTotal
open RealSpec.OracleEvidence

/-- `membershipLenTotal_long` applies to a descriptor of 16 zero bytes. -/
theorem membershipLenTotal_long_witness :
    membershipLenTotal (List.replicate 16 0) = .ok (membershipLen (List.replicate 16 0)) :=
  membershipLenTotal_long (by decide)

/-- On a descriptor of 15 bytes, `membershipLenTotal` stops at an index outside the descriptor. -/
theorem membershipLenTotal_short : membershipLenTotal (List.replicate 15 0) = .error .index :=
  rfl

/-- `dualDecisionTotal_long` applies to a record of 8 zero bytes. -/
theorem dualDecisionTotal_long_witness :
    dualDecisionTotal [] [] (List.replicate 8 0) = .ok (dualDecision [] [] (List.replicate 8 0)) :=
  dualDecisionTotal_long (by decide) [] []

/-- On a record of 7 bytes and a descriptor `dualDescriptor` accepts, `dualDecisionTotal` stops at
    index 7. -/
theorem dualDecisionTotal_short : dualDecisionTotal [] [] (List.replicate 7 0) = .error .index :=
  rfl

set_option maxRecDepth 20000 in
/-- `evidenceTotal_long` applies to a record of 80 and a snapshot of 472 zero bytes. -/
theorem evidenceTotal_long_witness :
    evidenceTotal (List.replicate 80 0) (List.replicate 472 0) 0 0 0 0 0 =
      .ok (evidence (List.replicate 80 0) (List.replicate 472 0) 0 0 0 0 0) :=
  evidenceTotal_long (by decide) (by decide) 0 0 0 0 0

set_option maxRecDepth 20000 in
/-- On a record of 7 bytes, `evidenceTotal` stops at index 7 (the record's flags). -/
theorem evidenceTotal_short :
    evidenceTotal (List.replicate 7 0) (List.replicate 472 0) 0 0 0 0 0 = .error .index :=
  rfl

set_option maxRecDepth 20000 in
/-- `snapshotMatchesTotal_long` applies to a snapshot of 472 and a record of 80 zero bytes. -/
theorem snapshotMatchesTotal_long_witness :
    snapshotMatchesTotal (List.replicate 472 0) (List.replicate 80 0) 0 0 false =
      .ok (snapshotMatches (List.replicate 472 0) (List.replicate 80 0) 0 0 false) :=
  snapshotMatchesTotal_long (by decide) (by decide) 0 0 false

set_option maxRecDepth 20000 in
/-- On a snapshot of 107 bytes, `snapshotMatchesTotal` stops at index 107 (the snapshot's
    source byte). -/
theorem snapshotMatchesTotal_short :
    snapshotMatchesTotal (List.replicate 107 0) (List.replicate 80 0) 0 0 false = .error .index :=
  rfl

/-- `layoutTotal_long` applies to one row and the 64-bit `usize`. -/
theorem layoutTotal_long_witness :
    layoutTotal (2 ^ 64 - 1) [] 1 0 = .ok (layout [] 1 0) :=
  layoutTotal_long (by decide) (by decide) []

/-- With 11 rows, `layoutTotal` stops at an index outside the ten rows of a geometry. -/
theorem layoutTotal_eleven : layoutTotal (2 ^ 64 - 1) [] 11 0 = .error .index :=
  rfl

/-- With a row count of `2^64`, one more than the 64-bit `usize` holds (an input of the
    parameterized model only), `layoutTotal` stops on an overflow; `layoutTotal_overflow_usize`
    reaches the same stop with operands of the Rust's types. -/
theorem layoutTotal_overflow : layoutTotal (2 ^ 64 - 1) [] (2 ^ 64) 0 = .error .overflow :=
  rfl

/-- With `n = 2^64 - 1` rows and `s = 1` converter row, both `usize` values, `n + s` passes the
    64-bit `usize` maximum: `layoutTotal` stops on an overflow. -/
theorem layoutTotal_overflow_usize :
    layoutTotal (2 ^ 64 - 1) [] (2 ^ 64 - 1) 1 = .error .overflow :=
  rfl

set_option maxRecDepth 20000 in
/-- `classicLiveDepthTotal_long` applies to an account of 651 zero bytes. -/
theorem classicLiveDepthTotal_long_witness :
    classicLiveDepthTotal (List.replicate 651 0) = .ok (classicLiveDepth (List.replicate 651 0)) :=
  classicLiveDepthTotal_long (by decide) (by decide)

set_option maxRecDepth 20000 in
/-- On an account of 650 bytes, `classicLiveDepthTotal` stops at index 650. -/
theorem classicLiveDepthTotal_short :
    classicLiveDepthTotal (List.replicate 650 0) = .error .index :=
  rfl

set_option maxRecDepth 20000 in
/-- On an account whose row counts add up to 11, `classicLiveDepthTotal` stops at an index outside
    the ten rows of a geometry. -/
theorem classicLiveDepthTotal_eleven :
    classicLiveDepthTotal (List.replicate 649 0 ++ [11, 0]) = .error .index :=
  rfl

set_option maxRecDepth 20000 in
/-- `contributorRingSlotTotal_long` applies to one row at offset 0 of an account of 944 zero
    bytes, on the 64-bit `usize`. -/
theorem contributorRingSlotTotal_long_witness :
    contributorRingSlotTotal (2 ^ 64 - 1) (List.replicate 944 0) (List.replicate 10 0) 1
        (List.replicate 302 0) 0 =
      .ok (contributorRingSlot (List.replicate 944 0) ((List.replicate 10 0).take 1)
        (List.replicate 302 0) 0) :=
  contributorRingSlotTotal_long (by decide) (by decide) (by decide) (by decide) _ _

set_option maxRecDepth 20000 in
/-- With a ring that ends one byte past an account of 943 bytes, `contributorRingSlotTotal` stops
    on the range. -/
theorem contributorRingSlotTotal_range :
    contributorRingSlotTotal (2 ^ 64 - 1) (List.replicate 943 0) (List.replicate 10 0) 1
      (List.replicate 302 0) 0 = .error .range :=
  rfl

set_option maxRecDepth 20000 in
/-- With 11 rows, `contributorRingSlotTotal` stops at an index outside the ten rows. -/
theorem contributorRingSlotTotal_eleven :
    contributorRingSlotTotal (2 ^ 64 - 1) (List.replicate 944 0) (List.replicate 10 0) 11
      (List.replicate 302 0) 0 = .error .index :=
  rfl

set_option maxRecDepth 20000 in
/-- With a ring end of 944 above a `usize` maximum of 943 (an input of the parameterized model),
    `contributorRingSlotTotal` stops on an overflow; `contributorRingSlotTotal_overflow_usize`
    reaches the same stop on the 64-bit `usize`. -/
theorem contributorRingSlotTotal_overflow :
    contributorRingSlotTotal 943 (List.replicate 944 0) (List.replicate 10 0) 1
      (List.replicate 302 0) 0 = .error .overflow :=
  rfl

set_option maxRecDepth 20000 in
/-- On the 64-bit `usize`, a row starting at `2^64 - 944`, a `usize`, has its ring end at `2^64`:
    `contributorRingSlotTotal` stops on an overflow. -/
theorem contributorRingSlotTotal_overflow_usize :
    contributorRingSlotTotal (2 ^ 64 - 1) (List.replicate 944 0)
      ((2 ^ 64 - 944) :: List.replicate 9 0) 1 (List.replicate 302 0) 0 = .error .overflow :=
  rfl

end RealSpec.OracleEvidenceTotal
