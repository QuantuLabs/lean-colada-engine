/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Headline.OracleFeedDepthSnapshot

/-! # Feed depth in 9 decimals with a lower bound of 0: a concrete refusal

`Headline.OracleFeedDepthDomain.feed_depth_conversion_on` takes accepted rows, a configuration
quoted in 9 decimals, a converter row, a lower bound inside the data, and a conversion that
refuses. Its hypotheses hold on `Headline.OracleFeedDepthSnapshot.withSnapshot 0`, closed by
evaluation: the conversion refuses a lower bound of 0.

* `domain_withSnapshot0`, `live_withSnapshot0`: the account is in the domain and the live depth of
  the specification accepts it (2^16).
* `conversion_witness`: `feed_depth_usd` at minimum end slot 0 refuses it with
  `InvalidAccountData`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleFeedDepthSnapshotZero
open Interface Interface.OracleFeedDepth Interface.OracleFeedDepthDomain Spec.OracleFeedDepth
open Headline.OracleFeedDepthDomain Headline.OracleFeedDepthSnapshot

variable {m : Model}

/-- `withSnapshot 0` is in the domain. -/
theorem domain_withSnapshot0 : Domain (withSnapshot 0) := by
  unfold Domain
  decide +kernel

/-- The live depth of the specification accepts `withSnapshot 0` with value 2^16. -/
theorem live_withSnapshot0 :
    RealSpec.OracleEvidence.classicLiveDepth (vals (withSnapshot 0)) = .ok 65536 :=
  eq_ok_of_toOption (by decide +kernel)

/-- Witness of `feed_depth_conversion_on`: on `withSnapshot 0`, after the accepted rows `(2^16, 1)`,
    the configuration and the lower bound are inside the data, the configuration is quoted in 9
    decimals, the snapshot flag is set, and the conversion refuses the lower bound 0, so
    `feed_depth_usd` refuses with `InvalidAccountData`. -/
theorem conversion_witness (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) :
    ∃ e, m.feed_depth_usd (withSnapshot 0) 0#u64 = ok (.Err e) ∧
      m.code e = INVALID_ACCOUNT_DATA :=
  feed_depth_conversion_on hc h domain_withSnapshot0 0#u64 live_withSnapshot0 (d := 65536)
    (k := 1) (eq_ok_of_toOption (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Headline.OracleFeedDepthSnapshotZero
