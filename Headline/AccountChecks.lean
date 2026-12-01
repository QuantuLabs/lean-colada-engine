/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.AccountChecks
public import Headline.SolvencyCodec
public import Headline.PositionCodec

/-!
# Headline theorems on the `validate_intrinsic` checks of the solvency account and position

Headline theorems on the checks of `MarketSolvencyVNext::validate_intrinsic` and
`PositionVNext::validate_intrinsic` (`state/accounts.rs`, programs/engine at commit d8a4d29f), from
`Interface.AccountChecks`, `Interface.SolvencyCodec` and `Interface.PositionCodec`: each validation
accepts exactly the values whose fields pass its test; the solvency encoder returns `Ok` exactly
when the account passes `SolvencyOk` and its joint observation the checks of `validate_common`;
the position encoder exactly when the fee is allowed and the position passes `PositionOk`; every
account or position a decoder returns passes the test.

The theorems take the `Refines` statements of `Interface.AccountChecks` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.AccountChecks
open Interface.AccountChecks

/-- `MarketSolvencyVNext::validate_intrinsic` accepts an account exactly when its fields pass
    `SolvencyOk`, the checks of the Rust in its order. -/
theorem solvency_ok_iff {m : Interface.SolvencyCodec.Model} (h : SolvencyChecksRefines m)
    (s : m.S) :
    m.validate_intrinsic s = ok (.Ok ()) ↔ SolvencyOk (m.fields s) = true := by
  constructor
  · intro hv
    cases hc : SolvencyOk (m.fields s)
    · obtain ⟨e, he, -⟩ := (h.validate_intrinsic s).2 hc
      rw [hv] at he
      cases Result.ok_injective he
    · rfl
  · exact (h.validate_intrinsic s).1

/-- `MarketSolvencyVNext::encode` returns `Ok` exactly when the account's fields pass `SolvencyOk`
    and its joint observation is all zero or passes every check of `validate_common`. -/
theorem solvency_encode_ok_iff {m : Interface.SolvencyCodec.Model}
    (he : Interface.SolvencyCodec.EncodeRefines m)
    (hj : Interface.SolvencyCodec.JoChecksRefines m) (h : SolvencyChecksRefines m) (s : m.S) :
    (∃ a, m.encode s = ok (.Ok a)) ↔
      (SolvencyOk (m.fields s) = true ∧
        (Interface.SolvencyCodec.JoZero (m.fields s).last_joint_observation ∨
          ¬ Interface.SolvencyCodec.JoFail (m.fields s).last_joint_observation)) := by
  rw [Headline.SolvencyCodec.encode_ok_iff he, solvency_ok_iff h,
    Headline.SolvencyCodec.validate_common_ok_iff hj, he.jo_fields s]

/-- Every account `MarketSolvencyVNext::decode` returns passes `SolvencyOk`. -/
theorem solvency_decode_ok {m : Interface.SolvencyCodec.Model}
    (hd : Interface.SolvencyCodec.DecodeRefines m)
    (h : SolvencyChecksRefines m) (b : Slice Std.U8) (s : m.S) (hs : m.decode b = ok (.Ok s)) :
    SolvencyOk (m.fields s) = true :=
  (solvency_ok_iff h s).1 (Headline.SolvencyCodec.decode_ok_layout hd b s hs).2.1

/-- `PositionVNext::validate_intrinsic` accepts a position exactly when its fields pass
    `PositionOk`, the checks of the Rust in its order. -/
theorem position_ok_iff {m : Interface.PositionCodec.Model} (h : PositionChecksRefines m)
    (s : m.S) :
    m.validate_intrinsic s = ok (.Ok ()) ↔ PositionOk (m.fields s) = true := by
  constructor
  · intro hv
    cases hc : PositionOk (m.fields s)
    · obtain ⟨e, he, -⟩ := (h.validate_intrinsic s).2 hc
      rw [hv] at he
      cases Result.ok_injective he
    · rfl
  · exact (h.validate_intrinsic s).1

/-- `PositionVNext::encode` returns `Ok` exactly when the fee is 0 or in 100..=5000 and the
    position's fields pass `PositionOk`. -/
theorem position_encode_ok_iff {m : Interface.PositionCodec.Model}
    (he : Interface.PositionCodec.EncodeRefines m)
    (h : PositionChecksRefines m) (s : m.S) :
    (∃ a, m.encode s = ok (.Ok a)) ↔
      (((m.fields s).locked_fee_bps.val = 0 ∨
          (100 ≤ (m.fields s).locked_fee_bps.val ∧ (m.fields s).locked_fee_bps.val ≤ 5000)) ∧
        PositionOk (m.fields s) = true) := by
  rw [Headline.PositionCodec.encode_ok_iff he, position_ok_iff h]

/-- Every position `PositionVNext::decode` returns passes `PositionOk`. -/
theorem position_decode_ok {m : Interface.PositionCodec.Model}
    (hd : Interface.PositionCodec.DecodeRefines m)
    (h : PositionChecksRefines m) (b : Slice Std.U8) (s : m.S) (hs : m.decode b = ok (.Ok s)) :
    PositionOk (m.fields s) = true :=
  (position_ok_iff h s).1 (Headline.PositionCodec.decode_ok_layout hd b s hs).2.2.2

end Headline.AccountChecks
