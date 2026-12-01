/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Headline.OracleFeedDepthDomain

/-! # Feed depth in 9 decimals with a converter row: a concrete account

`Headline.OracleFeedDepthDomain.feed_depth_nine_on`, `Headline.OracleFeedDepthDomain.lower_inside`
and `Headline.OracleFeedDepthDomain.lower_inside_of_answer` take a configuration quoted in 9
decimals and a converter row (the snapshot flag, byte 650, not 0). Their hypotheses hold on an
account of 5,251 bytes, closed by evaluation.

* `withSnapshotByte`, `withSnapshot`: the account, for a lower bound `low · 2^64` (the price `low`
  in Q64).
* `domain_withSnapshot1`, `live_withSnapshot1`: with `low = 1` the account is in the domain and
  the live depth of the specification accepts it (2^16).
* `nine_witness`: `feed_depth_usd` at minimum end slot 0 accepts `(65, 1)`, the depth 2^16 at the
  price 1 from 9 decimals (`⌊2^16 · 10^6 / 10^9⌋`), with the rows and the conversion that
  `feed_depth_nine_on` states.
* `lower_inside_witness`, `lower_inside_of_answer_witness`: the lower bound is inside the data,
  from the live depth of the specification and from an answer of the program's
  `classic_live_depth`.

The refusal of the conversion, with `low = 0`, is in `Headline.OracleFeedDepthSnapshotZero`.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleFeedDepthSnapshot
open Interface Interface.OracleFeedDepth Interface.OracleFeedDepthDomain Spec.OracleFeedDepth
open Headline.OracleFeedDepthDomain

variable {m : Model}

/-- Byte `i` of `withSnapshot low`. Below 2,502, the bytes of `liveOneByte` (mask, feed row count
    1, the feed row and its ring) except two: a converter row count of 1 (byte 650) and a
    configuration quoted in 9 decimals (byte 1,032). The converter's lower bound starts at 4,003,
    that is `1558 + 944 + 1285 + 216`; its byte 4,011 is `low`, so the bound is `low · 2^64`. The
    converter row's descriptor at 4,299 has one external (byte 4,301), one member (byte 4,313) and
    a derived binding (byte 4,314 is 2). The membership records at 5,243 and 5,247 are
    `1, 0, 0, 1`. Every other byte is 0. -/
def withSnapshotByte (low i : Nat) : Nat :=
  if i = 294 ∨ i = 649 ∨ i = 650 ∨ i = 1560 ∨ i = 1572 ∨ i = 2008 ∨ i = 2072 ∨ i = 2406 ∨
      i = 2441 ∨ i = 4301 ∨ i = 4313 ∨ i = 5243 ∨ i = 5246 ∨ i = 5247 ∨ i = 5250 then 1
  else if i = 1032 then 9
  else if i = 1573 ∨ i = 4314 then 2
  else if i = 4011 then low
  else if 1958 ≤ i ∧ i < 1966 then RealSpec.OracleEvidence.RING_MAGIC[i - 1958]!
  else 0

/-- An account of 5,251 bytes, `withSnapshotByte low`: its layout ends with the membership records
    of its feed row and its converter row. -/
def withSnapshot (low : Nat) : Slice Std.U8 :=
  Slice.from ((List.range 5251).map (fun i => ⟨BitVec.ofNat 8 (withSnapshotByte low i)⟩))
    (length_le_max (by rw [List.length_map, List.length_range]; decide))

/-- `withSnapshot 1` is in the domain. -/
theorem domain_withSnapshot1 : Domain (withSnapshot 1) := by
  unfold Domain
  decide +kernel

/-- The live depth of the specification accepts `withSnapshot 1` with value 2^16. -/
theorem live_withSnapshot1 :
    RealSpec.OracleEvidence.classicLiveDepth (vals (withSnapshot 1)) = .ok 65536 :=
  eq_ok_of_toOption (by decide +kernel)

/-- Witness of `feed_depth_nine_on`: on `withSnapshot 1` at minimum end slot 0, `feed_depth_usd`
    accepts `(65, 1)`, which the rows run from the live depth 2^16 and the conversion at the lower
    bound give, as `feed_depth_nine_on` states. -/
theorem nine_witness (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) :
    ∃ u k, m.feed_depth_usd (withSnapshot 1) 0#u64 = ok (.Ok (u, k)) ∧ u.val = 65 ∧ k.val = 1 ∧
      ∃ d, rows (vals (withSnapshot 1)) (le (bytes (vals (withSnapshot 1)) MASK_AT 8))
          (0#u64 : Std.U64).val (List.range (vals (withSnapshot 1))[H_N]!) 65536 0 =
          .ok (d, k.val) ∧
        Spec.OracleCaps.sampledFloorUsdc d
          (le (bytes (vals (withSnapshot 1))
            (ROWS + ROW_LEN * (vals (withSnapshot 1))[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 =
          some u.val := by
  obtain ⟨r, hr, hs⟩ := h.feed_depth_usd (withSnapshot 1) 0#u64 domain_withSnapshot1
  have hf : feedDepthUsd (.ok 65536) (vals (withSnapshot 1)) (0#u64 : Std.U64).val =
      .ok (65, 1) := eq_ok_of_toOption (by decide +kernel)
  rw [live_withSnapshot1, hf] at hs
  cases r with
  | Ok p =>
    simp only [readR, Except.ok.injEq, Prod.mk.injEq] at hs
    exact ⟨p.1, p.2, hr, hs.1, hs.2, feed_depth_nine_on hc h domain_withSnapshot1
      live_withSnapshot1 (by decide +kernel) (by decide +kernel) hr⟩
  | Err e => simp only [readR] at hs; cases hs

/-- Witness of `lower_inside`: the live depth of `withSnapshot 1` is accepted and its snapshot flag
    is set, so its lower bound is inside the data. -/
theorem lower_inside_witness :
    ROWS + ROW_LEN * (vals (withSnapshot 1))[H_N]! + C_SNAPSHOT + S_LOWER + 16 ≤
      (vals (withSnapshot 1)).length :=
  lower_inside live_withSnapshot1 (by decide +kernel)

/-- Witness of `lower_inside_of_answer`: the program's `classic_live_depth` answers `Ok` on
    `withSnapshot 1`, whose snapshot flag is set, and its lower bound is inside the data. -/
theorem lower_inside_of_answer_witness (h : Interface.OracleFeedDepthDomain.Refines m)
    (hf : FailsOutside m) :
    ∃ live : Std.U128, m.classic_live_depth (withSnapshot 1) = ok (.Ok live) ∧
      ROWS + ROW_LEN * (vals (withSnapshot 1))[H_N]! + C_SNAPSHOT + S_LOWER + 16 ≤
        (vals (withSnapshot 1)).length := by
  obtain ⟨live, hl, -⟩ := live_ok h domain_withSnapshot1 live_withSnapshot1
  exact ⟨live, hl, lower_inside_of_answer h hf hl (by decide +kernel)⟩

end Headline.OracleFeedDepthSnapshot
