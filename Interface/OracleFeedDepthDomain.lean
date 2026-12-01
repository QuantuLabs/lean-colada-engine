/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleFeedDepth
public import Spec.OracleEvidence

/-! # Feed depth and live cap, the live depth composed

Statements on `feed_depth_usd` and `live_cap` (`programs/engine/src/oracle/admission.rs`, program
commit 5b65de6c) in which the answer of their callee `oracle::evidence::classic_live_depth` is not
a premise. `Interface.OracleFeedDepth.Refines` states the two callers for every answer of the
callee; here the callee's own statement is composed with it.

* `Domain`: an account of 651 to 10,485,760 bytes whose two row counts (bytes 649 and 650) add up
  to at most 10, the rows a `Geometry` holds.
* `Refines`: on the domain, `classic_live_depth` returns `RealSpec.OracleEvidence.classicLiveDepth`
  of the account's bytes, and the two callers return `Spec.OracleFeedDepth.feedDepthUsd` and
  `Spec.OracleFeedDepth.liveCap` of that answer; none of the three panics.
* `Refines.of_callee`: the caller statement of `Interface.OracleFeedDepth` and the callee's
  statement on the domain give `Refines`.
* `FailsOutside`: below 651 bytes, and above 650 bytes when the two row counts add up to more than
  10, the three functions fail (the Rust indexes out of bounds and panics).

Not established here: the answer on an account of more than 10,485,760 bytes, the largest account
the Solana runtime allows.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleFeedDepthDomain
open Interface.OracleFeedDepth

/-- The accounts on which `classic_live_depth` is stated: 651 to 10,485,760 bytes, the row counts
    at bytes 649 (`a2::H_N`) and 650 (`a2::H_S`) adding up to at most 10. -/
def Domain (x : Slice Std.U8) : Prop :=
  650 < x.val.length ∧ x.val.length ≤ 10485760 ∧ (vals x)[649]! + (vals x)[650]! ≤ 10

/-- On the domain, `classic_live_depth` returns `classicLiveDepth` of the account's bytes, and
    `feed_depth_usd` and `live_cap` return `feedDepthUsd` and `liveCap` of that answer (none of
    the three panics). No premise on an answer of `classic_live_depth`. -/
structure Refines (m : Model) : Prop where
  classic_live_depth : ∀ x : Slice Std.U8, Domain x →
    Interface.Refines m.code (m.classic_live_depth x) (·.val)
      (RealSpec.OracleEvidence.classicLiveDepth (vals x))
  feed_depth_usd : ∀ (x : Slice Std.U8) (minEnd : Std.U64), Domain x →
    Interface.Refines m.code (m.feed_depth_usd x minEnd) (fun p => (p.1.val, p.2.val))
      (Spec.OracleFeedDepth.feedDepthUsd (RealSpec.OracleEvidence.classicLiveDepth (vals x))
        (vals x) minEnd.val)
  live_cap : ∀ x : Slice Std.U8, Domain x →
    Interface.Refines m.code (m.live_cap x) (·.val)
      (Spec.OracleFeedDepth.liveCap (RealSpec.OracleEvidence.classicLiveDepth (vals x)) (vals x))

/-- The caller statement of `Interface.OracleFeedDepth` (for every answer of the callee) and the
    callee's statement on the domain give `Refines`: the callee's answer on the domain is the one
    the caller statement is applied to. -/
theorem Refines.of_callee {m : Model} (h : Interface.OracleFeedDepth.Refines m)
    (hd : ∀ x : Slice Std.U8, Domain x →
      Interface.Refines m.code (m.classic_live_depth x) (·.val)
        (RealSpec.OracleEvidence.classicLiveDepth (vals x))) :
    Refines m where
  classic_live_depth := hd
  feed_depth_usd x minEnd hx := by
    obtain ⟨r, hr, hrs⟩ := hd x hx
    rw [← hrs]
    exact h.feed_depth_usd x minEnd r hr
  live_cap x hx := by
    obtain ⟨r, hr, hrs⟩ := hd x hx
    rw [← hrs]
    exact h.live_cap x r hr

/-- Outside the domain's byte and row bounds the three functions fail: on an account of at most
    650 bytes (the Rust reads bytes 649 and 650 by indexing), and on an account of more than 650
    bytes whose row counts add up to more than 10 (the Rust writes row 10 of a 10-row array). -/
structure FailsOutside (m : Model) : Prop where
  classic_live_depth_short : ∀ x : Slice Std.U8, x.val.length ≤ 650 →
    ∃ e, m.classic_live_depth x = fail e
  feed_depth_usd_short : ∀ (x : Slice Std.U8) (minEnd : Std.U64), x.val.length ≤ 650 →
    ∃ e, m.feed_depth_usd x minEnd = fail e
  live_cap_short : ∀ x : Slice Std.U8, x.val.length ≤ 650 → ∃ e, m.live_cap x = fail e
  classic_live_depth_rows : ∀ x : Slice Std.U8, 650 < x.val.length →
    10 < (vals x)[649]! + (vals x)[650]! → ∃ e, m.classic_live_depth x = fail e
  feed_depth_usd_rows : ∀ (x : Slice Std.U8) (minEnd : Std.U64), 650 < x.val.length →
    10 < (vals x)[649]! + (vals x)[650]! → ∃ e, m.feed_depth_usd x minEnd = fail e
  live_cap_rows : ∀ x : Slice Std.U8, 650 < x.val.length →
    10 < (vals x)[649]! + (vals x)[650]! → ∃ e, m.live_cap x = fail e

/-- A list of at most `2^32 - 1` bytes fits in a slice on every platform. -/
theorem length_le_max {l : List Std.U8} (h : l.length ≤ 4294967295) : l.length ≤ Usize.max := by
  rcases Usize.bounds_eq with hm | hm <;> rw [hm]
  · rw [U32.max_eq]; exact h
  · rw [U64.max_eq]; omega

/-- An account of 651 zero bytes, used as a witness of the domain. -/
def zeros651 : Slice Std.U8 :=
  Slice.from (List.replicate 651 0#u8) (length_le_max (by rw [List.length_replicate]; decide))

/-- The domain holds for a concrete account. -/
theorem domain_zeros651 : Domain zeros651 := by
  have hl : zeros651.val.length = 651 := by
    simp only [zeros651, Slice.from_val, List.length_replicate]
  have hv : vals zeros651 = List.replicate 651 0 := by
    simp only [vals, zeros651, Slice.from_val, List.map_replicate]
    rfl
  refine ⟨by rw [hl]; decide, by rw [hl]; decide, ?_⟩
  rw [hv, getElem!_pos (List.replicate 651 (0 : Nat)) 649 (by rw [List.length_replicate]; decide),
    getElem!_pos (List.replicate 651 (0 : Nat)) 650 (by rw [List.length_replicate]; decide),
    List.getElem_replicate, List.getElem_replicate]
  decide

/-- An account of 651 bytes whose byte 649 is 11. -/
def rows11 : Slice Std.U8 :=
  Slice.from (List.replicate 649 0#u8 ++ [11#u8, 0#u8])
    (length_le_max (by rw [List.length_append, List.length_replicate]; decide))

/-- The row bound is a real restriction: `rows11` is outside the domain. -/
theorem not_domain_rows11 : ¬ Domain rows11 := by
  intro h
  have h649 : (vals rows11)[649]! = 11 := by
    simp only [vals, rows11, Slice.from_val, List.map_append, List.map_replicate, List.map_cons,
      List.map_nil]
    rw [getElem!_pos _ 649 (by
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        decide),
      List.getElem_append_right (by simp only [List.length_replicate]; decide)]
    simp only [List.length_replicate]
    rfl
  have h3 := h.2.2
  omega

end Interface.OracleFeedDepthDomain
