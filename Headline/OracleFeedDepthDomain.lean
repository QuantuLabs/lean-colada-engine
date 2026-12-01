/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleFeedDepthDomain
public import Headline.OracleFeedDepth

/-! # Feed depth and live cap on the account domain, with no premise on the live depth

The theorems of `Headline.OracleFeedDepth` on `feed_depth_usd` and `live_cap`
(`programs/engine/src/oracle/admission.rs`, program commit 5b65de6c) take an answer of their
callee `oracle::evidence::classic_live_depth` as a premise. On the domain of
`Interface.OracleFeedDepthDomain` (an account of 651 to 10,485,760 bytes whose row counts add up to
at most 10), that answer is the one `Interface.OracleFeedDepthDomain.Refines` states. Here the
premise is read from that statement.

* `live_returns`, `live_ok`, `live_err`: the answer of `classic_live_depth` on the domain, from a
  condition on the account bytes (`RealSpec.OracleEvidence.classicLiveDepth`).
* `live_cap_le_cap_on`, `live_cap_budget_on`, `live_cap_depth_error_on`, `live_cap_overflow_on`,
  `live_cap_refusal_on`: the five theorems on `live_cap`, with no premise on the callee.
* `feed_depth_not_ready_on`: a counted row whose window is not ready makes `feed_depth_usd` refuse,
  with no premise on the callee.
* `feed_depth_live_error_on`, `feed_depth_six_on`, `feed_depth_nine_on`: the condition on
  `classicLiveDepth` of the bytes in place of the callee's answer.

`live_ok` and `live_err` give, in the same way, the premise of each other theorem of
`Headline.OracleFeedDepth` on the domain. Not established here: anything outside the domain, where
the three functions fail (`Interface.OracleFeedDepthDomain.FailsOutside`). In particular
`Headline.OracleFeedDepth.feed_depth_short` takes an answer `Ok` of `classic_live_depth` on an
account of at most 650 bytes, where the program's function fails.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleFeedDepthDomain
open Interface Interface.OracleFeedDepth Interface.OracleFeedDepthDomain Spec.OracleFeedDepth

variable {m : Model}

/-! ## The live depth on the domain -/

/-- On the domain, `classic_live_depth` returns. -/
theorem live_returns (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8}
    (hx : Domain x) : ∃ r, m.classic_live_depth x = ok r := by
  obtain ⟨r, hr, -⟩ := h.classic_live_depth x hx
  exact ⟨r, hr⟩

/-- On the domain, a live depth `depth` of the specification is the answer `Ok live` of
    `classic_live_depth`, `live` of value `depth`. -/
theorem live_ok (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8}
    (hx : Domain x) {depth : Nat}
    (hn : RealSpec.OracleEvidence.classicLiveDepth (vals x) = .ok depth) :
    ∃ live : Std.U128, m.classic_live_depth x = ok (.Ok live) ∧ live.val = depth := by
  obtain ⟨r, hr, hs⟩ := h.classic_live_depth x hx
  rw [hn] at hs
  cases r with
  | Ok live =>
    simp only [readR, Except.ok.injEq] at hs
    exact ⟨live, hr, hs⟩
  | Err e => simp [readR] at hs

/-- On the domain, a refusal `c` of the specification is the answer `Err e` of
    `classic_live_depth`, `e` of code `c`. -/
theorem live_err (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8}
    (hx : Domain x) {c : Nat} (hc : RealSpec.OracleEvidence.classicLiveDepth (vals x) = .error c) :
    ∃ e, m.classic_live_depth x = ok (.Err e) ∧ m.code e = c := by
  obtain ⟨r, hr, hs⟩ := h.classic_live_depth x hx
  rw [hc] at hs
  cases r with
  | Ok live => simp [readR] at hs
  | Err e =>
    simp only [readR, Except.error.injEq] at hs
    exact ⟨e, hr, hs⟩

/-! ## `live_cap` on the domain -/

/-- On the domain, an accepted live cap is at most the FeedOI cap of 5 · 10^10 (quote e6). -/
theorem live_cap_le_cap_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    {b : Std.U128} (hb : m.live_cap x = ok (.Ok b)) :
    b.val ≤ RealSpec.OracleBudget.feedOiCap := by
  obtain ⟨r, hr⟩ := live_returns h hx
  exact Headline.OracleFeedDepth.live_cap_le_cap hc hr hb

/-- On the domain, an accepted live cap is `min(d · multiple(k) / 10^4, 5 · 10^10)` for the
    accepted feed depth `(d, k)` of `feed_depth_usd x 0`, whose budget product fits 128 bits. -/
theorem live_cap_budget_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    {b : Std.U128} (hb : m.live_cap x = ok (.Ok b)) :
    ∃ d k, m.feed_depth_usd x 0#u64 = ok (.Ok (d, k)) ∧
      d.val * RealSpec.OracleBudget.multiple k.val < 2 ^ 128 ∧
      b.val = min (d.val * RealSpec.OracleBudget.multiple k.val / 10000)
        RealSpec.OracleBudget.feedOiCap := by
  obtain ⟨r, hr⟩ := live_returns h hx
  exact Headline.OracleFeedDepth.live_cap_budget hc hr hb

/-- On the domain, a refusal of `feed_depth_usd x 0` is the answer of `live_cap`, with the same
    code. -/
theorem live_cap_depth_error_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    {e' : m.E} (hf : m.feed_depth_usd x 0#u64 = ok (.Err e')) :
    ∃ e, m.live_cap x = ok (.Err e) ∧ m.code e = m.code e' := by
  obtain ⟨r, hr⟩ := live_returns h hx
  exact Headline.OracleFeedDepth.live_cap_depth_error hc hr hf

/-- On the domain, an accepted feed depth `(d, k)` of `feed_depth_usd x 0` whose budget product
    `d · multiple(k)` leaves 128 bits makes `live_cap` refuse with `InvalidAccountData`. -/
theorem live_cap_overflow_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    {d : Std.U128} {k : Std.Usize} (hf : m.feed_depth_usd x 0#u64 = ok (.Ok (d, k)))
    (ho : 2 ^ 128 ≤ d.val * RealSpec.OracleBudget.multiple k.val) :
    ∃ e, m.live_cap x = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨r, hr⟩ := live_returns h hx
  exact Headline.OracleFeedDepth.live_cap_overflow hc hr hf ho

/-- On the domain, every refusal of `live_cap` is a refusal of `feed_depth_usd x 0` (same code) or
    an accepted feed depth whose budget product leaves 128 bits (`InvalidAccountData`). -/
theorem live_cap_refusal_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    {e : m.E} (he : m.live_cap x = ok (.Err e)) :
    (∃ e', m.feed_depth_usd x 0#u64 = ok (.Err e') ∧ m.code e' = m.code e) ∨
      ∃ d k, m.feed_depth_usd x 0#u64 = ok (.Ok (d, k)) ∧
        2 ^ 128 ≤ d.val * RealSpec.OracleBudget.multiple k.val ∧
        m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨r, hr⟩ := live_returns h hx
  exact Headline.OracleFeedDepth.live_cap_refusal hc hr he

/-! ## `feed_depth_usd` on the domain -/

/-- On the domain, a refusal `c` of the specification's live depth is the refusal of
    `feed_depth_usd`, with the same code. -/
theorem feed_depth_live_error_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    (minEnd : Std.U64) {c : Nat}
    (hl : RealSpec.OracleEvidence.classicLiveDepth (vals x) = .error c) :
    ∃ e', m.feed_depth_usd x minEnd = ok (.Err e') ∧ m.code e' = c := by
  obtain ⟨e, he, hce⟩ := live_err h hx hl
  obtain ⟨e', he', hc'⟩ := Headline.OracleFeedDepth.feed_depth_live_error hc x minEnd he
  exact ⟨e', he', hc'.trans hce⟩

/-- On the domain, a counted row `r` below the row count `(vals x)[H_N]!` (inside the data, its
    mask bit set) whose completed window is not ready (version not 1, end slot 0 or before
    `minEnd`, or completed depth 0) makes `feed_depth_usd` refuse, whatever the live depth. -/
theorem feed_depth_not_ready_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    (minEnd : Std.U64) {r : Nat} (hr : r < (vals x)[H_N]!)
    (hin : ringAt r + RING_LEN ≤ (vals x).length)
    (hm : le (bytes (vals x) MASK_AT 8) &&& maskBit (bytes (vals x) (ringAt r) RING_LEN)[48]! ≠ 0)
    (hn : le (bytes (bytes (vals x) (ringAt r) RING_LEN) 50 2) ≠ 1 ∨
      le (bytes (bytes (vals x) (ringAt r) RING_LEN) 448 8) = 0 ∨
      le (bytes (bytes (vals x) (ringAt r) RING_LEN) 448 8) < minEnd.val ∨
      le (bytes (bytes (vals x) (ringAt r) RING_LEN) 480 16) = 0) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) := by
  cases hl : RealSpec.OracleEvidence.classicLiveDepth (vals x) with
  | error c =>
    obtain ⟨e', he', -⟩ := feed_depth_live_error_on hc h hx minEnd hl
    exact ⟨e', he'⟩
  | ok depth =>
    obtain ⟨live, hlive, -⟩ := live_ok h hx hl
    exact Headline.OracleFeedDepth.feed_depth_not_ready hc x minEnd hlive hx.1 hr hin hm hn

/-- On the domain, with a live depth `depth` of the specification, an accepted feed depth `d`
    quoted in 6 decimals (byte 119 of the configuration is 6) is at most `depth`; the count `k` is
    at most the row count `(vals x)[H_N]!`, and every row below the row count was accepted, either
    not counted or counted with a completed depth at least `d`. -/
theorem feed_depth_six_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    {minEnd : Std.U64} {depth : Nat}
    (hl : RealSpec.OracleEvidence.classicLiveDepth (vals x) = .ok depth)
    (h6 : (vals x)[CONFIG_IMAGE + 119]! = 6) {d : Std.U128} {k : Std.Usize}
    (hf : m.feed_depth_usd x minEnd = ok (.Ok (d, k))) :
    d.val ≤ depth ∧ k.val ≤ (vals x)[H_N]! ∧
      ∀ r < (vals x)[H_N]!,
        row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r = .ok none ∨
          ∃ c, row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r = .ok (some c) ∧
            d.val ≤ c := by
  obtain ⟨live, hlive, hv⟩ := live_ok h hx hl
  rw [← hv]
  exact Headline.OracleFeedDepth.feed_depth_six hc hlive h6 hf

/-- On the domain, with a live depth `depth` of the specification, an accepted feed depth `u`
    quoted in 9 decimals (SOL) with the snapshot flag set is `sampledFloorUsdc d L 9` of the depth
    `d` of the rows (run from `depth`) and the lower bound `L` of the converter snapshot, with the
    count `k` of the rows. -/
theorem feed_depth_nine_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    {minEnd : Std.U64} {depth : Nat}
    (hl : RealSpec.OracleEvidence.classicLiveDepth (vals x) = .ok depth)
    (h9 : (vals x)[CONFIG_IMAGE + 119]! = 9) (hs : 0 < (vals x)[H_S]!) {u : Std.U128}
    {k : Std.Usize} (hf : m.feed_depth_usd x minEnd = ok (.Ok (u, k))) :
    ∃ d, rows (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val (List.range (vals x)[H_N]!)
        depth 0 = .ok (d, k.val) ∧
      Spec.OracleCaps.sampledFloorUsdc d
        (le (bytes (vals x) (ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 =
          some u.val := by
  obtain ⟨live, hlive, hv⟩ := live_ok h hx hl
  rw [← hv]
  exact Headline.OracleFeedDepth.feed_depth_nine hc hlive h9 hs hf

/-- The hypotheses of the theorems of this file hold for a concrete account: `zeros651` is in the
    domain. -/
theorem domain_witness : Domain zeros651 := domain_zeros651

end Headline.OracleFeedDepthDomain
