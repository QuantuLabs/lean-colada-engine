/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OracleFeedDepthDomain
public import Headline.OracleFeedDepth
public import Props.OracleEvidenceLayout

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
* `feed_depth_live_error_on`, `feed_depth_six_on`, `feed_depth_nine_on`,
  `feed_depth_first_row_on`, `feed_depth_decimals_on`, `feed_depth_conversion_on`: the condition
  on `classicLiveDepth` of the bytes in place of the callee's answer.
* `feed_depth_refusal_on`: every refusal of `feed_depth_usd` on the domain, a refusal of the live
  depth included, with no premise on the callee.
* `config_inside`, `lower_inside`, `config_inside_of_answer`, `lower_inside_of_answer`: after an
  accepted live depth the configuration, and with the snapshot flag the lower bound, are inside
  the data, so `feed_depth_usd` never refuses for a missing configuration or lower bound there.
* `domain_witness`, `classicLiveDepth_zeros651`, `feed_depth_zeros651`: on 651 zero bytes the
  domain holds, the live depth of the specification refuses with `InvalidAccountData`, and
  `feed_depth_usd` refuses with it.
* `liveOne`, `domain_liveOne`, `classicLiveDepth_liveOne`, `feedDepthUsd_liveOne`,
  `liveCap_liveOne`, `live_liveOne`, `feed_depth_liveOne`, `live_cap_liveOne`: on an account of
  2,506 bytes with one row, the live depth is accepted (2^16), `feed_depth_usd` at minimum end
  slot 0 accepts `(2^16, 1)` quoted in 6 decimals, and `live_cap` accepts 16,384.
* `notReady`, `decimals7`, `big` and `not_ready_witness`, `first_row_witness`,
  `decimals_witness`, `overflow_witness`, `live_cap_zeros651`: variants of that account on which
  the hypotheses of `feed_depth_not_ready_on`, `feed_depth_first_row_on`, `feed_depth_decimals_on`,
  `live_cap_overflow_on`, `live_cap_depth_error_on` and `live_cap_refusal_on` hold, closed by
  evaluation. The hypotheses that need the snapshot flag are witnessed in
  `Headline.OracleFeedDepthSnapshot` and `Headline.OracleFeedDepthSnapshotZero`.

Not established here: anything outside the domain, where the three functions fail
(`Interface.OracleFeedDepthDomain.FailsOutside`). In particular
`Headline.OracleFeedDepth.feed_depth_short` takes an answer `Ok` of `classic_live_depth` on an
account of at most 650 bytes, where the program's function fails: it has no counterpart here.
`Headline.OracleFeedDepth.feed_depth_config_missing` and
`Headline.OracleFeedDepth.feed_depth_lower_missing` have none either: their premises never hold
together for a model stated on the domain and failing outside it (`config_inside_of_answer`,
`lower_inside_of_answer`).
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

/-! ## Refusals of `feed_depth_usd` on the domain -/

/-- On the domain, the first refusing row `r` below the row count (every row before it accepted)
    gives the refusal of `feed_depth_usd`, with its code, when the live depth of the specification
    is accepted. -/
theorem feed_depth_first_row_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    (minEnd : Std.U64) {depth : Nat}
    (hl : RealSpec.OracleEvidence.classicLiveDepth (vals x) = .ok depth) {r : Nat}
    (hr : r < (vals x)[H_N]!)
    (hpre : ∀ r' < r, ∃ o, row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r' = .ok o)
    {c : Nat} (hrc : row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r = .error c) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) ∧ m.code e = c := by
  obtain ⟨live, hlive, -⟩ := live_ok h hx hl
  exact Headline.OracleFeedDepth.feed_depth_first_row hc x minEnd hlive hx.1 hr hpre hrc

/-- On the domain, after accepted rows from the live depth `depth` of the specification, a
    configuration quoted neither in 6 decimals nor in 9 decimals with the snapshot flag set makes
    `feed_depth_usd` refuse with `InvalidAccountData`. -/
theorem feed_depth_decimals_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    (minEnd : Std.U64) {depth : Nat}
    (hl : RealSpec.OracleEvidence.classicLiveDepth (vals x) = .ok depth) {d k : Nat}
    (hr : rows (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val (List.range (vals x)[H_N]!)
      depth 0 = .ok (d, k))
    (hcf : CONFIG_IMAGE + CONFIG_LEN ≤ (vals x).length) (h6 : (vals x)[CONFIG_IMAGE + 119]! ≠ 6)
    (h9 : ¬ ((vals x)[CONFIG_IMAGE + 119]! = 9 ∧ 0 < (vals x)[H_S]!)) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨live, hlive, hv⟩ := live_ok h hx hl
  subst hv
  exact Headline.OracleFeedDepth.feed_depth_decimals hc x minEnd hlive hx.1 hr hcf h6 h9

/-- On the domain, after accepted rows `(d, k)` from the live depth `depth` of the specification,
    in 9 decimals with the snapshot flag set and the lower bound `L` inside the data, a conversion
    `sampledFloorUsdc d L 9` that refuses makes `feed_depth_usd` refuse with
    `InvalidAccountData`. -/
theorem feed_depth_conversion_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    (minEnd : Std.U64) {depth : Nat}
    (hl : RealSpec.OracleEvidence.classicLiveDepth (vals x) = .ok depth) {d k : Nat}
    (hr : rows (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val (List.range (vals x)[H_N]!)
      depth 0 = .ok (d, k))
    (hcf : CONFIG_IMAGE + CONFIG_LEN ≤ (vals x).length) (h9 : (vals x)[CONFIG_IMAGE + 119]! = 9)
    (hs0 : 0 < (vals x)[H_S]!)
    (hlo : ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER + 16 ≤ (vals x).length)
    (hn : Spec.OracleCaps.sampledFloorUsdc d
      (le (bytes (vals x) (ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 = none) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨live, hlive, hv⟩ := live_ok h hx hl
  subst hv
  exact Headline.OracleFeedDepth.feed_depth_conversion hc x minEnd hlive hx.1 hr hcf h9 hs0 hlo hn

/-- On the domain, every refusal of `feed_depth_usd` is one of the above, with its code: a refusal
    of the live depth of the specification; or, from an accepted live depth `depth`, the first
    refusing row, or, after accepted rows `(d, k)`, a missing configuration, a quotation in
    neither 6 nor 9 decimals with the snapshot flag, a missing lower bound, or a conversion that
    refuses. The missing configuration and the missing lower bound never occur: they contradict
    the accepted live depth (`config_inside`, `lower_inside`). -/
theorem feed_depth_refusal_on (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) {x : Slice Std.U8} (hx : Domain x)
    (minEnd : Std.U64) {e : m.E} (he : m.feed_depth_usd x minEnd = ok (.Err e)) :
    RealSpec.OracleEvidence.classicLiveDepth (vals x) = .error (m.code e) ∨
    ∃ depth, RealSpec.OracleEvidence.classicLiveDepth (vals x) = .ok depth ∧
    ((∃ r < (vals x)[H_N]!,
      (∀ r' < r, ∃ o, row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r' = .ok o) ∧
      row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r = .error (m.code e)) ∨
    (∃ d k,
      rows (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val (List.range (vals x)[H_N]!)
        depth 0 = .ok (d, k) ∧
      (((vals x).length < CONFIG_IMAGE + CONFIG_LEN ∧ m.code e = INVALID_ACCOUNT_DATA) ∨
       (CONFIG_IMAGE + CONFIG_LEN ≤ (vals x).length ∧ (vals x)[CONFIG_IMAGE + 119]! ≠ 6 ∧
         ¬ ((vals x)[CONFIG_IMAGE + 119]! = 9 ∧ 0 < (vals x)[H_S]!) ∧
         m.code e = INVALID_ACCOUNT_DATA) ∨
       (CONFIG_IMAGE + CONFIG_LEN ≤ (vals x).length ∧ (vals x)[CONFIG_IMAGE + 119]! = 9 ∧
         0 < (vals x)[H_S]! ∧
         (vals x).length < ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER + 16 ∧
         m.code e = INVALID_INSTRUCTION_DATA) ∨
       (CONFIG_IMAGE + CONFIG_LEN ≤ (vals x).length ∧ (vals x)[CONFIG_IMAGE + 119]! = 9 ∧
         0 < (vals x)[H_S]! ∧
         ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER + 16 ≤ (vals x).length ∧
         Spec.OracleCaps.sampledFloorUsdc d
           (le (bytes (vals x) (ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 =
             none ∧
         m.code e = INVALID_ACCOUNT_DATA)))) := by
  cases hl : RealSpec.OracleEvidence.classicLiveDepth (vals x) with
  | error c =>
    obtain ⟨e', he', hce⟩ := feed_depth_live_error_on hc h hx minEnd hl
    rw [he] at he'
    simp only [Result.ok.injEq, core.result.Result.Err.injEq] at he'
    subst he'
    exact Or.inl (by rw [hce])
  | ok depth =>
    obtain ⟨live, hlive, hv⟩ := live_ok h hx hl
    subst hv
    have hs : H_S < (vals x).length := by unfold vals H_S; rw [List.length_map]; exact hx.1
    rcases Headline.OracleFeedDepth.feed_depth_refusal hc x minEnd hlive he with
      ⟨hle, -⟩ | ⟨-, hrow⟩ | ⟨-, hrest⟩
    · omega
    · exact Or.inr ⟨live.val, rfl, Or.inl hrow⟩
    · exact Or.inr ⟨live.val, rfl, Or.inr hrest⟩

/-! ## The configuration and the lower bound after an accepted live depth -/

/-- An accepted live depth of the specification has an accepted layout, which ends at the end of
    the data: the end of the rows, `rowsEnd n s` with `n` byte 649 and `s` byte 650, is at most
    the length. -/
theorem rowsEnd_le_of_live {l : List Nat} {depth : Nat}
    (hl : RealSpec.OracleEvidence.classicLiveDepth l = .ok depth) :
    RealSpec.OracleEvidence.rowsEnd l[649]! l[650]! ≤ l.length := by
  obtain ⟨⟨G, hG⟩, -⟩ := Props.OracleEvidenceLayout.classicLiveDepth_ok l depth hl
  exact (Props.OracleEvidenceLayout.layout_ok l _ _ G hG).1

/-- After an accepted live depth of the specification the configuration (325 bytes at 913) is
    inside the data, which has at least 1,558 bytes. The premises of
    `Headline.OracleFeedDepth.feed_depth_config_missing` on the live depth and on the length never
    hold together on the domain. -/
theorem config_inside {l : List Nat} {depth : Nat}
    (hl : RealSpec.OracleEvidence.classicLiveDepth l = .ok depth) :
    CONFIG_IMAGE + CONFIG_LEN ≤ l.length := by
  have h1 := rowsEnd_le_of_live hl
  unfold RealSpec.OracleEvidence.rowsEnd at h1
  simp only [CONFIG_IMAGE, CONFIG_LEN, RealSpec.OracleEvidence.ROWS] at h1 ⊢
  split at h1 <;> omega

/-- After an accepted live depth of the specification with the snapshot flag set (byte 650 not 0),
    the lower bound (16 bytes at `1558 + 944 n + 1285 + 216`) is inside the data: the converter's
    fixed block of 1,797 bytes and its rows come before the end of the layout. The premises of
    `Headline.OracleFeedDepth.feed_depth_lower_missing` on the live depth, the flag and the length
    never hold together on the domain. -/
theorem lower_inside {l : List Nat} {depth : Nat}
    (hl : RealSpec.OracleEvidence.classicLiveDepth l = .ok depth) (hs0 : 0 < l[H_S]!) :
    ROWS + ROW_LEN * l[H_N]! + C_SNAPSHOT + S_LOWER + 16 ≤ l.length := by
  have h1 := rowsEnd_le_of_live hl
  unfold RealSpec.OracleEvidence.rowsEnd at h1
  simp only [H_S, H_N, ROWS, ROW_LEN, C_SNAPSHOT, S_LOWER, RealSpec.OracleEvidence.ROWS,
    RealSpec.OracleEvidence.ROW_LEN, RealSpec.OracleEvidence.CONVERTER_FIXED] at h1 hs0 ⊢
  split at h1 <;> omega

/-- Every byte value of an account is below 256. -/
theorem vals_get_lt (x : Slice Std.U8) (i : Nat) : (vals x)[i]! < 256 := by
  by_cases hi : i < (vals x).length
  · rw [getElem!_pos (vals x) i hi]
    simp only [vals, List.getElem_map]
    have hb := (x.val[i]'(by simpa [vals] using hi)).hBounds
    simpa [UScalarTy.numBits] using hb
  · rw [getElem!_neg (vals x) i hi]
    decide

/-- The byte values of an account have its length. -/
theorem vals_length (x : Slice Std.U8) : (vals x).length = x.val.length := by
  simp only [vals, List.length_map]

/-- For a model stated on the domain and failing outside it, as the program is
    (`FailsOutside`), an answer `Ok live` of `classic_live_depth` on at most 10,485,760 bytes is
    the live depth of the specification, of value `live`. -/
theorem live_of_answer (h : Interface.OracleFeedDepthDomain.Refines m) (hf : FailsOutside m)
    {x : Slice Std.U8} {live : Std.U128} (hlive : m.classic_live_depth x = ok (.Ok live))
    (hmax : x.val.length ≤ 10485760) :
    RealSpec.OracleEvidence.classicLiveDepth (vals x) = .ok live.val := by
  by_cases h1 : x.val.length ≤ 650
  · obtain ⟨e, he⟩ := hf.classic_live_depth_short x h1
    rw [hlive] at he
    exact absurd he ok_not_fail
  by_cases h2 : 10 < (vals x)[649]! + (vals x)[650]!
  · obtain ⟨e, he⟩ := hf.classic_live_depth_rows x (by omega) h2
    rw [hlive] at he
    exact absurd he ok_not_fail
  obtain ⟨r, hr, hs⟩ := h.classic_live_depth x ⟨by omega, hmax, by omega⟩
  rw [hlive, Result.ok.injEq] at hr
  subst hr
  simp only [readR] at hs
  exact hs.symm

/-- For a model stated on the domain and failing outside it, an answer `Ok` of
    `classic_live_depth` puts the configuration inside the data, whatever the length: the premises
    of `Headline.OracleFeedDepth.feed_depth_config_missing` never hold together for such a model. -/
theorem config_inside_of_answer (h : Interface.OracleFeedDepthDomain.Refines m)
    (hf : FailsOutside m) {x : Slice Std.U8} {live : Std.U128}
    (hlive : m.classic_live_depth x = ok (.Ok live)) :
    CONFIG_IMAGE + CONFIG_LEN ≤ (vals x).length := by
  by_cases hmax : x.val.length ≤ 10485760
  · exact config_inside (live_of_answer h hf hlive hmax)
  · rw [vals_length]
    simp only [CONFIG_IMAGE, CONFIG_LEN]
    omega

/-- For a model stated on the domain and failing outside it, an answer `Ok` of
    `classic_live_depth` with the snapshot flag set puts the lower bound inside the data, whatever
    the length: the premises of `Headline.OracleFeedDepth.feed_depth_lower_missing` never hold
    together for such a model. -/
theorem lower_inside_of_answer (h : Interface.OracleFeedDepthDomain.Refines m)
    (hf : FailsOutside m) {x : Slice Std.U8} {live : Std.U128}
    (hlive : m.classic_live_depth x = ok (.Ok live)) (hs0 : 0 < (vals x)[H_S]!) :
    ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER + 16 ≤ (vals x).length := by
  by_cases hmax : x.val.length ≤ 10485760
  · exact lower_inside (live_of_answer h hf hlive hmax) hs0
  · have hn := vals_get_lt x H_N
    rw [vals_length]
    simp only [ROWS, ROW_LEN, C_SNAPSHOT, S_LOWER]
    omega

/-! ## An account of 651 zero bytes -/

/-- The hypotheses of the theorems of this file hold for a concrete account: `zeros651` is in the
    domain (`Interface.OracleFeedDepthDomain.domain_zeros651`, under the name of this file). -/
theorem domain_witness : Domain zeros651 := domain_zeros651

/-- A witness of the premise of `live_err` and `feed_depth_live_error_on`: on 651 zero bytes, the
    live depth of the specification refuses with `InvalidAccountData` (no row: the layout ends at
    byte 1,558, not at the account's length). -/
theorem classicLiveDepth_zeros651 :
    RealSpec.OracleEvidence.classicLiveDepth (vals zeros651) =
      .error RealSpec.OracleEvidence.INVALID_ACCOUNT_DATA := by
  have hv : vals zeros651 = List.replicate 651 0 := by
    simp only [vals, zeros651, Slice.from_val, List.map_replicate]
    rfl
  have hl : (List.replicate 651 (0 : Nat)).length = 651 := by rw [List.length_replicate]
  have h649 : (List.replicate 651 (0 : Nat))[RealSpec.OracleEvidence.H_N]! = 0 := by
    rw [RealSpec.OracleEvidence.H_N,
      getElem!_pos (List.replicate 651 (0 : Nat)) 649 (by rw [hl]; decide),
      List.getElem_replicate]
  have h650 : (List.replicate 651 (0 : Nat))[RealSpec.OracleEvidence.H_S]! = 0 := by
    rw [RealSpec.OracleEvidence.H_S,
      getElem!_pos (List.replicate 651 (0 : Nat)) 650 (by rw [hl]; decide),
      List.getElem_replicate]
  rw [hv]
  unfold RealSpec.OracleEvidence.classicLiveDepth RealSpec.OracleEvidence.layout
  rw [h649, h650]
  simp only [Nat.add_zero, List.range_zero, List.foldlM_nil, hl]
  rfl

/-- On 651 zero bytes, `feed_depth_usd` refuses with `InvalidAccountData`, for every minimum end
    slot: the hypotheses of `feed_depth_live_error_on` hold together. -/
theorem feed_depth_zeros651 (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) (minEnd : Std.U64) :
    ∃ e, m.feed_depth_usd zeros651 minEnd = ok (.Err e) ∧
      m.code e = RealSpec.OracleEvidence.INVALID_ACCOUNT_DATA :=
  feed_depth_live_error_on hc h domain_zeros651 minEnd classicLiveDepth_zeros651

/-! ## An account of one row with an accepted live depth -/

/-- Byte `i` of `liveOne`, a feed of one row: row counts 1 and 0 (bytes 649 and 650), contributor
    mask 1 (byte 294), configuration quoted in 6 decimals (byte 1,032, that is 913 + 119). The
    row's descriptor at 1,558 has one external (byte 1,560), one member (byte 1,572) and a derived
    binding (byte 1,573 is 2). Its ring at 1,958 opens with `MIMIRRNG` and has index 0 (byte
    2,006), version 1 (byte 2,008), newest slot 0, value 2^16 (byte 2,072), completed end slot 1
    (byte 2,406) and completed depth 2^24 (byte 2,441). The membership record at 2,502 is
    `1, 0, 0, 1`. Every other byte is 0. -/
def liveOneByte (i : Nat) : Nat :=
  if i = 294 ∨ i = 649 ∨ i = 1560 ∨ i = 1572 ∨ i = 2008 ∨ i = 2072 ∨ i = 2406 ∨ i = 2441 ∨
      i = 2502 ∨ i = 2505 then 1
  else if i = 1032 then 6
  else if i = 1573 then 2
  else if 1958 ≤ i ∧ i < 1966 then RealSpec.OracleEvidence.RING_MAGIC[i - 1958]!
  else 0

/-- An account of 2,506 bytes, `liveOneByte`: its layout ends with the membership record of its
    one row. -/
def liveOne : Slice Std.U8 :=
  Slice.from ((List.range 2506).map (fun i => ⟨BitVec.ofNat 8 (liveOneByte i)⟩))
    (length_le_max (by rw [List.length_map, List.length_range]; decide))

/-- An `Except` whose `toOption` is `some a` is `.ok a`. -/
theorem eq_ok_of_toOption {α : Type} {e : Except Nat α} {a : α} (h : e.toOption = some a) :
    e = .ok a := by
  cases e with
  | error c => cases h
  | ok v => cases h; rfl

/-- `liveOne` is in the domain. -/
theorem domain_liveOne : Domain liveOne := by
  unfold Domain
  decide +kernel

/-- A witness of the premise of `live_ok`: the live depth of the specification accepts `liveOne`,
    with the value 2^16 of its one counted row. -/
theorem classicLiveDepth_liveOne :
    RealSpec.OracleEvidence.classicLiveDepth (vals liveOne) = .ok 65536 :=
  eq_ok_of_toOption (by decide +kernel)

/-- From the live depth 2^16, the feed depth of the specification on `liveOne` at minimum end slot
    0 is `(2^16, 1)`: the row counts with completed depth 2^24, the quotation is in 6 decimals. -/
theorem feedDepthUsd_liveOne : feedDepthUsd (.ok 65536) (vals liveOne) 0 = .ok (65536, 1) :=
  eq_ok_of_toOption (by decide +kernel)

/-- From the live depth 2^16, the live cap of the specification on `liveOne` is
    `2^16 · 2500 / 10^4 = 16384` (one counted row). -/
theorem liveCap_liveOne : liveCap (.ok 65536) (vals liveOne) = .ok 16384 :=
  eq_ok_of_toOption (by decide +kernel)

/-- On `liveOne`, `classic_live_depth` returns `Ok` of value 2^16. -/
theorem live_liveOne (h : Interface.OracleFeedDepthDomain.Refines m) :
    ∃ live : Std.U128, m.classic_live_depth liveOne = ok (.Ok live) ∧ live.val = 65536 :=
  live_ok h domain_liveOne classicLiveDepth_liveOne

/-- On `liveOne`, `feed_depth_usd` at minimum end slot 0 returns `Ok (d, k)` with `d` of value 2^16
    and `k` of value 1, quoted in 6 decimals: with `domain_liveOne` and `classicLiveDepth_liveOne`,
    the hypotheses of `feed_depth_six_on` hold together. -/
theorem feed_depth_liveOne (h : Interface.OracleFeedDepthDomain.Refines m) :
    (vals liveOne)[CONFIG_IMAGE + 119]! = 6 ∧
      ∃ d k, m.feed_depth_usd liveOne 0#u64 = ok (.Ok (d, k)) ∧ d.val = 65536 ∧ k.val = 1 := by
  refine ⟨by decide +kernel, ?_⟩
  obtain ⟨r, hr, hs⟩ := h.feed_depth_usd liveOne 0#u64 domain_liveOne
  have h0 : (0#u64 : Std.U64).val = 0 := by decide
  rw [classicLiveDepth_liveOne, h0, feedDepthUsd_liveOne] at hs
  cases r with
  | Ok p =>
    simp only [readR, Except.ok.injEq, Prod.mk.injEq] at hs
    exact ⟨p.1, p.2, hr, hs.1, hs.2⟩
  | Err e => simp only [readR] at hs; cases hs

/-- On `liveOne`, `live_cap` returns `Ok` of value 16384: the hypothesis of `live_cap_le_cap_on`
    and `live_cap_budget_on` holds. -/
theorem live_cap_liveOne (h : Interface.OracleFeedDepthDomain.Refines m) :
    ∃ b : Std.U128, m.live_cap liveOne = ok (.Ok b) ∧ b.val = 16384 := by
  obtain ⟨r, hr, hs⟩ := h.live_cap liveOne domain_liveOne
  rw [classicLiveDepth_liveOne, liveCap_liveOne] at hs
  cases r with
  | Ok b =>
    simp only [readR, Except.ok.injEq] at hs
    exact ⟨b, hr, hs⟩
  | Err e => simp only [readR] at hs; cases hs

/-! ## Variants of the one-row account: witnesses of the refusals -/

/-- `e` is the refusal `c`, as a Boolean that the kernel evaluates. -/
def isError {α : Type} (e : Except Nat α) (c : Nat) : Bool :=
  match e with
  | .error c' => c' == c
  | .ok _ => false

/-- An `Except` that `isError` reads as the refusal `c` is `.error c`. -/
theorem eq_error_of_isError {α : Type} {e : Except Nat α} {c : Nat} (h : isError e c = true) :
    e = .error c := by
  cases e with
  | error c' => simp only [isError, beq_iff_eq] at h; rw [h]
  | ok v => simp only [isError] at h; cases h

/-- Byte `i` of `notReady`: `liveOneByte` with the ring version (byte 2,008) set to 0. -/
def notReadyByte (i : Nat) : Nat := if i = 2008 then 0 else liveOneByte i

/-- `liveOne` with ring version 0: its one row counts and its completed window is not ready. -/
def notReady : Slice Std.U8 :=
  Slice.from ((List.range 2506).map (fun i => ⟨BitVec.ofNat 8 (notReadyByte i)⟩))
    (length_le_max (by rw [List.length_map, List.length_range]; decide))

/-- Byte `i` of `decimals7`: `liveOneByte` with the configuration byte 1,032 set to 7. -/
def decimals7Byte (i : Nat) : Nat := if i = 1032 then 7 else liveOneByte i

/-- `liveOne` with its configuration quoted in 7 decimals. -/
def decimals7 : Slice Std.U8 :=
  Slice.from ((List.range 2506).map (fun i => ⟨BitVec.ofNat 8 (decimals7Byte i)⟩))
    (length_le_max (by rw [List.length_map, List.length_range]; decide))

/-- Byte `i` of `big`: `liveOneByte` with the ring's value and completed depth both 2^127 (bytes
    2,085 and 2,453 are 128, bytes 2,072 and 2,441 are 0). -/
def bigByte (i : Nat) : Nat :=
  if i = 2072 ∨ i = 2441 then 0 else if i = 2085 ∨ i = 2453 then 128 else liveOneByte i

/-- `liveOne` with value and completed depth 2^127. -/
def big : Slice Std.U8 :=
  Slice.from ((List.range 2506).map (fun i => ⟨BitVec.ofNat 8 (bigByte i)⟩))
    (length_le_max (by rw [List.length_map, List.length_range]; decide))

/-- `notReady` is in the domain. -/
theorem domain_notReady : Domain notReady := by
  unfold Domain
  decide +kernel

/-- `decimals7` is in the domain. -/
theorem domain_decimals7 : Domain decimals7 := by
  unfold Domain
  decide +kernel

/-- `big` is in the domain. -/
theorem domain_big : Domain big := by
  unfold Domain
  decide +kernel

/-- The live depth of the specification accepts `notReady` with value 2^16: the ring version is not
    read there. -/
theorem live_notReady : RealSpec.OracleEvidence.classicLiveDepth (vals notReady) = .ok 65536 :=
  eq_ok_of_toOption (by decide +kernel)

/-- The live depth of the specification accepts `decimals7` with value 2^16. -/
theorem live_decimals7 : RealSpec.OracleEvidence.classicLiveDepth (vals decimals7) = .ok 65536 :=
  eq_ok_of_toOption (by decide +kernel)

/-- The live depth of the specification accepts `big` with value 2^127. -/
theorem live_big : RealSpec.OracleEvidence.classicLiveDepth (vals big) = .ok (2 ^ 127) :=
  eq_ok_of_toOption (by decide +kernel)

/-- Witness of `feed_depth_not_ready_on`: on `notReady` at minimum end slot 0, row 0 is inside the
    data, counts and has ring version 0; every hypothesis is closed by evaluation. -/
theorem not_ready_witness (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) :
    ∃ e, m.feed_depth_usd notReady 0#u64 = ok (.Err e) :=
  feed_depth_not_ready_on hc h domain_notReady 0#u64 (r := 0) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (Or.inl (by decide +kernel))

/-- Witness of `feed_depth_first_row_on`: on `notReady`, from the live depth 2^16, row 0 is the
    first refusing row, with `WINDOW_NOT_READY`, and `feed_depth_usd` refuses with it. -/
theorem first_row_witness (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) :
    ∃ e, m.feed_depth_usd notReady 0#u64 = ok (.Err e) ∧ m.code e = WINDOW_NOT_READY :=
  feed_depth_first_row_on hc h domain_notReady 0#u64 live_notReady (r := 0) (by decide +kernel)
    (fun r' hr' => absurd hr' (Nat.not_lt_zero r')) (eq_error_of_isError (by decide +kernel))

/-- Witness of `feed_depth_decimals_on`: on `decimals7`, after the accepted rows `(2^16, 1)`, the
    configuration is inside the data and quoted in 7 decimals, and `feed_depth_usd` refuses with
    `InvalidAccountData`. -/
theorem decimals_witness (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) :
    ∃ e, m.feed_depth_usd decimals7 0#u64 = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA :=
  feed_depth_decimals_on hc h domain_decimals7 0#u64 live_decimals7 (d := 65536) (k := 1)
    (eq_ok_of_toOption (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Witness of `live_cap_overflow_on`: on `big`, `feed_depth_usd` at minimum end slot 0 accepts
    `(2^127, 1)` and `2^127 · 2500` leaves 128 bits, so `live_cap` refuses with
    `InvalidAccountData`. -/
theorem overflow_witness (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) :
    ∃ e, m.live_cap big = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  obtain ⟨r, hr, hs⟩ := h.feed_depth_usd big 0#u64 domain_big
  have hf : feedDepthUsd (.ok (2 ^ 127)) (vals big) (0#u64 : Std.U64).val = .ok (2 ^ 127, 1) :=
    eq_ok_of_toOption (by decide +kernel)
  rw [live_big, hf] at hs
  cases r with
  | Ok p =>
    simp only [readR, Except.ok.injEq, Prod.mk.injEq] at hs
    refine live_cap_overflow_on hc h domain_big (d := p.1) (k := p.2) hr ?_
    rw [hs.1, hs.2]
    decide
  | Err e => simp only [readR] at hs; cases hs

/-- Witness of `live_cap_depth_error_on` and `live_cap_refusal_on`: on 651 zero bytes `live_cap`
    refuses with `InvalidAccountData`. -/
theorem live_cap_zeros651 (hc : Interface.OracleFeedDepth.Refines m)
    (h : Interface.OracleFeedDepthDomain.Refines m) :
    ∃ e, m.live_cap zeros651 = ok (.Err e) ∧
      m.code e = RealSpec.OracleEvidence.INVALID_ACCOUNT_DATA := by
  obtain ⟨e', he', hc'⟩ := feed_depth_zeros651 hc h 0#u64
  obtain ⟨e, he, hce⟩ := live_cap_depth_error_on hc h domain_zeros651 he'
  exact ⟨e, he, hce.trans hc'⟩

end Headline.OracleFeedDepthDomain
