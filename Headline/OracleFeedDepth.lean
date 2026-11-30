/-
  Headline theorems on the extracted `feed_depth_usd` and `live_cap` of `oracle::admission`, from
  `Interface.OracleFeedDepth`, for every answer of `classic_live_depth`: its error is passed on;
  short data is refused; an accepted 6-decimal depth is at most the live depth and at most the
  completed depth of every counted row; a counted row whose window is not ready refuses; a
  9-decimal depth is the conversion of the rows' depth through the snapshot's lower bound; an
  accepted live cap is the budget of that depth and never passes the FeedOI cap; `live_cap` refuses
  exactly on a refusal of that feed depth (same code) or on a budget product that leaves 128 bits
  (`InvalidAccountData`).
-/
module
public import Interface.OracleFeedDepth
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleFeedDepth
open Interface Interface.OracleFeedDepth Spec.OracleFeedDepth

/-- An error of the live depth is the answer of `feed_depth_usd`; it never panics. -/
theorem feed_depth_live_error {m : Model} (h : Refines m) (x : Slice Std.U8) (minEnd : Std.U64)
    {e : m.E} (hl : m.classic_live_depth x = ok (.Err e)) :
    ∃ e', m.feed_depth_usd x minEnd = ok (.Err e') ∧ m.code e' = m.code e :=
  (h.feed_depth_usd x minEnd _ hl).spec_err rfl

/-- On data of at most 650 bytes (no snapshot flag byte), a live depth gives `InvalidAccountData`;
    it never panics. -/
theorem feed_depth_short {m : Model} (h : Refines m) (x : Slice Std.U8) (minEnd : Std.U64)
    {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live)) (hs : x.val.length ≤ 650) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have hv : (vals x).length ≤ H_S := by unfold vals H_S; rw [List.length_map]; exact hs
  exact (h.feed_depth_usd x minEnd _ hl).spec_err (feedDepthUsd_short live.val minEnd.val hv)

theorem okE {m : Model} (h : Refines m) {x : Slice Std.U8} {minEnd : Std.U64} {live : Std.U128}
    (hl : m.classic_live_depth x = ok (.Ok live)) {d : Std.U128} {k : Std.Usize}
    (hx : m.feed_depth_usd x minEnd = ok (.Ok (d, k))) :
    feedDepthUsd (.ok live.val) (vals x) minEnd.val = .ok (d.val, k.val) :=
  (h.feed_depth_usd x minEnd _ hl).ok_spec hx

/-- An accepted feed depth `d` quoted in 6 decimals (byte 119 of the configuration is 6) is at most
    the live depth and at most the completed depth of every counted row `r < n`; every row `r < n`
    was accepted, and the count `k` is at most `n`. -/
theorem feed_depth_six {m : Model} (h : Refines m) {x : Slice Std.U8} {minEnd : Std.U64}
    {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live))
    (h6 : (vals x)[CONFIG_IMAGE + 119]! = 6) {d : Std.U128} {k : Std.Usize}
    (hx : m.feed_depth_usd x minEnd = ok (.Ok (d, k))) :
    d.val ≤ live.val ∧ k.val ≤ (vals x)[H_N]! ∧
      ∀ r < (vals x)[H_N]!, row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r = .ok none ∨
        ∃ c, row (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val r = .ok (some c) ∧
          d.val ≤ c :=
  feedDepthUsd_six h6 (okE h hl hx)

/-- A counted row `r < n` (inside the data, its mask bit set) whose completed window is not ready
    (version not 1, end slot 0 or before `minEnd`, or completed depth 0) makes `feed_depth_usd`
    refuse; it never panics. -/
theorem feed_depth_not_ready {m : Model} (h : Refines m) (x : Slice Std.U8) (minEnd : Std.U64)
    {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live)) (hs : 650 < x.val.length)
    {r : Nat} (hr : r < (vals x)[H_N]!) (hin : ringAt r + RING_LEN ≤ (vals x).length)
    (hm : le (bytes (vals x) MASK_AT 8) &&& maskBit (bytes (vals x) (ringAt r) RING_LEN)[48]! ≠ 0)
    (hn : le (bytes (bytes (vals x) (ringAt r) RING_LEN) 50 2) ≠ 1 ∨
      le (bytes (bytes (vals x) (ringAt r) RING_LEN) 448 8) = 0 ∨
      le (bytes (bytes (vals x) (ringAt r) RING_LEN) 448 8) < minEnd.val ∨
      le (bytes (bytes (vals x) (ringAt r) RING_LEN) 480 16) = 0) :
    ∃ e, m.feed_depth_usd x minEnd = ok (.Err e) := by
  have hv : H_S < (vals x).length := by unfold vals H_S; rw [List.length_map]; exact hs
  obtain ⟨e', he'⟩ := feedDepthUsd_row_error (depth := live.val) hv hr (row_not_ready hin hm hn)
  obtain ⟨e, hx, -⟩ := (h.feed_depth_usd x minEnd _ hl).spec_err he'
  exact ⟨e, hx⟩

/-- An accepted feed depth quoted in 9 decimals (SOL) with the snapshot flag set is
    `sampledFloorUsdc d L 9` (that is `⌊d · L · 10^6 / (10^9 · 2^64)⌋`) of the depth `d` of the
    rows and the lower bound `L` of the converter snapshot, with the count of the rows. -/
theorem feed_depth_nine {m : Model} (h : Refines m) {x : Slice Std.U8} {minEnd : Std.U64}
    {live : Std.U128} (hl : m.classic_live_depth x = ok (.Ok live))
    (h9 : (vals x)[CONFIG_IMAGE + 119]! = 9) (hs : 0 < (vals x)[H_S]!) {u : Std.U128}
    {k : Std.Usize} (hx : m.feed_depth_usd x minEnd = ok (.Ok (u, k))) :
    ∃ d, rows (vals x) (le (bytes (vals x) MASK_AT 8)) minEnd.val (List.range (vals x)[H_N]!)
        live.val 0 = .ok (d, k.val) ∧
      Spec.OracleCaps.sampledFloorUsdc d
        (le (bytes (vals x) (ROWS + ROW_LEN * (vals x)[H_N]! + C_SNAPSHOT + S_LOWER) 16)) 9 =
          some u.val :=
  feedDepthUsd_nine h9 hs (okE h hl hx)

/-- An accepted live cap is at most the FeedOI cap of 5 · 10^10 (quote e6). -/
theorem live_cap_le_cap {m : Model} (h : Refines m) {x : Slice Std.U8}
    {r : core.result.Result Std.U128 m.E} (hl : m.classic_live_depth x = ok r) {b : Std.U128}
    (hx : m.live_cap x = ok (.Ok b)) : b.val ≤ RealSpec.OracleBudget.feedOiCap :=
  liveCap_le_cap ((h.live_cap x r hl).ok_spec hx)

/-- An accepted live cap is `min(d · multiple(k) / 10^4, 5 · 10^10)` for the accepted feed depth
    `(d, k)` of `feed_depth_usd x 0`, the multiple being 2,500 bps for one counted row and 10,000
    otherwise; it never panics. -/
theorem live_cap_budget {m : Model} (h : Refines m) {x : Slice Std.U8}
    {r : core.result.Result Std.U128 m.E} (hl : m.classic_live_depth x = ok r) {b : Std.U128}
    (hx : m.live_cap x = ok (.Ok b)) :
    ∃ d k, m.feed_depth_usd x 0#u64 = ok (.Ok (d, k)) ∧
      d.val * RealSpec.OracleBudget.multiple k.val < 2 ^ 128 ∧
      b.val = min (d.val * RealSpec.OracleBudget.multiple k.val / 10000)
        RealSpec.OracleBudget.feedOiCap := by
  obtain ⟨d, k, hf, hlt, hb⟩ := liveCap_ok ((h.live_cap x r hl).ok_spec hx)
  obtain ⟨v, hv, hvv⟩ := (h.feed_depth_usd x 0#u64 r hl).spec_ok hf
  obtain ⟨dv, kv⟩ := v
  simp only [Prod.mk.injEq] at hvv
  obtain ⟨rfl, rfl⟩ := hvv
  exact ⟨dv, kv, hv, hlt, hb⟩

/-- A refusal of `feed_depth_usd x 0` is the answer of `live_cap` (same code); it never panics. -/
theorem live_cap_depth_error {m : Model} (h : Refines m) {x : Slice Std.U8}
    {r : core.result.Result Std.U128 m.E} (hl : m.classic_live_depth x = ok r) {e' : m.E}
    (hf : m.feed_depth_usd x 0#u64 = ok (.Err e')) :
    ∃ e, m.live_cap x = ok (.Err e) ∧ m.code e = m.code e' := by
  have hs : feedDepthUsd (Interface.readR m.code (·.val) r) (vals x) 0 = .error (m.code e') :=
    (h.feed_depth_usd x 0#u64 r hl).err_spec hf
  refine (h.live_cap x r hl).spec_err ?_
  simp only [liveCap, hs]

/-- An accepted feed depth `(d, k)` of `feed_depth_usd x 0` whose budget product `d · multiple(k)`
    leaves 128 bits makes `live_cap` refuse with `InvalidAccountData`; it never panics. -/
theorem live_cap_overflow {m : Model} (h : Refines m) {x : Slice Std.U8}
    {r : core.result.Result Std.U128 m.E} (hl : m.classic_live_depth x = ok r) {d : Std.U128}
    {k : Std.Usize} (hf : m.feed_depth_usd x 0#u64 = ok (.Ok (d, k)))
    (ho : 2 ^ 128 ≤ d.val * RealSpec.OracleBudget.multiple k.val) :
    ∃ e, m.live_cap x = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA := by
  have hs : feedDepthUsd (Interface.readR m.code (·.val) r) (vals x) 0 = .ok (d.val, k.val) :=
    (h.feed_depth_usd x 0#u64 r hl).ok_spec hf
  refine (h.live_cap x r hl).spec_err ?_
  have hb : RealSpec.OracleBudget.budget d.val (RealSpec.OracleBudget.multiple k.val) = none := by
    unfold RealSpec.OracleBudget.budget
    rw [if_neg (Nat.not_lt.mpr ho)]
  simp only [liveCap, hs, hb]

/-- Every refusal of `live_cap` is one of the two above: a refusal of `feed_depth_usd x 0` with
    its code, or `InvalidAccountData` after an accepted feed depth `(d, k)` whose product
    `d · multiple(k)` leaves 128 bits. -/
theorem live_cap_refusal {m : Model} (h : Refines m) {x : Slice Std.U8}
    {r : core.result.Result Std.U128 m.E} (hl : m.classic_live_depth x = ok r) {e : m.E}
    (hx : m.live_cap x = ok (.Err e)) :
    (∃ e', m.feed_depth_usd x 0#u64 = ok (.Err e') ∧ m.code e' = m.code e) ∨
    ∃ d k, m.feed_depth_usd x 0#u64 = ok (.Ok (d, k)) ∧
      2 ^ 128 ≤ d.val * RealSpec.OracleBudget.multiple k.val ∧
      m.code e = INVALID_ACCOUNT_DATA := by
  have hs := (h.live_cap x r hl).err_spec hx
  unfold liveCap at hs
  have hF := h.feed_depth_usd x 0#u64 r hl
  cases hf : feedDepthUsd (Interface.readR m.code (·.val) r) (vals x) 0 with
  | error c =>
    rw [hf] at hs
    simp only [Except.error.injEq] at hs
    obtain ⟨e', he', hc⟩ := hF.spec_err (c := c) hf
    exact Or.inl ⟨e', he', hc.trans hs⟩
  | ok p =>
    obtain ⟨d', k'⟩ := p
    rw [hf] at hs
    simp only at hs
    obtain ⟨⟨d, k⟩, hv, hvv⟩ := hF.spec_ok hf
    simp only [Prod.mk.injEq] at hvv
    obtain ⟨rfl, rfl⟩ := hvv
    unfold RealSpec.OracleBudget.budget at hs
    by_cases hc : d.val * RealSpec.OracleBudget.multiple k.val < 2 ^ 128
    · rw [if_pos hc] at hs; cases hs
    · rw [if_neg hc] at hs
      simp only [Except.error.injEq] at hs
      exact Or.inr ⟨d, k, hv, Nat.le_of_not_lt hc, hs.symm⟩

end Headline.OracleFeedDepth
