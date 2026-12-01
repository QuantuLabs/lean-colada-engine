/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.NetFloor

/-!
# Headline theorems on the extracted `net_exposure_above_floor_allowed` and `point_value_cmp`

Headline theorems on the extracted `net_exposure_above_floor_allowed` and `point_value_cmp`
(programs/engine at the program candidate d8a4d29f), from `Interface.NetFloor` and the
specification of `Spec/NetFloorM.lean`.

Rust source: `accounting/solvency.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.NetFloor` gives it.

The theorems take the `Refines` statements of `Interface.NetFloor` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.NetFloor
open Interface.NetFloor RealSpec.NetM RealSpec.NetFloorM

variable {m : Model}

/-- `net_exposure_above_floor_allowed` answers on every input: it does not panic and does not
    fail an arithmetic check. -/
theorem total (h : Refines m) (c : m.C) (g0 : Std.U128) (n0 : Std.U64) (s0 : Option m.S)
    (buy : Bool) (point backing : Std.U64) :
    ∃ b, m.net_exposure_above_floor_allowed c g0 n0 s0 buy point backing = ok b :=
  ⟨_, h.net_exposure_above_floor_allowed c g0 n0 s0 buy point backing⟩

/-- The function is the two rules together: the trade is within the cap (3,000 bps) after the
    trade, and the trade's own side before the trade is not held. -/
theorem eq_within_not_held (h : Refines m) (c : m.C) (g0 : Std.U128) (n0 : Std.U64)
    (s0 : Option m.S) (buy : Bool) (point backing : Std.U64) :
    m.net_exposure_above_floor_allowed c g0 n0 s0 buy point backing =
      ok (within ((m.long c).map (·.val)) (m.gross c).val buy point.val backing.val 3000 &&
        !held g0.val n0.val (s0.map fun s => ((m.sideLong s).val, (m.sideShortEntry s).val))
          buy point.val) :=
  h.net_exposure_above_floor_allowed c g0 n0 s0 buy point backing

/-- With side aggregates of long base `long` on the candidate, the function answers true exactly
    when the lead after the trade fits the cap, `lead · point · 10000 ≤ backing · 3000 · 2^64`,
    and the trade's own side before the trade is not held. -/
theorem allowed_iff (h : Refines m) {c : m.C} {long : Std.U128} (hc : m.long c = some long)
    (g0 : Std.U128) (n0 : Std.U64) (s0 : Option m.S) (buy : Bool) (point backing : Std.U64) :
    m.net_exposure_above_floor_allowed c g0 n0 s0 buy point backing = ok true ↔
      lead buy long.val (m.gross c).val * point.val * 10000 ≤ backing.val * 3000 * 2 ^ 64 ∧
        held g0.val n0.val (s0.map fun s => ((m.sideLong s).val, (m.sideShortEntry s).val))
          buy point.val = false := by
  rw [h.net_exposure_above_floor_allowed, hc, Result.ok.injEq]
  exact RealSpec.NetFloorM.allowed_iff

/-- A trade the function accepts, on a candidate with side aggregates, has its lead within the
    cap: `lead · point · 10000 ≤ backing · 3000 · 2^64`. -/
theorem lead_le_cap (h : Refines m) {c : m.C} {long : Std.U128} (hc : m.long c = some long)
    {g0 : Std.U128} {n0 : Std.U64} {s0 : Option m.S} {buy : Bool} {point backing : Std.U64}
    (ha : m.net_exposure_above_floor_allowed c g0 n0 s0 buy point backing = ok true) :
    lead buy long.val (m.gross c).val * point.val * 10000 ≤ backing.val * 3000 * 2 ^ 64 :=
  ((allowed_iff h hc g0 n0 s0 buy point backing).1 ha).1

/-- Without side aggregates before the trade, nothing is held: the function answers as
    `net_exposure_within_limit` at `NET_CAP_BPS`. -/
theorem none_before (h : Refines m) (c : m.C) (g0 : Std.U128) (n0 : Std.U64) (buy : Bool)
    (point backing : Std.U64) :
    m.net_exposure_above_floor_allowed c g0 n0 none buy point backing =
      m.net_exposure_within_limit c buy point backing m.net_cap_bps := by
  rw [h.net_exposure_above_floor_allowed, h.net_exposure_within_limit, h.net_cap_bps]
  exact congrArg ok (allowed_none_before _ _ _ _ _ _ _)

/-- A side without entries before the trade is not held (a buy when the longs' entry notional
    `n0 - shortEntry` is 0, a sell when the shorts' entry notional is 0): the function answers as
    `net_exposure_within_limit` at `NET_CAP_BPS`. -/
theorem no_entry (h : Refines m) (c : m.C) (g0 : Std.U128) (n0 : Std.U64) {s : m.S} {buy : Bool}
    (he : (buy = true ∧ n0.val - (m.sideShortEntry s).val = 0) ∨
      (buy = false ∧ (m.sideShortEntry s).val = 0)) (point backing : Std.U64) :
    m.net_exposure_above_floor_allowed c g0 n0 (some s) buy point backing =
      m.net_exposure_within_limit c buy point backing m.net_cap_bps := by
  rw [h.net_exposure_above_floor_allowed, h.net_exposure_within_limit, h.net_cap_bps]
  congr 1
  show (within ((m.long c).map (·.val)) (m.gross c).val buy point.val backing.val cap &&
    !held g0.val n0.val (some ((m.sideLong s).val, (m.sideShortEntry s).val)) buy point.val) = _
  rw [not_held_no_entry he, Bool.not_false, Bool.and_true]

/-- For every 128-bit base and 64-bit point, quote and bps, `point_value_cmp` returns (no panic,
    no failed check) the exact comparison of `base · point · 10000` and `quote · bps · 2^64`, the
    two products taken as natural numbers. The theorem states the returned value only.

    The model is that of `Interface.NetFloor` (solvency.rs:822 at commit d8a4d29f, with
    `net_exposure_above_floor_allowed`). For the release tree 5b65de6c the same comparison is
    `Headline.PointValueCmp.exact`, on the model of `Interface.PointValueCmp`, which has this one
    function. -/
theorem point_value_cmp_exact (h : Refines m) (base : Std.U128) (point quote bps : Std.U64) :
    m.point_value_cmp base point quote bps =
      ok (compare (base.val * point.val * 10000) (quote.val * bps.val * 2 ^ 64)) :=
  h.point_value_cmp base point quote bps

/-- The constants: `NET_FLOOR_DEFAULT_BPS` is 500, `NET_CAP_BPS` 3,000 and `NET_SIDE_GAIN_BPS`
    300. -/
theorem constants (h : Refines m) :
    m.net_floor_default_bps.val = 500 ∧ m.net_cap_bps.val = 3000 ∧
      m.net_side_gain_bps.val = 300 :=
  ⟨h.net_floor_default_bps, h.net_cap_bps, h.net_side_gain_bps⟩

end Headline.NetFloor
