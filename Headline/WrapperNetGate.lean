/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.NetFloor
public import Spec.WrapperNetGate

/-!
# Headline theorems on the net exposure test of `open_finalize`

The net exposure test of `open_finalize` (programs/colada-wrapper, `instructions/
collateral_vnext.rs`:3326-3352, at the program candidate d8a4d29f) written by hand over the
extracted `net_exposure_within_limit` and `net_exposure_above_floor_allowed`: `gateX` is a hand
specification of unextracted wrapper code, composed with `Interface.NetFloor`; the wrapper is not
extracted. `gateX_eq` shows that it answers the gate of `Spec/WrapperNetGate.lean`; the limit
rules, the refusal condition, the bound on an accepted lead and the comparison with the test of
65ad1449 (`gateX65`, by hand over `Interface.Net`) follow.

The theorems take the `Refines` statements of `Interface.NetFloor` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.WrapperNetGate
open Interface.NetFloor RealSpec.NetM RealSpec.NetFloorM RealSpec.WrapperNetGate

/-- The wrapper's test at d8a4d29f as the wrapper source writes it, by hand over the extracted
    functions: with a secure step nothing is tested; the stored floor 0 is read as
    `NET_FLOOR_DEFAULT_BPS`; at 10,000 bps or more nothing is tested; otherwise the open is refused
    with `NetExposureLimitExceeded` when `net_exposure_within_limit` at the limit read answers false
    and then `net_exposure_above_floor_allowed`, on the same backing, answers false. `none` lets
    the open go on, `some n` refuses it with the error number `n`. -/
def gateX (m : Model) (secure : Bool) (c : m.C) (g0 : Std.U128) (n0 : Std.U64)
    (s0 : Option m.S) (buy : Bool) (point backing : Std.U64) (raw : Std.U16) :
    Result (Option Nat) :=
  if secure then ok none
  else
    let l : Std.U16 := if raw.val = 0 then m.net_floor_default_bps else raw
    if l.val < 10000 then do
      let w ← m.net_exposure_within_limit c buy point backing l
      if w then ok none
      else do
        let a ← m.net_exposure_above_floor_allowed c g0 n0 s0 buy point backing
        ok (if a then none else some (m.num m.net_exposure_limit_exceeded))
    else ok none

/-- The wrapper's test at 65ad1449, by hand over the extracted `net_exposure_within_limit`: the
    stored limit 0 read as 1,000, one call. -/
def gateX65 (m : Interface.Net.Model) (secure : Bool) (c : m.C) (buy : Bool)
    (point backing : Std.U64) (raw : Std.U16) : Result (Option Nat) :=
  if secure then ok none
  else
    let l : Std.U16 := if raw.val = 0 then 1000#u16 else raw
    if l.val < 10000 then do
      let w ← m.net_exposure_within_limit c buy point backing l
      ok (if w then none else some (m.num m.net_exposure_limit_exceeded))
    else ok none

variable {m : Model}

/-- The limit the wrapper passes is the limit read: `NET_FLOOR_DEFAULT_BPS` for a stored 0, the
    stored value otherwise. -/
theorem limit_val (h : Refines m) (raw : Std.U16) :
    (if raw.val = 0 then m.net_floor_default_bps else raw).val = limitRead raw.val := by
  unfold limitRead
  by_cases hz : raw.val = 0
  · rw [if_pos hz, if_pos hz, h.net_floor_default_bps]
  · rw [if_neg hz, if_neg hz]

/-- The limit of 65ad1449 is its limit read: 1,000 for a stored 0, the stored value otherwise. -/
theorem limit65_val (raw : Std.U16) :
    (if raw.val = 0 then 1000#u16 else raw).val = limitRead65 raw.val := by
  unfold limitRead65
  by_cases hz : raw.val = 0
  · rw [if_pos hz, if_pos hz]; rfl
  · rw [if_neg hz, if_neg hz]

/-- The hand-written test over the extracted functions answers the gate of
    `Spec/WrapperNetGate.lean` on the candidate's aggregates and the aggregates before the
    trade. -/
theorem gateX_eq (h : Refines m) (secure : Bool) (c : m.C) (g0 : Std.U128) (n0 : Std.U64)
    (s0 : Option m.S) (buy : Bool) (point backing : Std.U64) (raw : Std.U16) :
    gateX m secure c g0 n0 s0 buy point backing raw =
      ok (gate secure ((m.long c).map (·.val)) (m.gross c).val g0.val n0.val
        (s0.map fun s => ((m.sideLong s).val, (m.sideShortEntry s).val)) buy point.val
        backing.val raw.val) := by
  cases secure with
  | true => exact congrArg ok (gate_secure _ _ _ _ _ _ _ _ _).symm
  | false =>
    have hL := limit_val h raw
    unfold gateX gate
    rw [← hL]
    generalize (if raw.val = 0 then m.net_floor_default_bps else raw) = l
    by_cases hlt : l.val < 10000
    · simp only [hlt, ↓reduceIte, h.net_exposure_within_limit,
        h.net_exposure_above_floor_allowed, h.net_code, bind_tc_ok, Bool.false_eq_true]
      cases within ((m.long c).map (·.val)) (m.gross c).val buy point.val backing.val l.val <;>
        cases allowed ((m.long c).map (·.val)) (m.gross c).val g0.val n0.val
          (s0.map fun s => ((m.sideLong s).val, (m.sideShortEntry s).val)) buy point.val
          backing.val <;>
        simp
    · simp [hlt]

/-- The hand-written test of 65ad1449 over the extracted `net_exposure_within_limit` answers
    `gate65`. -/
theorem gateX65_eq {m : Interface.Net.Model} (h : Interface.Net.Refines m) (secure : Bool)
    (c : m.C) (buy : Bool) (point backing : Std.U64) (raw : Std.U16) :
    gateX65 m secure c buy point backing raw =
      ok (gate65 secure ((m.long c).map (·.val)) (m.gross c).val buy point.val backing.val
        raw.val) := by
  cases secure with
  | true => simp [gateX65, gate65]
  | false =>
    have hL := limit65_val raw
    unfold gateX65 gate65
    rw [← hL]
    generalize (if raw.val = 0 then 1000#u16 else raw) = l
    by_cases hlt : l.val < 10000
    · simp only [hlt, ↓reduceIte, h.net_exposure_within_limit, h.net_code, bind_tc_ok,
        Bool.false_eq_true]
      cases within ((m.long c).map (·.val)) (m.gross c).val buy point.val backing.val l.val <;>
        simp
    · simp [hlt]

/-- A stored floor of 10,000 bps or more turns the test off: the open goes on. -/
theorem skip (h : Refines m) {raw : Std.U16} (hr : 10000 ≤ raw.val) (secure : Bool) (c : m.C)
    (g0 : Std.U128) (n0 : Std.U64) (s0 : Option m.S) (buy : Bool) (point backing : Std.U64) :
    gateX m secure c g0 n0 s0 buy point backing raw = ok none := by
  rw [gateX_eq h, gate_skip hr]

/-- A stored floor of 0 is the floor `NET_FLOOR_DEFAULT_BPS`: the test answers the same for
    both. -/
theorem zero_is_default (h : Refines m) (secure : Bool) (c : m.C) (g0 : Std.U128)
    (n0 : Std.U64) (s0 : Option m.S) (buy : Bool) (point backing : Std.U64) :
    gateX m secure c g0 n0 s0 buy point backing 0#u16 =
      gateX m secure c g0 n0 s0 buy point backing m.net_floor_default_bps := by
  have h0 : (0#u16 : Std.U16).val = 0 := rfl
  rw [gateX_eq h, gateX_eq h, h0, h.net_floor_default_bps]
  exact congrArg ok (gate_zero _ _ _ _ _ _ _ _ _)

/-- An open that `net_exposure_within_limit` accepts at the limit read goes on: below the floor
    the test is the call of 65ad1449 alone. -/
theorem accepts_of_within {secure : Bool} {c : m.C} {g0 : Std.U128} {n0 : Std.U64}
    {s0 : Option m.S} {buy : Bool} {point backing : Std.U64} {raw : Std.U16}
    (hw : m.net_exposure_within_limit c buy point backing
      (if raw.val = 0 then m.net_floor_default_bps else raw) = ok true) :
    gateX m secure c g0 n0 s0 buy point backing raw = ok none := by
  cases secure with
  | true => rfl
  | false =>
    unfold gateX
    generalize (if raw.val = 0 then m.net_floor_default_bps else raw) = l at hw ⊢
    by_cases hlt : l.val < 10000
    · simp only [Bool.false_eq_true, ↓reduceIte, hlt, hw, bind_tc_ok]
    · simp only [Bool.false_eq_true, ↓reduceIte, hlt]

/-- When the limit read is at least `NET_CAP_BPS` (3,000 bps), the test is the test of 65ad1449
    on every input. -/
theorem eq_old_of_cap_le (h : Refines m) {raw : Std.U16} (hf : cap ≤ limitRead raw.val)
    (secure : Bool) (c : m.C) (g0 : Std.U128) (n0 : Std.U64) (s0 : Option m.S) (buy : Bool)
    (point backing : Std.U64) :
    gateX m secure c g0 n0 s0 buy point backing raw =
      gateX65 m.toModel secure c buy point backing raw := by
  rw [gateX_eq h, gateX65_eq h.toRefines, gate_eq_gate65 hf]

/-- Without a secure step and below 10,000 bps, an open on a candidate with side aggregates of
    long base `long` is refused, with `NetExposureLimitExceeded` (131), exactly when its lead
    valued at the point passes the limit read and, either passes 3,000 bps too, or the trade's own
    side before the trade is held. -/
theorem refused_iff (h : Refines m) {c : m.C} {long : Std.U128} (hc : m.long c = some long)
    {raw : Std.U16} (hr : limitRead raw.val < 10000) (g0 : Std.U128) (n0 : Std.U64)
    (s0 : Option m.S) (buy : Bool) (point backing : Std.U64) :
    gateX m false c g0 n0 s0 buy point backing raw = ok (some 131) ↔
      backing.val * limitRead raw.val * 2 ^ 64 <
          lead buy long.val (m.gross c).val * point.val * 10000 ∧
        (backing.val * 3000 * 2 ^ 64 < lead buy long.val (m.gross c).val * point.val * 10000 ∨
          held g0.val n0.val (s0.map fun s => ((m.sideLong s).val, (m.sideShortEntry s).val))
            buy point.val = true) := by
  rw [gateX_eq h, hc, Result.ok.injEq]
  exact gate_refuses_iff hr long.val (m.gross c).val g0.val n0.val _ buy point.val backing.val

/-- An accepted open has its lead within the larger of the floor and the cap: without a secure
    step, with a stored floor below 10,000 and side aggregates of long base `long`, if the test lets
    the open go on then `lead · point · 10000 ≤ backing · max (limitRead raw) 3000 · 2^64`. -/
theorem accepted_lead_le_max (h : Refines m) {c : m.C} {long : Std.U128}
    (hc : m.long c = some long) {raw : Std.U16} (hr : raw.val < 10000) {g0 : Std.U128}
    {n0 : Std.U64} {s0 : Option m.S} {buy : Bool} {point backing : Std.U64}
    (hg : gateX m false c g0 n0 s0 buy point backing raw = ok none) :
    lead buy long.val (m.gross c).val * point.val * 10000 ≤
      backing.val * max (limitRead raw.val) cap * 2 ^ 64 := by
  rw [gateX_eq h, hc, Result.ok.injEq] at hg
  exact gate_lead_le_max hr hg

/-- An open whose side is not ahead after it (lead 0) goes on, whatever the stored floor. -/
theorem behind (h : Refines m) {c : m.C} {long : Std.U128} (hc : m.long c = some long)
    {buy : Bool} (hl : lead buy long.val (m.gross c).val = 0) (secure : Bool) (g0 : Std.U128)
    (n0 : Std.U64) (s0 : Option m.S) (point backing : Std.U64) (raw : Std.U16) :
    gateX m secure c g0 n0 s0 buy point backing raw = ok none := by
  rw [gateX_eq h, hc]
  exact congrArg ok (gate_behind hl secure g0.val n0.val _ point.val backing.val raw.val)

/-- On the same candidate, a buy or a sell goes on, whatever the stored floor: the test never
    refuses both sides. -/
theorem buy_or_sell (h : Refines m) (secure : Bool) (c : m.C) (g0 : Std.U128) (n0 : Std.U64)
    (s0 : Option m.S) (point backing : Std.U64) (raw : Std.U16) :
    gateX m secure c g0 n0 s0 true point backing raw = ok none ∨
      gateX m secure c g0 n0 s0 false point backing raw = ok none := by
  cases hc : m.long c with
  | none =>
    left
    rw [gateX_eq h, hc]
    exact congrArg ok (gate_no_side secure (m.gross c).val g0.val n0.val _ true point.val
      backing.val raw.val)
  | some long =>
    rcases lead_one_side long.val (m.gross c).val with hl | hl
    · exact Or.inl (behind h hc hl secure g0 n0 s0 point backing raw)
    · exact Or.inr (behind h hc hl secure g0 n0 s0 point backing raw)

end Headline.WrapperNetGate
