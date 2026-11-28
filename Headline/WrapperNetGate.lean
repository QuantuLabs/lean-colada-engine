/-
  The net exposure test of `open_finalize` (programs/colada-wrapper, `instructions/
  collateral_vnext.rs`, at the program candidate 65ad1449) written by hand over the extracted
  `net_exposure_within_limit`: `gateX` is a hand specification of unextracted wrapper code,
  composed with `Interface.Net`. `gateX_eq` shows that it answers the gate of
  `Spec/WrapperNetGate.lean`; the two limit rules and the refusal condition follow.
-/
module
public import Interface.Net
public import Spec.WrapperNetGate
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.WrapperNetGate
open Interface.Net RealSpec.NetM RealSpec.WrapperNetGate

/-- The wrapper's test as the wrapper source writes it, by hand over the extracted function:
    with a secure step nothing is tested; the stored limit 0 is read as 1,000; at 10,000 bps or
    more nothing is tested; otherwise the open is refused with `NetExposureLimitExceeded` when
    the extracted function answers false. `none` lets the open go on, `some n` refuses it with
    the error number `n`. -/
def gateX (m : Model) (secure : Bool) (c : m.C) (buy : Bool) (point backing : Std.U64)
    (raw : Std.U16) : Result (Option Nat) :=
  if secure then ok none
  else
    let l : Std.U16 := if raw.val = 0 then 1000#u16 else raw
    if l.val < 10000 then do
      let w ← m.net_exposure_within_limit c buy point backing l
      ok (if w then none else some (m.num m.net_exposure_limit_exceeded))
    else ok none

variable {m : Model}

/-- The limit the wrapper passes is the limit read: 1,000 for a stored 0, the stored value
    otherwise. -/
theorem limit_val (raw : Std.U16) :
    (if raw.val = 0 then 1000#u16 else raw).val = limitRead raw.val := by
  unfold limitRead
  by_cases hz : raw.val = 0
  · rw [if_pos hz, if_pos hz]; first | rfl | decide | simp
  · rw [if_neg hz, if_neg hz]

/-- The hand-written test over the extracted function answers the gate of
    `Spec/WrapperNetGate.lean` on the candidate's aggregates. -/
theorem gateX_eq (h : Refines m) (secure : Bool) (c : m.C) (buy : Bool)
    (point backing : Std.U64) (raw : Std.U16) :
    gateX m secure c buy point backing raw =
      ok (gate secure ((m.long c).map (·.val)) (m.gross c).val buy point.val backing.val
        raw.val) := by
  cases secure with
  | true => simp [gateX, gate]
  | false =>
    have hL := limit_val raw
    unfold gateX gate
    rw [← hL]
    generalize (if raw.val = 0 then 1000#u16 else raw) = l
    by_cases hlt : l.val < 10000
    · simp only [hlt, ↓reduceIte, h.net_exposure_within_limit, h.net_code, bind_tc_ok,
        Bool.false_eq_true]
      cases within ((m.long c).map (·.val)) (m.gross c).val buy point.val backing.val l.val <;>
        simp [hlt]
    · simp [hlt]

/-- A stored limit of 10,000 bps or more turns the test off: the open goes on. -/
theorem skip (h : Refines m) {raw : Std.U16} (hr : 10000 ≤ raw.val) (secure : Bool) (c : m.C)
    (buy : Bool) (point backing : Std.U64) :
    gateX m secure c buy point backing raw = ok none := by
  rw [gateX_eq h, gate_skip hr]

/-- A stored limit of 0 is the limit 1,000 bps: the test answers the same for both. -/
theorem zero_is_1000 (h : Refines m) (secure : Bool) (c : m.C) (buy : Bool)
    (point backing : Std.U64) :
    gateX m secure c buy point backing 0#u16 = gateX m secure c buy point backing 1000#u16 := by
  have h0 : (0#u16 : Std.U16).val = 0 := by first | rfl | decide | simp
  have h1 : (1000#u16 : Std.U16).val = 1000 := by first | rfl | decide | simp
  rw [gateX_eq h, gateX_eq h, h0, h1, gate_zero]

/-- Without a secure step and below 10,000 bps, an open on a candidate with side aggregates of
    long base `long` is refused, with `NetExposureLimitExceeded` (131), exactly when its lead
    valued at the point passes the limit read:
    `backing · limitRead raw · 2^64 < lead · point · 10000`. -/
theorem refused_iff (h : Refines m) {c : m.C} {long : Std.U128} (hc : m.long c = some long)
    {raw : Std.U16} (hr : limitRead raw.val < 10000) (buy : Bool) (point backing : Std.U64) :
    gateX m false c buy point backing raw = ok (some 131) ↔
      backing.val * limitRead raw.val * 2 ^ 64 <
        lead buy long.val (m.gross c).val * point.val * 10000 := by
  rw [gateX_eq h, hc, Result.ok.injEq]
  exact gate_refuses_iff hr long.val (m.gross c).val buy point.val backing.val

/-- An open whose side is not ahead after it (lead 0) goes on, whatever the stored limit. -/
theorem behind (h : Refines m) {c : m.C} {long : Std.U128} (hc : m.long c = some long)
    {buy : Bool} (hl : lead buy long.val (m.gross c).val = 0) (secure : Bool)
    (point backing : Std.U64) (raw : Std.U16) :
    gateX m secure c buy point backing raw = ok none := by
  rw [gateX_eq h, hc]
  exact congrArg ok (gate_behind hl secure point.val backing.val raw.val)

/-- On the same candidate, a buy or a sell goes on, whatever the stored limit: the test never
    refuses both sides. -/
theorem buy_or_sell (h : Refines m) (secure : Bool) (c : m.C) (point backing : Std.U64)
    (raw : Std.U16) :
    gateX m secure c true point backing raw = ok none ∨
      gateX m secure c false point backing raw = ok none := by
  cases hc : m.long c with
  | none =>
    left
    rw [gateX_eq h, hc]
    exact congrArg ok (gate_no_side secure (m.gross c).val true point.val backing.val raw.val)
  | some long =>
    rcases lead_one_side long.val (m.gross c).val with hl | hl
    · exact Or.inl (behind h hc hl secure point backing raw)
    · exact Or.inr (behind h hc hl secure point backing raw)

end Headline.WrapperNetGate
