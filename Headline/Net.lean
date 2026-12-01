/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Net

/-!
# Headline theorems on the extracted `net_exposure_within_limit`

Headline theorems on the extracted `net_exposure_within_limit`, from `Interface.Net` and the
specification of `Spec/NetM.lean`.

Rust source: `accounting/solvency.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.Net` gives it.

The theorems take the `Refines` statements of `Interface.Net` as hypotheses; the extracted code and
the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Net
open Interface.Net RealSpec.NetM

variable {m : Model}

/-- `net_exposure_within_limit` answers on every input: it does not panic and does not fail an
    arithmetic check. -/
theorem total (h : Refines m) (c : m.C) (buy : Bool) (point backing : Std.U64)
    (limit : Std.U16) : ∃ b, m.net_exposure_within_limit c buy point backing limit = ok b :=
  ⟨_, h.net_exposure_within_limit c buy point backing limit⟩

/-- A candidate without side aggregates is within, whatever the trade. -/
theorem within_of_no_side (h : Refines m) {c : m.C} (hc : m.long c = none) (buy : Bool)
    (point backing : Std.U64) (limit : Std.U16) :
    m.net_exposure_within_limit c buy point backing limit = ok true := by
  rw [h.net_exposure_within_limit, hc]
  rfl

/-- With side aggregates of long base `long`, a trade is within exactly when its lead valued at
    the point is at most the limit: `lead · point · 10000 ≤ backing · limit · 2^64`, compared on
    integers. -/
theorem within_iff (h : Refines m) {c : m.C} {long : Std.U128} (hc : m.long c = some long)
    (buy : Bool) (point backing : Std.U64) (limit : Std.U16) :
    m.net_exposure_within_limit c buy point backing limit = ok true ↔
      lead buy long.val (m.gross c).val * point.val * 10000 ≤
        backing.val * limit.val * 2 ^ 64 := by
  rw [h.net_exposure_within_limit, hc]
  show ok (within (some long.val) (m.gross c).val buy point.val backing.val limit.val) = ok true ↔ _
  rw [Result.ok.injEq]
  simp only [within, decide_eq_true_eq]

/-- With side aggregates of long base `long`, a trade is refused exactly when its lead valued at
    the point passes the limit: `backing · limit · 2^64 < lead · point · 10000`. -/
theorem refuses_iff (h : Refines m) {c : m.C} {long : Std.U128} (hc : m.long c = some long)
    (buy : Bool) (point backing : Std.U64) (limit : Std.U16) :
    m.net_exposure_within_limit c buy point backing limit = ok false ↔
      backing.val * limit.val * 2 ^ 64 < lead buy long.val (m.gross c).val * point.val * 10000 := by
  rw [h.net_exposure_within_limit, hc]
  show ok (within (some long.val) (m.gross c).val buy point.val backing.val limit.val) =
      ok false ↔ _
  rw [Result.ok.injEq, within_false_iff]

/-- A trade whose side is not ahead after it (lead 0) is within, whatever the point, the backing
    and the limit. -/
theorem within_of_behind (h : Refines m) {c : m.C} {long : Std.U128} (hc : m.long c = some long)
    {buy : Bool} (hl : lead buy long.val (m.gross c).val = 0) (point backing : Std.U64)
    (limit : Std.U16) : m.net_exposure_within_limit c buy point backing limit = ok true := by
  rw [h.net_exposure_within_limit, hc]
  show ok (within (some long.val) (m.gross c).val buy point.val backing.val limit.val) = ok true
  rw [within_of_lead_zero hl]

/-- On the same candidate, a buy or a sell is within, whatever the point, the backing and the
    limit: the two are not both refused. -/
theorem buy_or_sell_within (h : Refines m) (c : m.C) (point backing : Std.U64)
    (limit : Std.U16) :
    m.net_exposure_within_limit c true point backing limit = ok true ∨
      m.net_exposure_within_limit c false point backing limit = ok true := by
  cases hc : m.long c with
  | none => exact Or.inl (within_of_no_side h hc true point backing limit)
  | some long =>
    rcases lead_one_side long.val (m.gross c).val with hl | hl
    · exact Or.inl (within_of_behind h hc hl point backing limit)
    · exact Or.inr (within_of_behind h hc hl point backing limit)

/-- A larger backing and a larger limit keep a trade within. -/
theorem within_mono (h : Refines m) {c : m.C} {buy : Bool} {point backing backing' : Std.U64}
    {limit limit' : Std.U16} (hb : backing.val ≤ backing'.val) (hl : limit.val ≤ limit'.val)
    (hw : m.net_exposure_within_limit c buy point backing limit = ok true) :
    m.net_exposure_within_limit c buy point backing' limit' = ok true := by
  rw [h.net_exposure_within_limit] at hw ⊢
  revert hw
  cases m.long c with
  | none => intro _; rfl
  | some long =>
    intro hw
    rw [Result.ok.injEq] at hw ⊢
    exact RealSpec.NetM.within_mono hb hl hw

/-- The number of the error `NetExposureLimitExceeded` is 131. -/
theorem net_exposure_limit_exceeded_num (h : Refines m) :
    m.num m.net_exposure_limit_exceeded = 131 :=
  h.net_code

end Headline.Net
