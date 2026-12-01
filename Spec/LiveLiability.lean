/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.SolvencyCheck
public import Spec.PositionShape

/-!
# Hand specification of the live liability candidates of `accounting/solvency.rs`

Hand specification of the live liability candidates of `accounting/solvency.rs` (programs/engine
at the program candidate d8a4d29f), on integers; nothing here is extracted:
`aggregate_from_solvency` (solvency.rs:412), `live_upper` (:485), `compute_live_upper` (:467),
`select_live_upper` (:558), and the candidates `candidate_observe_live_liability` (:583),
`candidate_open_live_liability` (:599), `candidate_remove_live_liability` (:656) and
`candidate_resize_live_liability` (:696). A candidate holds the market's aggregates (the floor
base, the entry notional, the funding product, a 192-bit number, and the obligation count), an
upper bound of the open positive liability, and the side aggregates when there are some. A
refusal is the code of its error.

A hand-written model: `Interface.LiveLiability` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.LiveLiability
open RealSpec.SolvencyCheck (aggregateShape OVERFLOW)
open RealSpec.PositionShape (Pos contribution add192 sub192 UNDERFLOW)

/-- `InvalidOraclePrice`. -/
def INVALID_PRICE : Nat := 29
/-- `ExecutionBoundsExceeded`. -/
def BOUNDS : Nat := 36
/-- `CollateralProfileMismatch`. -/
def PROFILE : Nat := 73

/-- The aggregates of a live liability candidate: the floor base, the entry notional, the funding
    product and the obligation count. -/
structure Agg where
  base : Nat
  entry : Nat
  funding : Nat
  count : Nat

/-- The numerator of `live_upper`, on the price base `pb`, the price notional `pn`, the closeout
    price bound `price` and the cumulative funding index `index`:
    `(pb + count) · price + pn · 2^64 + |index| · entry + funding`. -/
def numerator (a : Agg) (pb pn price : Nat) (index : Int) : Nat :=
  (pb + a.count) * price + pn * 2 ^ 64 + index.natAbs * a.entry + a.funding

/-- `live_upper`: `InvalidOraclePrice` for a zero price bound; `Overflow` for the index
    `i128::MIN`; the refusal of `validate_aggregate_shape` on the aggregates; `Overflow` when the
    price base plus the count is `2^128` or more; otherwise the numerator divided by `2^64` and
    rounded up, when that is below `2^64`; else `u64::MAX` when saturating, and
    `ExecutionBoundsExceeded` when not. -/
def liveUpper (a : Agg) (pb pn price : Nat) (index : Int) (saturate : Bool) : Except Nat Nat :=
  if price = 0 then .error INVALID_PRICE
  else if index = -2 ^ 127 then .error OVERFLOW
  else match aggregateShape a.base a.entry a.funding a.count with
    | .error c => .error c
    | .ok () =>
      if 2 ^ 128 ≤ pb + a.count then .error OVERFLOW
      else if (numerator a pb pn price index + 2 ^ 64 - 1) / 2 ^ 64 < 2 ^ 64 then
        .ok ((numerator a pb pn price index + 2 ^ 64 - 1) / 2 ^ 64)
      else if saturate then .ok (2 ^ 64 - 1) else .error BOUNDS

/-- `compute_live_upper`: `live_upper` with the candidate's own floor base and entry notional as
    the price base and notional. -/
def computeUpper (a : Agg) (price : Nat) (index : Int) (saturate : Bool) : Except Nat Nat :=
  liveUpper a a.base a.entry price index saturate

/-- `select_live_upper`: without a funded loss allowance, `compute_live_upper`, saturating; with
    one, the refusal of `validate_aggregate_shape`, else the entry notional. -/
def selectUpper (funded : Bool) (a : Agg) (price : Nat) (index : Int) : Except Nat Nat :=
  if funded then
    match aggregateShape a.base a.entry a.funding a.count with
    | .error c => .error c
    | .ok () => .ok a.entry
  else computeUpper a price index true

/-- The side aggregates: the long floor base, the short entry notional and the bound of the long
    entry prices (0 when unknown). -/
structure Side where
  longBase : Nat
  shortNotional : Nat
  longEntryMax : Nat

/-- `step_side` (solvency.rs:437) on present side aggregates, for a position of signed size `size`
    and entry price `price`: a long adds or removes `base`, a short adds or removes `entry`;
    `Overflow` when an addition does not fit, `Underflow` when a removal takes more than there
    is. -/
def stepSide (s : Side) (size : Int) (price base entry : Nat) (add : Bool) : Except Nat Side :=
  if 0 < size then
    if add then
      if s.longBase + base < 2 ^ 128 then
        .ok { s with longBase := s.longBase + base,
                     longEntryMax := if s.longBase + base = 0 then 0
                       else if s.longBase = 0 ∨ s.longEntryMax ≠ 0 then max s.longEntryMax price
                       else s.longEntryMax }
      else .error OVERFLOW
    else
      if base ≤ s.longBase then
        .ok { s with longBase := s.longBase - base,
                     longEntryMax := if s.longBase - base = 0 then 0 else s.longEntryMax }
      else .error UNDERFLOW
  else
    if add then
      if s.shortNotional + entry < 2 ^ 64 then
        .ok { s with shortNotional := s.shortNotional + entry }
      else .error OVERFLOW
    else
      if entry ≤ s.shortNotional then .ok { s with shortNotional := s.shortNotional - entry }
      else .error UNDERFLOW

/-- `step_side` on optional side aggregates: without them, nothing changes. -/
def stepOpt (o : Option Side) (size : Int) (price base entry : Nat) (add : Bool) :
    Except Nat (Option Side) :=
  match o with
  | none => .ok none
  | some s =>
    match stepSide s size price base entry add with
    | .error c => .error c
    | .ok t => .ok (some t)

/-- A live liability candidate: the aggregates, the upper bound of the open positive liability,
    and the side aggregates. -/
structure Cand where
  agg : Agg
  upper : Nat
  side : Option Side

/-- The fields of a solvency account the candidates read: the aggregates, the side aggregates,
    the funded loss allowance (its remaining quote; `none` without one) and whether the runtime
    status is live. -/
structure Solv where
  agg : Agg
  side : Option Side
  funded : Option Nat
  live : Bool

/-- `aggregate_from_solvency`: the refusal of `validate_aggregate_shape` on the account's
    aggregates; otherwise a candidate with those aggregates, an upper bound of 0, and the account's
    side aggregates, or, when it has none, zero side aggregates exactly when it has no funded loss
    allowance, no obligation and a live runtime status. -/
def fromSolvency (s : Solv) : Except Nat Cand :=
  match aggregateShape s.agg.base s.agg.entry s.agg.funding s.agg.count with
  | .error c => .error c
  | .ok () =>
    .ok ⟨s.agg, 0,
      match s.side with
      | some t => some t
      | none => if s.funded = none ∧ s.agg.count = 0 ∧ s.live = true then some ⟨0, 0, 0⟩ else none⟩

/-- The candidate `c` with the upper bound `select_live_upper` gives it. -/
def withSelect (s : Solv) (c : Cand) (price : Nat) (index : Int) : Except Nat Cand :=
  match selectUpper s.funded.isSome c.agg price index with
  | .error e => .error e
  | .ok u => .ok { c with upper := u }

/-- The end of an opening and of a resizing with a parent cap: with a funded loss allowance, the
    refusal of `validate_aggregate_shape` on the new aggregates, `ExecutionBoundsExceeded` when
    the entry notional is above the remaining quote, else the entry notional as the upper bound;
    without one, `compute_live_upper` without saturating, and `ExecutionBoundsExceeded` when the
    upper bound is above the cap. -/
def capped (s : Solv) (a : Agg) (side : Option Side) (price : Nat) (index : Int) (cap : Nat) :
    Except Nat Cand :=
  match s.funded with
  | some rem =>
    match aggregateShape a.base a.entry a.funding a.count with
    | .error c => .error c
    | .ok () => if rem < a.entry then .error BOUNDS else .ok ⟨a, a.entry, side⟩
  | none =>
    match computeUpper a price index false with
    | .error c => .error c
    | .ok u => if cap < u then .error BOUNDS else .ok ⟨a, u, side⟩

/-- `candidate_observe_live_liability`: the candidate of the account, with the upper bound of
    `select_live_upper`. -/
def observe (s : Solv) (price : Nat) (index : Int) : Except Nat Cand :=
  match fromSolvency s with
  | .error e => .error e
  | .ok c => withSelect s c price index

/-- `candidate_remove_live_liability`: the candidate of the account; `CollateralProfileMismatch`
    unless the account and the position name the same market, incarnation, collateral descriptor
    and descriptor hash (`same`); the refusal of `position_contribution`; then the position's floor
    base, entry notional, funding product and one obligation are taken from the aggregates
    (`Underflow` when one is not there), its side aggregate is removed, and the upper bound is
    that of `select_live_upper`. -/
def remove (s : Solv) (same : Bool) (p : Pos) (price : Nat) (index : Int) : Except Nat Cand :=
  match fromSolvency s with
  | .error e => .error e
  | .ok c =>
    if same = false then .error PROFILE
    else match contribution p with
    | .error e => .error e
    | .ok (b, e, f) =>
      if c.agg.base < b then .error UNDERFLOW
      else if c.agg.entry < e then .error UNDERFLOW
      else match sub192 c.agg.funding f with
      | .error x => .error x
      | .ok g =>
        if c.agg.count = 0 then .error UNDERFLOW
        else
          match stepOpt c.side p.size p.entryPrice b e false with
          | .error x => .error x
          | .ok t => withSelect s ⟨⟨c.agg.base - b, c.agg.entry - e, g, c.agg.count - 1⟩, 0, t⟩
              price index

/-- `candidate_open_live_liability`: the candidate of the account; `CollateralProfileMismatch`
    unless the account and the opened position name the same market, incarnation, collateral
    descriptor and descriptor hash (`same`); the refusal of `position_contribution`; then the
    position's floor base (`Overflow` from `2^128`), entry notional (from `2^64`), funding product
    (from `2^192`) and one obligation (from `2^32`) are added to the aggregates, its side aggregate
    is added, and the upper bound is that of `capped` with the parent cap. -/
def openLive (s : Solv) (same : Bool) (p : Pos) (price : Nat) (index : Int) (cap : Nat) :
    Except Nat Cand :=
  match fromSolvency s with
  | .error e => .error e
  | .ok c =>
    if same = false then .error PROFILE
    else match contribution p with
    | .error e => .error e
    | .ok (b, e, f) =>
      if 2 ^ 128 ≤ c.agg.base + b then .error OVERFLOW
      else if 2 ^ 64 ≤ c.agg.entry + e then .error OVERFLOW
      else match add192 c.agg.funding f with
      | .error x => .error x
      | .ok g =>
        if 2 ^ 32 ≤ c.agg.count + 1 then .error OVERFLOW
        else
          match stepOpt c.side p.size p.entryPrice b e true with
          | .error x => .error x
          | .ok t => capped s ⟨c.agg.base + b, c.agg.entry + e, g,
              c.agg.count + 1⟩ t price index cap

/-- The funding product `f` of a position taken from the 192-bit aggregate `a` (`Underflow`), then
    the funding product `f2` of its resized form added (`Overflow`). -/
def swap192 (a f f2 : Nat) : Except Nat Nat :=
  match sub192 a f with
  | .error x => .error x
  | .ok g => add192 g f2

/-- `candidate_resize_live_liability`: the candidate of the account; `CollateralProfileMismatch`
    unless the account, the open position and the resized position name the same market,
    incarnation, collateral descriptor and descriptor hash (`same`); the refusals of
    `position_contribution` on the open, then the resized position; then the open position's floor
    base and entry notional are replaced by the resized position's (`Overflow` when the old one is
    not there or the new sum does not fit), its funding product too (`Underflow`, then
    `Overflow`), the obligation count is kept, the open position's side aggregate is removed and
    the resized one's added; with a parent cap, the upper bound is that of `capped`, without one
    that of `select_live_upper`. -/
def resize (s : Solv) (same : Bool) (p q : Pos) (price : Nat) (index : Int) (cap : Option Nat) :
    Except Nat Cand :=
  match fromSolvency s with
  | .error e => .error e
  | .ok c =>
    if same = false then .error PROFILE
    else match contribution p with
    | .error e => .error e
    | .ok (b, e, f) =>
      match contribution q with
      | .error x => .error x
      | .ok (b2, e2, f2) =>
        if c.agg.base < b ∨ 2 ^ 128 ≤ c.agg.base - b + b2 then .error OVERFLOW
        else if c.agg.entry < e ∨ 2 ^ 64 ≤ c.agg.entry - e + e2 then .error OVERFLOW
        else match swap192 c.agg.funding f f2 with
        | .error x => .error x
        | .ok g2 =>
          match stepOpt c.side p.size p.entryPrice b e false with
          | .error x => .error x
          | .ok t =>
            match stepOpt t q.size q.entryPrice b2 e2 true with
            | .error x => .error x
            | .ok t2 =>
              match cap with
              | some k =>
                capped s ⟨c.agg.base - b + b2, c.agg.entry - e + e2, g2, c.agg.count⟩ t2 price
                  index k
              | none =>
                withSelect s ⟨⟨c.agg.base - b + b2, c.agg.entry - e + e2, g2, c.agg.count⟩, 0,
                  t2⟩ price index

/-! ## Properties -/

/-- A value `live_upper` returns is the numerator divided by `2^64` and rounded up, when that is
    below `2^64`; otherwise, only when saturating, `u64::MAX`. -/
theorem liveUpper_val {a : Agg} {pb pn price : Nat} {index : Int} {s : Bool} {u : Nat}
    (h : liveUpper a pb pn price index s = .ok u) :
    ((numerator a pb pn price index + 2 ^ 64 - 1) / 2 ^ 64 < 2 ^ 64 ∧
        u = (numerator a pb pn price index + 2 ^ 64 - 1) / 2 ^ 64) ∨
      (2 ^ 64 ≤ (numerator a pb pn price index + 2 ^ 64 - 1) / 2 ^ 64 ∧ s = true ∧
        u = 2 ^ 64 - 1) := by
  unfold liveUpper at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · next h3 =>
    cases h
    exact Or.inl ⟨h3, rfl⟩
  split at h
  · next h3 hs =>
    cases h
    exact Or.inr ⟨by omega, hs, rfl⟩
  · cases h

/-- An upper bound of the liability: a value `live_upper` returns, times `2^64`, is at least the
    numerator, unless it is the saturated `u64::MAX`; and it is at most `u64::MAX`. -/
theorem liveUpper_bound {a : Agg} {pb pn price : Nat} {index : Int} {s : Bool} {u : Nat}
    (h : liveUpper a pb pn price index s = .ok u) :
    u ≤ 2 ^ 64 - 1 ∧
      (numerator a pb pn price index ≤ u * 2 ^ 64 ∨ (s = true ∧ u = 2 ^ 64 - 1)) := by
  rcases liveUpper_val h with ⟨h1, rfl⟩ | ⟨h1, hs, rfl⟩
  · generalize numerator a pb pn price index = N at h1 ⊢
    exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr ⟨hs, rfl⟩⟩

/-- The numerator does not grow when the count, the entry notional, the funding product, the
    price base and the price notional do not grow. -/
theorem numerator_mono {a a' : Agg} {pb pb' pn pn' price : Nat} {index : Int}
    (hc : a'.count ≤ a.count) (he : a'.entry ≤ a.entry) (hf : a'.funding ≤ a.funding)
    (hb : pb' ≤ pb) (hn : pn' ≤ pn) :
    numerator a' pb' pn' price index ≤ numerator a pb pn price index := by
  unfold numerator
  have h1 : (pb' + a'.count) * price ≤ (pb + a.count) * price :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : pn' * 2 ^ 64 ≤ pn * 2 ^ 64 := Nat.mul_le_mul_right _ hn
  have h3 : index.natAbs * a'.entry ≤ index.natAbs * a.entry := Nat.mul_le_mul_left _ he
  omega

/-- `live_upper` does not grow when the aggregates, the price base and the price notional do not
    grow, at the same price bound, index and saturation. -/
theorem liveUpper_mono {a a' : Agg} {pb pb' pn pn' price : Nat} {index : Int} {s : Bool}
    {u u' : Nat}
    (hc : a'.count ≤ a.count) (he : a'.entry ≤ a.entry) (hf : a'.funding ≤ a.funding)
    (hb : pb' ≤ pb) (hn : pn' ≤ pn)
    (h : liveUpper a pb pn price index s = .ok u)
    (h' : liveUpper a' pb' pn' price index s = .ok u') : u' ≤ u := by
  have hN := numerator_mono (price := price) (index := index) hc he hf hb hn
  rcases liveUpper_val h with ⟨h1, rfl⟩ | ⟨h1, -, rfl⟩ <;>
    rcases liveUpper_val h' with ⟨h2, rfl⟩ | ⟨h2, -, rfl⟩ <;>
    (generalize numerator a pb pn price index = N at *
     generalize numerator a' pb' pn' price index = N' at *
     omega)

/-- `select_live_upper` does not grow when the aggregates do not grow (the floor base included),
    at the same funded loss allowance, price bound and index. -/
theorem selectUpper_mono {funded : Bool} {a a' : Agg} {price : Nat} {index : Int} {u u' : Nat}
    (hb : a'.base ≤ a.base) (hc : a'.count ≤ a.count) (he : a'.entry ≤ a.entry)
    (hf : a'.funding ≤ a.funding)
    (h : selectUpper funded a price index = .ok u)
    (h' : selectUpper funded a' price index = .ok u') : u' ≤ u := by
  unfold selectUpper at h h'
  cases funded with
  | true =>
    rw [if_pos rfl] at h
    rw [if_pos rfl] at h'
    split at h
    · cases h
    split at h'
    · cases h'
    cases h
    cases h'
    exact he
  | false =>
    rw [if_neg (show ¬(false = true) by simp)] at h
    rw [if_neg (show ¬(false = true) by simp)] at h'
    exact liveUpper_mono hc he hf hb he h h'

/-- A candidate built from an account has the account's aggregates and an upper bound of 0. -/
theorem fromSolvency_ok {s : Solv} {c : Cand} (h : fromSolvency s = .ok c) :
    c.agg = s.agg ∧ c.upper = 0 := by
  unfold fromSolvency at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

/-- An observed candidate has the account's aggregates and the upper bound of
    `select_live_upper` on them. -/
theorem observe_ok {s : Solv} {price : Nat} {index : Int} {c : Cand}
    (h : observe s price index = .ok c) :
    c.agg = s.agg ∧ selectUpper s.funded.isSome s.agg price index = .ok c.upper := by
  unfold observe at h
  split at h
  · cases h
  next c0 h0 =>
  obtain ⟨ha, -⟩ := fromSolvency_ok h0
  unfold withSelect at h
  split at h
  · cases h
  next u hu =>
  cases h
  exact ⟨ha, by rw [← ha]; exact hu⟩

/-- A removal never raises the upper bound: when the removal and the observation of the same
    account at the same price bound and index both return a candidate, the removal's aggregates
    are at most the account's, and its upper bound at most the observed one. -/
theorem remove_le_observe {s : Solv} {same : Bool} {p : Pos} {price : Nat} {index : Int}
    {c c' : Cand} (h : remove s same p price index = .ok c')
    (ho : observe s price index = .ok c) :
    c'.agg.base ≤ s.agg.base ∧ c'.agg.entry ≤ s.agg.entry ∧ c'.agg.funding ≤ s.agg.funding ∧
      c'.agg.count ≤ s.agg.count ∧ c'.upper ≤ c.upper := by
  obtain ⟨-, hc⟩ := observe_ok ho
  unfold remove at h
  split at h
  · cases h
  next c0 h0 =>
  obtain ⟨ha, -⟩ := fromSolvency_ok h0
  split at h
  · cases h
  split at h
  · cases h
  next b e f _ =>
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  next g hg =>
  have hg' : g ≤ c0.agg.funding := by
    unfold sub192 at hg
    split at hg
    · cases hg; omega
    · cases hg
  split at h
  · cases h
  split at h
  · cases h
  unfold withSelect at h
  split at h
  · cases h
  next u hu =>
  cases h
  rw [ha] at hg' hu ⊢
  simp only
  exact ⟨by omega, by omega, hg', by omega,
    selectUpper_mono (by simp only; omega) (by simp only; omega) (by simp only; omega) hg' hc hu⟩

end RealSpec.LiveLiability
