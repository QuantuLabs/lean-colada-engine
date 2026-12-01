/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Headline.CrowdPremiumBooked
public import Spec.LiveLiability
public import Interface.LiveLiability

/-!
# The side block after an Open or an Increase with the program's closure

The wrapper's `open_crowd_premium` (`programs/colada-wrapper/src/instructions/collateral_vnext.rs`,
program commit 5b65de6c) returns the premium and the own side's base its closure booked; the
trade then builds the live liability candidate with the engine's `candidate_open_live_liability`
(a fresh Open) or `candidate_resize_live_liability` (an Increase), `programs/engine/src/accounting/
solvency.rs` :599 and :696, whose side aggregates the solvency account carries to the next call.
This file states, on the specifications, that the own side's base of that candidate is the base
the closure booked:

* `openLive_own`: after `openLive` on a position of size `±n` entered at the point, the own side's
  base is `own1Open` of the base before;
* `resize_own`: after `resize` from a position `(sz, entry)` to one of size `sz ± n` entered at
  `merged`, it is `own1Increase`;
* `premium_base`: a premium returned off the exempt paths and the early returns carries the
  closure's answer at the own side's base;
* `premium_open_chain`, `premium_increase_chain`: the two composed, for an account read alike by
  the premium and by the candidates (`Agrees`): the own side's base the next call reads is the base
  the premium returned. The wrapper compares the two (collateral_vnext.rs:3298-3307) and refuses
  with `StateVersionMismatch` when they differ; on these trades they do not;
* `premium_open_chain_answer`, `premium_increase_chain_answer`: the same for the candidate that
  `candidate_open_live_liability` or `candidate_resize_live_liability` returns, on any model of
  `Interface.LiveLiability`.

The hypothesis `t.longBase ≤ s.agg.base` (the gross floor base holds the long floor base) is an
invariant of the account, not proven here. What only the wrapper does, not stated here: it takes
the position's entry price from the execution price, equal to the point when no secure step
applies (collateral_vnext.rs:3253-3278); it builds the resized position with
`candidate_increase_position_at` at the merged entry its closure assigned
(`RealSpec.IncreaseAt.increaseAt_given_fields` gives that position's size and entry price); it
writes the committed solvency account. Statements on the specifications, the last two on any
model of the live liability's functions.
-/

@[expose] public section

namespace Headline.CrowdPremiumChain
open Spec.CrowdPremium Spec.CrowdPremiumClosure Headline.CrowdPremium Headline.CrowdPremiumBooked
open RealSpec.LiveLiability (Cand Agg openLive resize fromSolvency stepOpt stepSide capped
  withSelect)
open RealSpec.PositionShape (contribution)
open RealSpec.IncreaseAt (entryPrice)

/-- The own side's base a live liability candidate carries, as the wrapper reads it after the
    trade (collateral_vnext.rs:3298-3303) and as the next premium reads the account: for a buy the
    long floor base of the side aggregates, for a sell the gross floor base minus it (0 below);
    `none` without side aggregates. -/
def ownOf (buy : Bool) (c : Cand) : Option Nat :=
  c.side.map (fun t => if buy then t.longBase else c.agg.base - t.longBase)

/-! ## The candidates' side aggregates -/

/-- `capped` keeps the aggregates and the side aggregates it is given. -/
theorem capped_ok {s : RealSpec.LiveLiability.Solv} {a : Agg}
    {side : Option RealSpec.LiveLiability.Side} {price : Nat} {index : Int} {cap : Nat}
    {c : Cand} (h : capped s a side price index cap = .ok c) : c.agg = a ∧ c.side = side := by
  unfold capped at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨rfl, rfl⟩
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
        exact ⟨rfl, rfl⟩

/-- `withSelect` keeps the aggregates and the side aggregates. -/
theorem withSelect_ok {s : RealSpec.LiveLiability.Solv} {c c' : Cand} {price : Nat}
    {index : Int} (h : withSelect s c price index = .ok c') :
    c'.agg = c.agg ∧ c'.side = c.side := by
  unfold withSelect at h
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl⟩

/-- The floor base `position_contribution` gives: `floor(|size| × 2^64 / entry price)`. -/
theorem contribution_base {p : RealSpec.PositionShape.Pos} {b e f : Nat}
    (h : contribution p = .ok (b, e, f)) : b = p.size.natAbs * 2 ^ 64 / p.entryPrice := by
  unfold contribution at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      rfl

/-- Adding a position to side aggregates: a long adds its floor base to the long floor base, a
    short leaves it. -/
theorem stepSide_add {t t2 : RealSpec.LiveLiability.Side} {size : Int} {price b e : Nat}
    (h : stepSide t size price b e true = .ok t2) :
    t2.longBase = if 0 < size then t.longBase + b else t.longBase := by
  unfold stepSide at h
  by_cases hs : 0 < size
  · rw [ite_eq_left hs, ite_eq_left rfl] at h
    rw [ite_eq_left hs]
    by_cases ho : t.longBase + b < 2 ^ 128
    · rw [ite_eq_left ho] at h
      cases h
      rfl
    · rw [ite_eq_right ho] at h
      cases h
  · rw [ite_eq_right hs, ite_eq_left rfl] at h
    rw [ite_eq_right hs]
    by_cases ho : t.shortNotional + e < 2 ^ 64
    · rw [ite_eq_left ho] at h
      cases h
      rfl
    · rw [ite_eq_right ho] at h
      cases h

/-- Removing a position from side aggregates: a long takes its floor base from the long floor
    base, which held it; a short leaves it. -/
theorem stepSide_remove {t t2 : RealSpec.LiveLiability.Side} {size : Int} {price b e : Nat}
    (h : stepSide t size price b e false = .ok t2) :
    t2.longBase = (if 0 < size then t.longBase - b else t.longBase) ∧
      (0 < size → b ≤ t.longBase) := by
  unfold stepSide at h
  by_cases hs : 0 < size
  · rw [ite_eq_left hs, ite_eq_right Bool.false_ne_true] at h
    by_cases hb : b ≤ t.longBase
    · rw [ite_eq_left hb] at h
      cases h
      exact ⟨by rw [ite_eq_left hs], fun _ => hb⟩
    · rw [ite_eq_right hb] at h
      cases h
  · rw [ite_eq_right hs, ite_eq_right Bool.false_ne_true] at h
    by_cases he : e ≤ t.shortNotional
    · rw [ite_eq_left he] at h
      cases h
      exact ⟨by rw [ite_eq_right hs], fun h' => absurd h' hs⟩
    · rw [ite_eq_right he] at h
      cases h

/-- `stepOpt` on present side aggregates is `stepSide`. -/
theorem stepOpt_some {t : RealSpec.LiveLiability.Side} {size : Int} {price b e : Nat}
    {add : Bool} {o : Option RealSpec.LiveLiability.Side}
    (h : stepOpt (some t) size price b e add = .ok o) :
    ∃ t2, stepSide t size price b e add = .ok t2 ∧ o = some t2 := by
  cases hs : stepSide t size price b e add with
  | error x =>
    have h2 : stepOpt (some t) size price b e add = .error x := by
      simp only [stepOpt, hs]
    rw [h2] at h
    cases h
  | ok t2 =>
    have h2 : stepOpt (some t) size price b e add = .ok (some t2) := by
      simp only [stepOpt, hs]
    rw [h2] at h
    cases h
    exact ⟨t2, rfl, rfl⟩

/-- An accepted `openLive`: the account's candidate, the position's contribution, its side
    aggregate added, and the floor base grown by the position's. -/
theorem openLive_ok {s : RealSpec.LiveLiability.Solv} {p : RealSpec.PositionShape.Pos}
    {price : Nat} {index : Int} {cap : Nat} {c' : Cand}
    (h : openLive s true p price index cap = .ok c') :
    ∃ c b e f o, fromSolvency s = .ok c ∧ contribution p = .ok (b, e, f) ∧
      stepOpt c.side p.size p.entryPrice b e true = .ok o ∧ c'.agg.base = c.agg.base + b ∧
      c'.side = o := by
  unfold openLive at h
  split at h
  next => cases h
  next c hc =>
    split at h
    next => cases h
    next =>
      split at h
      next => cases h
      next b e f hb =>
        split at h
        next => cases h
        next =>
          split at h
          next => cases h
          next =>
            split at h
            next => cases h
            next =>
              split at h
              next => cases h
              next =>
                split at h
                next => cases h
                next o ho =>
                  obtain ⟨h1, h2⟩ := capped_ok h
                  exact ⟨c, b, e, f, o, hc, hb, ho, by rw [h1], h2⟩

/-- An accepted `resize`: the account's candidate, the two contributions, the open position's
    side aggregate removed and the resized one's added, and the floor base with the open
    position's floor base replaced by the resized one's. -/
theorem resize_ok {s : RealSpec.LiveLiability.Solv} {p r : RealSpec.PositionShape.Pos}
    {price : Nat} {index : Int} {cap : Option Nat} {c' : Cand}
    (h : resize s true p r price index cap = .ok c') :
    ∃ c b1 e1 f1 b2 e2 f2 o1 o2, fromSolvency s = .ok c ∧ contribution p = .ok (b1, e1, f1) ∧
      contribution r = .ok (b2, e2, f2) ∧ b1 ≤ c.agg.base ∧
      stepOpt c.side p.size p.entryPrice b1 e1 false = .ok o1 ∧
      stepOpt o1 r.size r.entryPrice b2 e2 true = .ok o2 ∧
      c'.agg.base = c.agg.base - b1 + b2 ∧ c'.side = o2 := by
  unfold resize at h
  split at h
  next => cases h
  next c hc =>
    split at h
    next => cases h
    next =>
      split at h
      next => cases h
      next b1 e1 f1 hb1 =>
        split at h
        next => cases h
        next b2 e2 f2 hb2 =>
          split at h
          next => cases h
          next hle =>
            split at h
            next => cases h
            next =>
              split at h
              next => cases h
              next =>
                split at h
                next => cases h
                next o1 ho1 =>
                  split at h
                  next => cases h
                  next o2 ho2 =>
                    have hb : b1 ≤ c.agg.base := Nat.le_of_not_lt (fun h' => hle (Or.inl h'))
                    split at h
                    next =>
                      obtain ⟨h1, h2⟩ := capped_ok h
                      exact ⟨c, b1, e1, f1, b2, e2, f2, o1, o2, hc, hb1, hb2, hb, ho1, ho2,
                        by rw [h1], h2⟩
                    next =>
                      obtain ⟨h1, h2⟩ := withSelect_ok h
                      exact ⟨c, b1, e1, f1, b2, e2, f2, o1, o2, hc, hb1, hb2, hb, ho1, ho2,
                        by rw [h1], h2⟩

/-! ## The own side's base after the candidate -/

/-- The own side's base before the trade, read from the side aggregates `t` of the account's
    candidate: the long floor base for a buy, the gross floor base minus it for a sell. -/
def ownBefore (buy : Bool) (s : RealSpec.LiveLiability.Solv) (t : RealSpec.LiveLiability.Side) :
    Nat :=
  if buy then t.longBase else s.agg.base - t.longBase

/-- After `openLive` on a position of size `n` (a buy) or `-n` (a sell) entered at `point`, the
    own side's base is `own1Open` of the base before. -/
theorem openLive_own {s : RealSpec.LiveLiability.Solv} {p : RealSpec.PositionShape.Pos}
    {price : Nat} {index : Int} {cap : Nat} {c' : Cand} {c : Cand}
    {t : RealSpec.LiveLiability.Side} (buy : Bool) (n point : Nat)
    (hsize : p.size = if buy then (n : Int) else -(n : Int)) (hn : 0 < n)
    (hentry : p.entryPrice = point) (hc : fromSolvency s = .ok c) (ht : c.side = some t)
    (hl : t.longBase ≤ s.agg.base) (h : openLive s true p price index cap = .ok c') :
    ownOf buy c' = some (own1Open (ownBefore buy s t) n point) := by
  obtain ⟨c0, b, e, f, o, hc0, hb, ho, hbase, hside⟩ := openLive_ok h
  rw [hc] at hc0
  cases hc0
  have hagg := (RealSpec.LiveLiability.fromSolvency_ok hc).1
  rw [ht] at ho
  obtain ⟨t2, ht2, rfl⟩ := stepOpt_some ho
  have hlong := stepSide_add ht2
  have hbv : b = n * 2 ^ 64 / point := by
    rw [contribution_base hb, hsize, hentry]
    cases buy
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg]
      rfl
    · simp only [↓reduceIte]
      rfl
  have hown : ownOf buy c' = some (if buy then t2.longBase else c'.agg.base - t2.longBase) := by
    unfold ownOf
    rw [hside]
    rfl
  rw [hown, hbase, hagg]
  unfold own1Open ownBefore
  rw [← hbv]
  cases buy
  · have hs : ¬ 0 < p.size := by
      rw [hsize]
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    rw [ite_eq_right hs] at hlong
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    rw [hlong]
    omega
  · have hs : 0 < p.size := by
      rw [hsize]
      simp only [↓reduceIte]
      omega
    rw [ite_eq_left hs] at hlong
    simp only [↓reduceIte, Option.some.injEq]
    rw [hlong]

/-- After `resize` from a position of size `sz` entered at `entry` to one of size `sz + n` (a buy,
    `sz > 0`) or `sz - n` (a sell, `sz < 0`) entered at `merged`, the own side's base is
    `own1Increase` of the base before, when that base holds the open position's floor base. -/
theorem resize_own {s : RealSpec.LiveLiability.Solv} {p r : RealSpec.PositionShape.Pos}
    {price : Nat} {index : Int} {cap : Option Nat} {c' : Cand} {c : Cand}
    {t : RealSpec.LiveLiability.Side} (buy : Bool) (sz : Int) (entry n merged : Nat)
    (hp : p.size = sz) (hpe : p.entryPrice = entry)
    (hr : r.size = if buy then sz + n else sz - n) (hre : r.entryPrice = merged)
    (hdir : 0 < sz ↔ buy = true) (hsz : sz ≠ 0)
    (hc : fromSolvency s = .ok c) (ht : c.side = some t) (hl : t.longBase ≤ s.agg.base)
    (hown : sz.natAbs * 2 ^ 64 / entry ≤ ownBefore buy s t)
    (h : resize s true p r price index cap = .ok c') :
    ownOf buy c' = some (own1Increase (ownBefore buy s t) sz.natAbs entry n merged) := by
  obtain ⟨c0, b1, e1, f1, b2, e2, f2, o1, o2, hc0, hb1, hb2, hle, ho1, ho2, hbase, hside⟩ :=
    resize_ok h
  rw [hc] at hc0
  cases hc0
  have hagg := (RealSpec.LiveLiability.fromSolvency_ok hc).1
  rw [ht] at ho1
  obtain ⟨t1, ht1, rfl⟩ := stepOpt_some ho1
  obtain ⟨t2, ht2, rfl⟩ := stepOpt_some ho2
  have hrem := stepSide_remove ht1
  have hadd := stepSide_add ht2
  have hv1 : b1 = sz.natAbs * 2 ^ 64 / entry := by
    rw [contribution_base hb1, hp, hpe]
  have habs : r.size.natAbs = sz.natAbs + n := by
    rw [hr]
    cases buy
    · have : sz < 0 := by
        rcases Int.lt_or_gt_of_ne hsz with h0 | h0
        · exact h0
        · exact absurd (hdir.mp h0) Bool.false_ne_true
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · have : 0 < sz := hdir.mpr rfl
      simp only [↓reduceIte]
      omega
  have hv2 : b2 = (sz.natAbs + n) * 2 ^ 64 / merged := by
    rw [contribution_base hb2, habs, hre]
  unfold ownOf own1Increase
  rw [hside, hbase, hagg]
  unfold ownBefore at hown ⊢
  cases buy
  · have hs : ¬ 0 < p.size := by
      rw [hp]
      intro h0
      exact absurd (hdir.mp h0) Bool.false_ne_true
    have hs2 : ¬ 0 < r.size := by
      rw [hr]
      have : sz < 0 := by
        rcases Int.lt_or_gt_of_ne hsz with h0 | h0
        · exact h0
        · exact absurd (hdir.mp h0) Bool.false_ne_true
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    rw [ite_eq_right hs] at hrem
    rw [ite_eq_right hs2] at hadd
    simp only [Option.map_some, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hown ⊢
    rw [hadd, hrem.1, ← hv1, ← hv2]
    rw [← hv1] at hown
    omega
  · have hs : 0 < p.size := by
      rw [hp]
      exact hdir.mpr rfl
    have hs2 : 0 < r.size := by
      rw [hr]
      have : 0 < sz := hdir.mpr rfl
      simp only [↓reduceIte]
      omega
    rw [ite_eq_left hs] at hrem
    rw [ite_eq_left hs2] at hadd
    simp only [Option.map_some, ↓reduceIte, Option.some.injEq] at hown ⊢
    rw [hadd, hrem.1, ← hv1, ← hv2]

/-! ## Composed with the premium -/

/-- The premium's view and the candidates' view read the same account: the side aggregates' long
    floor base and short entry notional, the gross floor base; the premium's empty live book is
    the one to which `aggregate_from_solvency` gives zero side aggregates. -/
structure Agrees (q : Solv) (s : RealSpec.LiveLiability.Solv) : Prop where
  /-- The side aggregates. -/
  side : q.side = s.side.map (fun t => (⟨t.longBase, t.shortNotional⟩ : Side))
  /-- The gross floor base. -/
  gross : q.grossBase = s.agg.base
  /-- The empty live book: no funded loss allowance, no obligation, a live status. -/
  empty : q.emptyLive = true ↔ (s.funded = none ∧ s.agg.count = 0 ∧ s.live = true)

/-- Off the exempt paths, the account's candidate has side aggregates, and the premium's own
    side's base is `ownBefore` of them; the gross floor base holds their long floor base when the
    account's does. -/
theorem own_agrees {q : Solv} {s : RealSpec.LiveLiability.Solv} (hq : Agrees q s) {f : Nat}
    (hx : ¬ Exempt q f) {c : Cand} (hc : fromSolvency s = .ok c) (buy : Bool) (n p b : Nat)
    (cert : Bool) (hl : ∀ t, s.side = some t → t.longBase ≤ s.agg.base) :
    ∃ t, c.side = some t ∧ t.longBase ≤ s.agg.base ∧
      (topAt q buy n p b f cert).own = ownBefore buy s t := by
  unfold fromSolvency at hc
  split at hc
  · cases hc
  · cases hc
    cases hs : s.side with
    | some t =>
      refine ⟨t, rfl, hl t hs, ?_⟩
      have hq1 : q.side = some ⟨t.longBase, t.shortNotional⟩ := by
        rw [hq.side, hs]
        rfl
      unfold topAt AtIn.own AtIn.short ownBefore
      rw [hq1, ← hq.gross]
      rfl
    | none =>
      have hq1 : q.side = none := by
        rw [hq.side, hs]
        rfl
      obtain ⟨-, -, hside⟩ := not_exempt hx
      have he : q.emptyLive = true := by
        rw [hq1] at hside
        simpa only [Option.isSome_none, Bool.false_or] using hside
      have hz := hq.empty.mp he
      refine ⟨⟨0, 0, 0⟩, by simp only [hz, and_self, ↓reduceIte], Nat.zero_le _, ?_⟩
      unfold topAt AtIn.own AtIn.short ownBefore
      rw [hq1, ← hq.gross]
      rfl

/-- A premium returned off the exempt paths and the early returns carries, as its base, the
    closure's answer at the own side's base. -/
theorem premium_base {q : Solv} {buy : Bool} {n p b f : Nat} {cert : Bool}
    {g : Nat → Except Nat Nat} {prem base : Nat} (hx : ¬ Exempt q f)
    (he : (topAt q buy n p b f cert).early = none)
    (h : premium q buy n p b f cert g = .ok (prem, base)) :
    g (topAt q buy n p b f cert).own = .ok base := by
  rw [premium_late q buy n p b f cert g hx he] at h
  cases hg : g (topAt q buy n p b f cert).own with
  | error e =>
    rw [hg] at h
    cases h
  | ok oa =>
    rw [hg] at h
    rw [(after_ok (topAt q buy n p b f cert) (oa := oa) h).2]

/-- A fresh Open: when the premium with the program's closure returns `(prem, base)` off the
    exempt paths and the early returns, and `openLive` accepts the position the trade opens (size
    `n` for a buy, `-n` for a sell, entered at the point), the own side's base of the candidate,
    which the next call reads, is `base`. -/
theorem premium_open_chain {q : Solv} {s : RealSpec.LiveLiability.Solv} (hq : Agrees q s)
    {buy : Bool} {n point backing f prem base : Nat} {p : RealSpec.PositionShape.Pos}
    {price : Nat} {index : Int} {cap : Nat} {c' : Cand} (hx : ¬ Exempt q f)
    (he : (topAt q buy n point backing f true).early = none)
    (hprem : premium q buy n point backing f true (ownAfter ⟨false, buy, n, point, none⟩) =
      .ok (prem, base))
    (hsize : p.size = if buy then (n : Int) else -(n : Int)) (hn : 0 < n)
    (hentry : p.entryPrice = point) (hl : ∀ t, s.side = some t → t.longBase ≤ s.agg.base)
    (h : openLive s true p price index cap = .ok c') :
    ownOf buy c' = some base := by
  have hg := premium_base hx he hprem
  obtain ⟨hoa, -, -⟩ := ownAfter_open_ok rfl hg
  obtain ⟨c, -, -, -, -, hc, -⟩ := openLive_ok h
  obtain ⟨t, ht, htl, hown⟩ := own_agrees hq hx hc buy n point backing true hl
  rw [openLive_own buy n point hsize hn hentry hc ht htl h, hoa, hown]

/-- An Increase: when the premium with the program's closure (the position read as `(sz, entry)`)
    returns `(prem, base)` off the exempt paths and the early returns, `merged` is the entry price
    `increase_entry_price` gives, and `resize` accepts the resized position (size `sz + n` for a
    buy of a long, `sz - n` for a sell of a short, entered at `merged`), the own side's base of
    the candidate, which the next call reads, is `base`. -/
theorem premium_increase_chain {q : Solv} {s : RealSpec.LiveLiability.Solv} (hq : Agrees q s)
    {buy : Bool} {n point backing f prem base : Nat} {sz : Int} {entry merged : Nat}
    {p r : RealSpec.PositionShape.Pos} {price : Nat} {index : Int} {cap : Option Nat}
    {c' : Cand} (hx : ¬ Exempt q f) (he : (topAt q buy n point backing f buy).early = none)
    (hprem : premium q buy n point backing f buy
      (ownAfter ⟨true, buy, n, point, some (sz, entry)⟩) = .ok (prem, base))
    (hmerged : entryPrice sz.natAbs entry n (sz.natAbs + n) point buy = .ok merged)
    (hp : p.size = sz) (hpe : p.entryPrice = entry)
    (hr : r.size = if buy then sz + n else sz - n) (hre : r.entryPrice = merged)
    (hdir : 0 < sz ↔ buy = true) (hsz : sz ≠ 0)
    (hl : ∀ t, s.side = some t → t.longBase ≤ s.agg.base)
    (h : resize s true p r price index cap = .ok c') :
    ownOf buy c' = some base := by
  have hg := premium_base hx he hprem
  obtain ⟨sz', entry', merged', hrd, hm', -, -, -, -, hle, hoa, -⟩ := ownAfter_increase_ok rfl hg
  cases hrd
  rw [hmerged] at hm'
  cases hm'
  obtain ⟨c, -, -, -, -, -, -, -, -, hc, -⟩ := resize_ok h
  obtain ⟨t, ht, htl, hown⟩ := own_agrees hq hx hc buy n point backing buy hl
  rw [hown] at hle hoa
  rw [resize_own buy sz entry n merged hp hpe hr hre hdir hsz hc ht htl hle h, hoa]

/-! ## On any model of the live liability -/

section Model
open Aeneas Aeneas.Std Result

/-- `openLive` returns a candidate only when `same` holds: the account and the position match. -/
theorem openLive_same {s : RealSpec.LiveLiability.Solv} {same : Bool}
    {p : RealSpec.PositionShape.Pos} {price : Nat} {index : Int} {cap : Nat} {c : Cand}
    (h : openLive s same p price index cap = .ok c) : same = true := by
  cases same with
  | true => rfl
  | false =>
    unfold openLive at h
    cases hf : fromSolvency s with
    | error e => rw [hf] at h; cases h
    | ok c0 => rw [hf] at h; simp at h

/-- `resize` returns a candidate only when `same` holds: the account and the positions match. -/
theorem resize_same {s : RealSpec.LiveLiability.Solv} {same : Bool}
    {p r : RealSpec.PositionShape.Pos} {price : Nat} {index : Int} {cap : Option Nat} {c : Cand}
    (h : resize s same p r price index cap = .ok c) : same = true := by
  cases same with
  | true => rfl
  | false =>
    unfold resize at h
    cases hf : fromSolvency s with
    | error e => rw [hf] at h; cases h
    | ok c0 => rw [hf] at h; simp at h

/-- `premium_open_chain` on any model of `Interface.LiveLiability`: when the model's
    `candidate_open_live_liability` returns a candidate `C` for an account `S` read alike by the
    premium and the position `P` the trade opens, the own side's base of `C` is the base the
    premium returned. -/
theorem premium_open_chain_answer {m : Interface.LiveLiability.Model}
    (hm : Interface.LiveLiability.Refines m) {q : Solv} {S : m.S} {P : m.P}
    (hq : Agrees q (m.solv S)) {buy : Bool} {n point backing f prem base : Nat}
    {price : Std.U64} {index : Std.I128} {cap : Std.U64} {C : m.C} (hx : ¬ Exempt q f)
    (he : (topAt q buy n point backing f true).early = none)
    (hprem : premium q buy n point backing f true (ownAfter ⟨false, buy, n, point, none⟩) =
      .ok (prem, base))
    (hsize : (m.pos P).size = if buy then (n : Int) else -(n : Int)) (hn : 0 < n)
    (hentry : (m.pos P).entryPrice = point)
    (hl : ∀ t, (m.solv S).side = some t → t.longBase ≤ (m.solv S).agg.base)
    (h : m.open_live S P price index cap = ok (.Ok C)) :
    ownOf buy (m.cand C) = some base := by
  have hs := (hm.open_live S P price index cap).ok_spec h
  rw [openLive_same hs] at hs
  exact premium_open_chain hq hx he hprem hsize hn hentry hl hs

/-- `premium_increase_chain` on any model of `Interface.LiveLiability`: when the model's
    `candidate_resize_live_liability` returns a candidate `C` for an account `S` read alike by the
    premium, the open position `P` and the resized position `Q`, the own side's base of `C` is the
    base the premium returned. -/
theorem premium_increase_chain_answer {m : Interface.LiveLiability.Model}
    (hm : Interface.LiveLiability.Refines m) {q : Solv} {S : m.S} {P Q : m.P}
    (hq : Agrees q (m.solv S)) {buy : Bool} {n point backing f prem base : Nat} {sz : Int}
    {entry merged : Nat} {price : Std.U64} {index : Std.I128} {cap : Option Std.U64} {C : m.C}
    (hx : ¬ Exempt q f) (he : (topAt q buy n point backing f buy).early = none)
    (hprem : premium q buy n point backing f buy
      (ownAfter ⟨true, buy, n, point, some (sz, entry)⟩) = .ok (prem, base))
    (hmerged : entryPrice sz.natAbs entry n (sz.natAbs + n) point buy = .ok merged)
    (hp : (m.pos P).size = sz) (hpe : (m.pos P).entryPrice = entry)
    (hr : (m.pos Q).size = if buy then sz + n else sz - n) (hre : (m.pos Q).entryPrice = merged)
    (hdir : 0 < sz ↔ buy = true) (hsz : sz ≠ 0)
    (hl : ∀ t, (m.solv S).side = some t → t.longBase ≤ (m.solv S).agg.base)
    (h : m.resize S P Q price index cap = ok (.Ok C)) :
    ownOf buy (m.cand C) = some base := by
  have hs := (hm.resize S P Q price index cap).ok_spec h
  rw [resize_same hs] at hs
  exact premium_increase_chain hq hx he hprem hmerged hp hpe hr hre hdir hsz hl hs

end Model

end Headline.CrowdPremiumChain
