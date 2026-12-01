/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.LiveLiability

/-!
# Interface of the live liability of `accounting::solvency`

The live liability of `accounting::solvency` at commit d8a4d29f: `live_upper` (solvency.rs:485),
`compute_live_upper` (:467), `select_live_upper` (:558), `aggregate_from_solvency` (:412) and the
four candidates `candidate_observe_live_liability` (:583), `candidate_open_live_liability`
(:599), `candidate_remove_live_liability` (:656) and `candidate_resize_live_liability` (:696).
For each one, its signature and what it returns on every input: the function of
`RealSpec.LiveLiability` of the same name, errors read as codes. A solvency account is read as
`Solv`, a position as `Pos`, a candidate as `Cand`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.LiveLiability
open RealSpec.LiveLiability

/-- The extracted functions, with abstract account, position, candidate and error types read
    through `solv`, `pos`, `cand` and `code`. `same s p` says that the account and the position
    name the same market, incarnation, collateral descriptor and descriptor hash; `sameQ q p` says
    the same of a resized position and the open position. -/
structure Model where
  S : Type
  P : Type
  C : Type
  E : Type
  code : E → Nat
  solv : S → Solv
  pos : P → RealSpec.PositionShape.Pos
  cand : C → Cand
  same : S → P → Bool
  sameQ : P → P → Bool
  live_upper : C → Std.U128 → Std.U64 → Std.U64 → Std.I128 → Bool →
    Result (core.result.Result Std.U64 E)
  compute_live_upper : C → Std.U64 → Std.I128 → Bool → Result (core.result.Result Unit E × C)
  select_live_upper : S → C → Std.U64 → Std.I128 → Result (core.result.Result Unit E × C)
  aggregate_from_solvency : S → Result (core.result.Result C E)
  observe : S → Std.U64 → Std.I128 → Result (core.result.Result C E)
  open_live : S → P → Std.U64 → Std.I128 → Std.U64 → Result (core.result.Result C E)
  remove : S → P → Std.U64 → Std.I128 → Result (core.result.Result C E)
  resize : S → P → P → Std.U64 → Std.I128 → Option Std.U64 → Result (core.result.Result C E)

/-- A function that sets the upper bound of the candidate `c` returns, and reads as `s`: on
    `.ok u`, `Ok` and `c` with the upper bound `u`; on `.error k`, an error of code `k` and `c`
    unchanged. -/
def Sets (m : Model) (x : Result (core.result.Result Unit m.E × m.C)) (c : m.C)
    (s : Except Nat Nat) : Prop :=
  ∃ r, x = ok r ∧
    match s with
    | .ok u => r.1 = .Ok () ∧ m.cand r.2 = { m.cand c with upper := u }
    | .error k => ∃ e, r.1 = .Err e ∧ m.code e = k ∧ r.2 = c

/-- What each function returns, on every input.
    - `live_upper`: `liveUpper` of the candidate's aggregates (the numerator of the live
      liability divided by `2^64` and rounded up, `u64::MAX` past it when saturating).
    - `compute_live_upper`: sets the upper bound to `computeUpper`.
    - `select_live_upper`: sets it to `selectUpper` (the entry notional with a funded loss
      allowance, `compute_live_upper` saturating without one).
    - `aggregate_from_solvency`: `fromSolvency` of the account.
    - the four candidates: `observe`, `openLive`, `remove` and `resize` of the account and the
      positions read through `same`, `sameQ` and `pos`. -/
structure Refines (m : Model) : Prop where
  live_upper : ∀ c pb pn price index sat,
    Interface.Refines m.code (m.live_upper c pb pn price index sat) (fun v => v.val)
      (liveUpper (m.cand c).agg pb.val pn.val price.val index.val sat)
  compute_live_upper : ∀ c price index sat,
    Sets m (m.compute_live_upper c price index sat) c
      (computeUpper (m.cand c).agg price.val index.val sat)
  select_live_upper : ∀ s c price index,
    Sets m (m.select_live_upper s c price index) c
      (selectUpper (m.solv s).funded.isSome (m.cand c).agg price.val index.val)
  aggregate_from_solvency : ∀ s,
    Interface.Refines m.code (m.aggregate_from_solvency s) m.cand (fromSolvency (m.solv s))
  observe : ∀ s price index,
    Interface.Refines m.code (m.observe s price index) m.cand
      (observe (m.solv s) price.val index.val)
  open_live : ∀ s p price index cap,
    Interface.Refines m.code (m.open_live s p price index cap) m.cand
      (openLive (m.solv s) (m.same s p) (m.pos p) price.val index.val cap.val)
  remove : ∀ s p price index,
    Interface.Refines m.code (m.remove s p price index) m.cand
      (remove (m.solv s) (m.same s p) (m.pos p) price.val index.val)
  resize : ∀ s p q price index cap,
    Interface.Refines m.code (m.resize s p q price index cap) m.cand
      (resize (m.solv s) (m.same s p && m.sameQ q p) (m.pos p) (m.pos q) price.val index.val
        (cap.map (fun k => k.val)))

end Interface.LiveLiability
