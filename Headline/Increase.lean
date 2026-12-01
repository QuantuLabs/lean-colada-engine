/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Increase
public import Props.Increase

/-!
# Headline theorems on the extracted `candidate_increase_position`

Headline theorems on the extracted `candidate_increase_position` (programs/engine at commit
d8a4d29f), from `Interface.Increase` and the properties in `Props/Increase.lean`, when the three
`U256` operations return what `Interface.Increase.U256Exact` states. A position is read through
the fields the increase reads (`pos`).

Rust source: `accounting/position.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.Increase` gives it.

The theorems take the `Refines` statements of `Interface.Increase` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Increase
open Interface.Increase RealSpec.IncreaseM RealSpec.PositionShape
open RealSpec.DecreaseM (INVALID_ARGUMENT)

variable {m : Model}

/-- When the candidate after its encoding is returned, it is the candidate itself. -/
theorem encThen_ok {c c' : m.P} (h : m.encThen c' = ok (.Ok c)) : c = c' := by
  unfold Model.encThen at h
  cases hx : m.encode c' with
  | ret r =>
    rw [hx, bind_tc_ok] at h
    cases r with
    | Ok v => dsimp only at h; cases Result.ok_injective h; rfl
    | Err e => cases Result.ok_injective h
  | vis i k => rw [hx, bind_tc_vis] at h; exact absurd h vis_not_ok
  | div => rw [hx, bind_tc_div] at h; exact absurd h div_not_ok

/-- A candidate the increase returns is the answer of the specification: its written fields are
    those of `increase`, and its other fields are those of the position. -/
theorem candidate (h : Refines m) (hu : U256Exact m) {p c : m.P} {delta : Std.I64}
    {price : Std.U64} {index : Std.I128} {added : Std.U64}
    (hc : m.candidate_increase_position p delta price index added = ok (.Ok c)) :
    ∃ n, increase (m.pos p) delta.val price.val index.val added.val = .ok n ∧
      m.written c = n ∧ m.rest c = m.rest p := by
  have ha := h.increase hu p delta price index added
  cases hs : increase (m.pos p) delta.val price.val index.val added.val with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hc] at he; cases Result.ok_injective he
  | ok n =>
    rw [hs] at ha
    obtain ⟨c', h1, h2, h3⟩ := ha
    rw [hc] at h3
    have hcc := encThen_ok h3.symm
    subst hcc
    exact ⟨n, rfl, h1, h2⟩

/-- What an increase allocates: the candidate holds the allocated atoms of the position plus the
    added atoms, below `2^64`. -/
theorem allocates (h : Refines m) (hu : U256Exact m) {p c : m.P} {delta : Std.I64}
    {price : Std.U64} {index : Std.I128} {added : Std.U64}
    (hc : m.candidate_increase_position p delta price index added = ok (.Ok c)) :
    (m.pos c).allocated = (m.pos p).allocated + added.val ∧ (m.pos c).allocated < 2 ^ 64 := by
  obtain ⟨n, hs, hw, -⟩ := candidate h hu hc
  rw [(h.written c).2.2.2.2.2.1, hw]
  exact increase_allocates hs

/-- The entry price after an increase: the candidate's entry price is the sum of the absolute
    values of the size and of `delta`, times the old entry price, times the execution price, over
    the absolute size times the execution price plus the absolute value of `delta` times the old
    entry price; it lies between the old entry price and the execution price, and it is rounded up
    for a long (`delta > 0`) and down for a short. -/
theorem entry_price (h : Refines m) (hu : U256Exact m) {p c : m.P} {delta : Std.I64}
    {price : Std.U64} {index : Std.I128} {added : Std.U64}
    (hc : m.candidate_increase_position p delta price index added = ok (.Ok c)) :
    (m.pos c).entryPrice = entryAfter (side delta.val)
      (((m.pos p).size.natAbs + delta.val.natAbs) * (m.pos p).entryPrice * price.val)
      ((m.pos p).size.natAbs * price.val + delta.val.natAbs * (m.pos p).entryPrice) ∧
    min (m.pos p).entryPrice price.val ≤ (m.pos c).entryPrice ∧
    (m.pos c).entryPrice ≤ max (m.pos p).entryPrice price.val ∧
    (0 < delta.val →
      ((m.pos p).size.natAbs + delta.val.natAbs) * (m.pos p).entryPrice * price.val ≤
        (m.pos c).entryPrice *
          ((m.pos p).size.natAbs * price.val + delta.val.natAbs * (m.pos p).entryPrice)) ∧
    (delta.val < 0 →
      (m.pos c).entryPrice *
          ((m.pos p).size.natAbs * price.val + delta.val.natAbs * (m.pos p).entryPrice) ≤
        ((m.pos p).size.natAbs + delta.val.natAbs) * (m.pos p).entryPrice * price.val) := by
  obtain ⟨n, hs, hw, -⟩ := candidate h hu hc
  rw [(h.written c).2.1, hw]
  exact increase_entry hs

/-- The size, the notional, the funding basis and the revision after an increase: the size moves
    by `delta` on its side, the entry notional is the sum of the absolute values of the size and
    of `delta`, size times checkpoint plus remainder grows by `delta · index` with a remainder at
    least 0 and below the new absolute size, and the revision grows by 1. -/
theorem size_funding (h : Refines m) (hu : U256Exact m) {p c : m.P} {delta : Std.I64}
    {price : Std.U64} {index : Std.I128} {added : Std.U64}
    (hc : m.candidate_increase_position p delta price index added = ok (.Ok c)) :
    (m.pos c).size = (m.pos p).size + delta.val ∧ (m.pos c).size.sign = (m.pos p).size.sign ∧
    (m.pos c).notional = (m.pos p).size.natAbs + delta.val.natAbs ∧
    (m.pos c).size * (m.pos c).fundingCheckpoint + (m.pos c).fundingRemainder =
      (m.pos p).size * (m.pos p).fundingCheckpoint + (m.pos p).fundingRemainder +
        delta.val * index.val ∧
    0 ≤ (m.pos c).fundingRemainder ∧ (m.pos c).fundingRemainder < (m.pos c).size.natAbs ∧
    (m.pos c).revision = (m.pos p).revision + 1 := by
  obtain ⟨n, hs, hw, -⟩ := candidate h hu hc
  obtain ⟨w1, -, w3, w4, w5, -, w7⟩ := h.written c
  rw [w1, w3, w4, w5, w7, hw]
  obtain ⟨s1, s2, s3⟩ := increase_size hs
  obtain ⟨f1, f2, f3⟩ := increase_funding hs
  exact ⟨s1, s2, s3, f1, f2, f3, increase_revision hs⟩

/-- An increase writes no other field: the candidate has the rest of the position's fields, and
    in particular its status, pnl remainder, terminal gross credit and locked fee rate. -/
theorem keeps (h : Refines m) (hu : U256Exact m) {p c : m.P} {delta : Std.I64}
    {price : Std.U64} {index : Std.I128} {added : Std.U64}
    (hc : m.candidate_increase_position p delta price index added = ok (.Ok c)) :
    m.rest c = m.rest p ∧ (m.pos c).isOpen = (m.pos p).isOpen ∧
    (m.pos c).pnlRemainder = (m.pos p).pnlRemainder ∧
    (m.pos c).grossCredit = (m.pos p).grossCredit ∧ (m.pos c).feeBps = (m.pos p).feeBps := by
  obtain ⟨n, -, -, hr⟩ := candidate h hu hc
  exact ⟨hr, h.rest c p hr⟩

/-- A position the shape check accepts, with a `delta` of 0 or `i64::MIN`, a price of 0 or a
    `delta` on the other side of the size, is refused with `InvalidArgument`. -/
theorem refuses_argument (h : Refines m) (hu : U256Exact m) (p : m.P) (delta : Std.I64)
    (price : Std.U64) (index : Std.I128) (added : Std.U64) (hs : shape (m.pos p).toPos = .ok ())
    (hr : delta.val = 0 ∨ delta.val = I64_MIN ∨ price.val = 0 ∨
      side (m.pos p).size ≠ side delta.val) :
    ∃ e, m.candidate_increase_position p delta price index added = ok (.Err e) ∧
      m.code e = INVALID_ARGUMENT := by
  have ha := h.increase hu p delta price index added
  rw [increase_refuses_argument hs hr] at ha
  exact ha

/-- A position the shape check refuses is refused with `InvalidAccountData`. -/
theorem refuses_shape (h : Refines m) (hu : U256Exact m) (p : m.P) (delta : Std.I64)
    (price : Std.U64) (index : Std.I128) (added : Std.U64) {k : Nat}
    (hs : shape (m.pos p).toPos = .error k) :
    ∃ e, m.candidate_increase_position p delta price index added = ok (.Err e) ∧
      m.code e = INVALID_DATA := by
  have ha := h.increase hu p delta price index added
  rw [increase_refuses_shape hs] at ha
  exact ha

end Headline.Increase
