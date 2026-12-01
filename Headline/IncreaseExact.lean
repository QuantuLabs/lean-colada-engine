/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.IncreaseExact
public import Headline.Increase

/-!
# Headline theorems on the extracted `candidate_increase_position`

Headline theorems on the extracted `candidate_increase_position` (programs/engine at commit
d8a4d29f) with the three `U256` operations it calls, from `Interface.IncreaseExact` and the
headline theorems of `Headline/Increase.lean`: no hypothesis on what the operations answer.

Rust source: `accounting/position.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.IncreaseExact` gives it.

The theorems take the `Refines` statements of `Interface.IncreaseExact` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.IncreaseExact
open Interface.Increase RealSpec.IncreaseM RealSpec.PositionShape
open RealSpec.DecreaseM (INVALID_ARGUMENT)

variable {m : Model}

/-- On every input, the increase answers as `increase` of the fields read: a refusal of the same
    code, or a candidate whose written fields are those of the specification and whose other
    fields are those of the position, after its encoding. -/
theorem answer (h : Interface.IncreaseExact.Refines m) (p : m.P) (delta : Std.I64)
    (price : Std.U64) (index : Std.I128) (added : Std.U64) :
    m.Answer p (m.candidate_increase_position p delta price index added)
      (increase (m.pos p) delta.val price.val index.val added.val) :=
  h.base.increase h.exact p delta price index added

/-- What an increase allocates: the candidate holds the allocated atoms of the position plus the
    added atoms, below `2^64`. -/
theorem allocates (h : Interface.IncreaseExact.Refines m) {p c : m.P} {delta : Std.I64}
    {price : Std.U64} {index : Std.I128} {added : Std.U64}
    (hc : m.candidate_increase_position p delta price index added = ok (.Ok c)) :
    (m.pos c).allocated = (m.pos p).allocated + added.val ∧ (m.pos c).allocated < 2 ^ 64 :=
  Headline.Increase.allocates h.base h.exact hc

/-- The entry price after an increase: the sum of the absolute values of the size and of `delta`,
    times the old entry price, times the execution price, over the absolute size times the
    execution price plus the absolute value of `delta` times the old entry price; it lies between
    the old entry price and the execution price, rounded up for a long and down for a short. -/
theorem entry_price (h : Interface.IncreaseExact.Refines m) {p c : m.P} {delta : Std.I64}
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
        ((m.pos p).size.natAbs + delta.val.natAbs) * (m.pos p).entryPrice * price.val) :=
  Headline.Increase.entry_price h.base h.exact hc

/-- The size, the notional, the funding basis and the revision after an increase: the size moves
    by `delta` on its side, the entry notional is the sum of the absolute values of the size and
    of `delta`, size times checkpoint plus remainder grows by `delta · index` with a remainder at
    least 0 and below the new absolute size, and the revision grows by 1. -/
theorem size_funding (h : Interface.IncreaseExact.Refines m) {p c : m.P} {delta : Std.I64}
    {price : Std.U64} {index : Std.I128} {added : Std.U64}
    (hc : m.candidate_increase_position p delta price index added = ok (.Ok c)) :
    (m.pos c).size = (m.pos p).size + delta.val ∧ (m.pos c).size.sign = (m.pos p).size.sign ∧
    (m.pos c).notional = (m.pos p).size.natAbs + delta.val.natAbs ∧
    (m.pos c).size * (m.pos c).fundingCheckpoint + (m.pos c).fundingRemainder =
      (m.pos p).size * (m.pos p).fundingCheckpoint + (m.pos p).fundingRemainder +
        delta.val * index.val ∧
    0 ≤ (m.pos c).fundingRemainder ∧ (m.pos c).fundingRemainder < (m.pos c).size.natAbs ∧
    (m.pos c).revision = (m.pos p).revision + 1 :=
  Headline.Increase.size_funding h.base h.exact hc

/-- An increase writes no other field: the candidate has the rest of the position's fields, and
    in particular its status, pnl remainder, terminal gross credit and locked fee rate. -/
theorem keeps (h : Interface.IncreaseExact.Refines m) {p c : m.P} {delta : Std.I64}
    {price : Std.U64} {index : Std.I128} {added : Std.U64}
    (hc : m.candidate_increase_position p delta price index added = ok (.Ok c)) :
    m.rest c = m.rest p ∧ (m.pos c).isOpen = (m.pos p).isOpen ∧
    (m.pos c).pnlRemainder = (m.pos p).pnlRemainder ∧
    (m.pos c).grossCredit = (m.pos p).grossCredit ∧ (m.pos c).feeBps = (m.pos p).feeBps :=
  Headline.Increase.keeps h.base h.exact hc

/-- A position the shape check accepts, with a `delta` of 0 or `i64::MIN`, a price of 0 or a
    `delta` on the other side of the size, is refused with `InvalidArgument`. -/
theorem refuses_argument (h : Interface.IncreaseExact.Refines m) (p : m.P) (delta : Std.I64)
    (price : Std.U64) (index : Std.I128) (added : Std.U64) (hs : shape (m.pos p).toPos = .ok ())
    (hr : delta.val = 0 ∨ delta.val = I64_MIN ∨ price.val = 0 ∨
      side (m.pos p).size ≠ side delta.val) :
    ∃ e, m.candidate_increase_position p delta price index added = ok (.Err e) ∧
      m.code e = INVALID_ARGUMENT :=
  Headline.Increase.refuses_argument h.base h.exact p delta price index added hs hr

/-- A position the shape check refuses is refused with `InvalidAccountData`. -/
theorem refuses_shape (h : Interface.IncreaseExact.Refines m) (p : m.P) (delta : Std.I64)
    (price : Std.U64) (index : Std.I128) (added : Std.U64) {k : Nat}
    (hs : shape (m.pos p).toPos = .error k) :
    ∃ e, m.candidate_increase_position p delta price index added = ok (.Err e) ∧
      m.code e = INVALID_DATA :=
  Headline.Increase.refuses_shape h.base h.exact p delta price index added hs

end Headline.IncreaseExact
