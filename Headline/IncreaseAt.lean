/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.IncreaseAt
public import Headline.IncreaseExact

/-!
# Headline theorems on `increase_entry_price` and `candidate_increase_position_at`

Stated on `Interface.IncreaseAt` and `Spec/IncreaseAt.lean` (programs/engine at the release tree
5b65de6c, engine tree 35112c97). At a merged entry price of 0, `candidate_increase_position_at`
satisfies the statements of `Interface/Increase.lean` (`refines_zero`, `exact_zero`), so that the
headline theorems of `Headline/Increase.lean` and `Headline/IncreaseExact.lean` hold of it; at a
merged entry price that is not 0, it answers the candidate of `RealSpec.IncreaseM.increase` with
that entry price (`given`). A position is read through the fields the increase reads (`pos`).

Rust source: `accounting/position.rs` under `programs/engine/src` at commit 5b65de6c, as
`Interface.IncreaseAt` gives it.

The theorems on the extraction take the `Refines` statements of `Interface.IncreaseAt` as
hypotheses; the extracted code and the proofs that it satisfies them are kept outside this
repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.IncreaseAt
open Interface.IncreaseAt RealSpec.IncreaseM RealSpec.IncreaseAt

variable {m : Model}

/-- At a merged entry price of 0, `candidate_increase_position_at` satisfies the statements of
    `Interface.Increase`: it is `RealSpec.IncreaseM.increase`, the specification of the former
    `candidate_increase_position`, on every input. -/
theorem refines_zero (h : Refines m) : Interface.Increase.Refines m.atZero where
  written := h.written
  rest := h.rest
  increase hu p delta price index added := by
    have ha := h.increase_at hu p delta price index added 0#u64
    rw [show (0#u64 : Std.U64).val = 0 from rfl, increaseAt_zero] at ha
    exact ha

/-- At a merged entry price of 0, with the three `U256` operations: the statements of
    `Interface.IncreaseExact`, with no hypothesis on what the operations answer. -/
theorem exact_zero (h : RefinesExact m) : Interface.IncreaseExact.Refines m.atZero :=
  ⟨refines_zero h.base, h.exact⟩

/-- On every input, `increase_entry_price` answers as `entryPrice`: a refusal of the same code, or
    the entry price it computes. -/
theorem entry_answer (h : RefinesExact m) (old entry dn next price : Std.U64) (buy : Bool) :
    m.EntryAnswer (m.increase_entry_price old entry dn next price buy)
      (entryPrice old.val entry.val dn.val next.val price.val buy) :=
  h.base.entry h.exact old entry dn next price buy

/-- An entry price that `increase_entry_price` returns is `next · entry · price` over
    `old · price + dn · entry`, rounded up for a buy and down otherwise, and at least 1. -/
theorem entry_ok (h : Refines m) (hu : U256Exact m) {old entry dn next price v : Std.U64}
    {buy : Bool} (he : m.increase_entry_price old entry dn next price buy = ok (.Ok v)) :
    v.val = entryAfter buy (next.val * entry.val * price.val)
      (old.val * price.val + dn.val * entry.val) ∧ 0 < v.val := by
  have ha := h.entry hu old entry dn next price buy
  cases hs : entryPrice old.val entry.val dn.val next.val price.val buy with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he', -⟩ := ha
    rw [he] at he'
    cases Result.ok_injective he'
  | ok w =>
    rw [hs] at ha
    obtain ⟨w', hw', hx⟩ := ha
    rw [he] at hx
    have hv : v = w' := by
      have hvw := Result.ok_injective hx
      cases hvw
      rfl
    obtain ⟨h1, h2, -⟩ := entryPrice_ok hs
    rw [hv, hw']
    exact ⟨h1, h2⟩

/-- On every input, `candidate_increase_position_at` answers as `increaseAt` of the fields read:
    a refusal of the same code, or a candidate whose written fields are those of the
    specification and whose other fields are those of the position, after its encoding. -/
theorem answer (h : RefinesExact m) (p : m.P) (delta : Std.I64) (price : Std.U64)
    (index : Std.I128) (added merged : Std.U64) :
    m.atZero.Answer p (m.candidate_increase_position_at p delta price index added merged)
      (increaseAt (m.pos p) delta.val price.val index.val added.val merged.val) :=
  h.base.increase_at h.exact p delta price index added merged

/-- A candidate that `candidate_increase_position_at` returns is the answer of the
    specification: its written fields are those of `increaseAt`, and its other fields are those
    of the position. -/
theorem candidate_at (h : Refines m) (hu : U256Exact m) {p c : m.P} {delta : Std.I64}
    {price : Std.U64} {index : Std.I128} {added merged : Std.U64}
    (hc : m.candidate_increase_position_at p delta price index added merged = ok (.Ok c)) :
    ∃ n, increaseAt (m.pos p) delta.val price.val index.val added.val merged.val = .ok n ∧
      m.written c = n ∧ m.rest c = m.rest p := by
  have ha := h.increase_at hu p delta price index added merged
  cases hs : increaseAt (m.pos p) delta.val price.val index.val added.val merged.val with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hc] at he
    cases Result.ok_injective he
  | ok n =>
    rw [hs] at ha
    obtain ⟨c', h1, h2, h3⟩ := ha
    rw [hc] at h3
    have hcc := Headline.Increase.encThen_ok h3.symm
    subst hcc
    exact ⟨n, rfl, h1, h2⟩

/-- At a merged entry price that is not 0, on a position and an increase that
    `RealSpec.IncreaseM.increase` accepts with the candidate `n`, `candidate_increase_position_at`
    answers the candidate `n` with that entry price, after its encoding. -/
theorem given (h : Refines m) (hu : U256Exact m) {p : m.P} {delta : Std.I64} {price : Std.U64}
    {index : Std.I128} {added merged : Std.U64} {n : Next} (hm : merged.val ≠ 0)
    (hs : increase (m.pos p) delta.val price.val index.val added.val = .ok n) :
    m.atZero.Answer p (m.candidate_increase_position_at p delta price index added merged)
      (.ok { n with entryPrice := merged.val }) := by
  have ha := h.increase_at hu p delta price index added merged
  rw [increaseAt_given hm hs] at ha
  exact ha

/-- A candidate that `candidate_increase_position_at` returns at a merged entry price that is not
    0 has that entry price; its size, entry notional, funding checkpoint and remainder, allocated
    atoms and revision are those of `RealSpec.IncreaseM.increase`, and its other fields are those
    of the position. -/
theorem given_candidate (h : Refines m) (hu : U256Exact m) {p c : m.P} {delta : Std.I64}
    {price : Std.U64} {index : Std.I128} {added merged : Std.U64} (hm : merged.val ≠ 0)
    (hc : m.candidate_increase_position_at p delta price index added merged = ok (.Ok c)) :
    m.written c = ⟨(m.pos p).size + delta.val, merged.val, ((m.pos p).size + delta.val).natAbs,
      Int.ediv ((m.pos p).size * (m.pos p).fundingCheckpoint + delta.val * index.val +
        (m.pos p).fundingRemainder) ((m.pos p).size + delta.val),
      Int.emod ((m.pos p).size * (m.pos p).fundingCheckpoint + delta.val * index.val +
        (m.pos p).fundingRemainder) ((m.pos p).size + delta.val),
      (m.pos p).allocated + added.val, (m.pos p).revision + 1⟩ ∧ m.rest c = m.rest p := by
  obtain ⟨n, hs, hw, hr⟩ := candidate_at h hu hc
  exact ⟨hw.trans (increaseAt_given_fields hm hs), hr⟩

end Headline.IncreaseAt
