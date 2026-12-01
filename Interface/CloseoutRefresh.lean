/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.CloseoutRefreshM

/-!
# Interface of the extracted `candidate_refresh_closeout_capacity_vnext`

Interface of the extracted `candidate_refresh_closeout_capacity_vnext`
(`accounting/liquidation.rs:220`, programs/engine at commit d8a4d29f). The market margin account,
the market solvency account and the answer of the conversion are abstract: the accounts are read
through the fields the refresh reads (`rd`; `inp` adds the two expected revisions), the answer of
`quote_e6_floor_wide` through its value or the code of its error (`quoteR`), and `set mg s a b`
is the solvency account `s` with the fields the refresh writes: the solvency revision `a` and a
certificate, ready when the margin has no bad debt, absorbing `b`, accepted at the margin's
revision and at the solvency revision of `s`, with the hash and the acceptance slot of the last
observation of `s`. The encoder `MarketSolvencyVNext::encode` and the conversion
`quote_e6_floor_wide` are functions of the program kept opaque at this extraction: the statement
holds whatever the encoder returns, and reads the answer of the conversion when it returns
(`quotes` states that it has returned when a candidate is returned). The conversion has its own
statement in `Interface/ConvertWide.lean`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CloseoutRefresh
open RealSpec.CloseoutRefreshM

/-- The extracted function, the encoder, the conversion and their readers, with an abstract
    `EngineError` `E` read through `code`, abstract margin and solvency accounts `Mg` and `S`, the
    encoder's bytes `B` and the conversion's answer `Q`. The expected revisions read by `rd` are
    not used. -/
structure Model where
  E : Type
  code : E → Nat
  Mg : Type
  S : Type
  B : Type
  Q : Type
  rd : Mg → S → In
  quoteR : Q → Except Nat Nat
  quote : Mg → S → Std.U8 → Result Q
  set : Mg → S → Std.U64 → Std.U64 → S
  encode : S → Result (core.result.Result B E)
  candidate_refresh_closeout_capacity_vnext :
    Mg → S → Std.U8 → Std.U64 → Std.U64 → Result (core.result.Result S E)

/-- The fields the refresh reads, with the expected revisions `em` and `es`. -/
def Model.inp (m : Model) (mg : m.Mg) (s : m.S) (em es : Std.U64) : In :=
  { m.rd mg s with expectedMargin := em.val, expectedSolvency := es.val }

/-- The candidate `c` after its encoding: `c` when the encoder answers `Ok`, the encoder's error
    when it answers `Err`. -/
def Model.encThen (m : Model) (c : m.S) : Result (core.result.Result m.S m.E) := do
  let x ← m.encode c
  match x with
  | .Ok _ => ok (.Ok c)
  | .Err e => ok (.Err e)

/-- What the function returns on `mg` and `s` when the specification answers: an error of code
    `c`; the account `s` itself; or, for a fresh certificate absorbing `mx`, the account with the
    refresh's fields written at the next solvency revision, after its encoding. -/
def Model.Answer (m : Model) (mg : m.Mg) (s : m.S) (x : Result (core.result.Result m.S m.E)) :
    Except Nat Out → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok .same => x = ok (.Ok s)
  | .ok (.fresh _ mx) => ∃ a b : Std.U64, a.val = (m.rd mg s).solvencyRevision + 1 ∧
      b.val = mx ∧ x = m.encThen (m.set mg s a b)

/-- The statements: a solvency revision is below `2^64`; `set` writes the solvency revision and
    the certificate it is given and no other field the refresh reads, and leaves the arguments of
    the conversion; when a candidate is returned, the conversion has returned; the refusals of the
    checks are the function's, before the conversion; and when the conversion returns `x`, the
    function is `refresh` of its answer and the fields read. -/
structure Refines (m : Model) : Prop where
  revision_lt : ∀ mg s, (m.rd mg s).solvencyRevision < 2 ^ 64
  set_reads : ∀ mg s a b, m.rd mg (m.set mg s a b) =
    { m.rd mg s with
      solvencyRevision := a.val,
      cert := some ⟨decide ((m.rd mg s).badDebt = 0), b.val, (m.rd mg s).marginRevision,
        (m.rd mg s).solvencyRevision, true, (m.rd mg s).obsSlot⟩ }
  quote_set : ∀ mg s a b d, m.quote mg (m.set mg s a b) d = m.quote mg s d
  quotes : ∀ mg s d em es c, m.candidate_refresh_closeout_capacity_vnext mg s d em es = ok (.Ok c) →
    ∃ x, m.quote mg s d = ok x
  refuses : ∀ mg s d em es k, checks (m.inp mg s em es) = .error k →
    ∃ e, m.candidate_refresh_closeout_capacity_vnext mg s d em es = ok (.Err e) ∧ m.code e = k
  refresh : ∀ mg s d em es x, m.quote mg s d = ok x →
    m.Answer mg s (m.candidate_refresh_closeout_capacity_vnext mg s d em es)
      (refresh (m.quoteR x) (m.inp mg s em es))

end Interface.CloseoutRefresh
