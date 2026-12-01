/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.FreezeCoreM

/-!
# Interface of the extracted `candidate_freeze_terminal_coverage_core_vnext`

Interface of the extracted `candidate_freeze_terminal_coverage_core_vnext`
(`accounting/terminal.rs:332`, programs/engine at commit d8a4d29f). The market margin account,
the market solvency account and the answer of the conversion are abstract: the accounts are read
through the fields the freeze reads (`rd`; `inp` adds the matcher inventory and obligation
count), the answer of `quote_e6_floor_wide` through its value or the code of its error
(`quoteR`), a solvency account through the eight fields the freeze writes (`frozen`) and through
all its other fields (`rest`), and its last observation through its lower and upper prices and
its acceptance slot (`obs`). The encoder `MarketSolvencyVNext::encode` and the conversion
`quote_e6_floor_wide` are functions of the program kept opaque at this extraction: the
statement holds whatever the encoder returns, and for each answer of the conversion (`quotes`
states that it has returned when a candidate is returned). The conversion has its own statement
in `Interface/ConvertWide.lean`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.FreezeCore
open RealSpec.FreezeCoreM

/-- The eight fields the freeze writes: the terminal asset, the coverage, the terminal lower and
    upper prices, the slot the funding is frozen at, whether the terminal phase is `ClaimsReady`,
    the transition nonce and the solvency revision. -/
structure Frozen where
  asset : Nat
  coverage : Nat
  pLo : Nat
  pHi : Nat
  frozenAt : Nat
  claimsReady : Bool
  nonce : Nat
  revision : Nat

/-- The extracted function, the encoder, the conversion and their readers, with an abstract
    `EngineError` `E` read through `code`, abstract margin and solvency accounts `Mg` and `S`, the
    encoder's bytes `B`, the conversion's answer `Q` and the other fields of a solvency account
    `R`. The matcher inventory and obligation count read by `rd` are not used. -/
structure Model where
  E : Type
  code : E → Nat
  Mg : Type
  S : Type
  B : Type
  Q : Type
  R : Type
  rd : Mg → S → In
  quoteR : Q → Except Nat Nat
  quote : Mg → S → Std.U8 → Result Q
  frozen : S → Frozen
  obs : S → Nat × Nat × Nat
  rest : S → R
  encode : S → Result (core.result.Result B E)
  candidate_freeze_terminal_coverage_core_vnext :
    Mg → S → Std.I64 → Std.U32 → Std.U8 → Result (core.result.Result S E)

/-- The fields the freeze reads, with the matcher inventory `mi` and obligation count `mc`. -/
def Model.inp (m : Model) (mg : m.Mg) (s : m.S) (mi : Std.I64) (mc : Std.U32) : In :=
  { m.rd mg s with matcherInventory := mi.val, matcherCount := mc.val }

/-- The candidate `c` after its encoding: `c` when the encoder answers `Ok`, the encoder's error
    when it answers `Err`. -/
def Model.encThen (m : Model) (c : m.S) : Result (core.result.Result m.S m.E) := do
  let x ← m.encode c
  match x with
  | .Ok _ => ok (.Ok c)
  | .Err e => ok (.Err e)

/-- The fields written for an answer `o` of the specification on the solvency account `s`: the
    asset, the coverage, the nonce and the revision of `o`, the prices and the acceptance slot of
    the last observation of `s`, and the phase `ClaimsReady`. -/
def Model.writes (m : Model) (s : m.S) (o : Out) : Frozen :=
  ⟨o.asset, o.coverage, (m.obs s).1, (m.obs s).2.1, (m.obs s).2.2, true, o.nonce, o.revision⟩

/-- What the function returns on the solvency account `s` when the specification answers: an
    error of code `c`, or an account with the fields `writes s o` and the other fields of `s`,
    after its encoding. -/
def Model.Answer (m : Model) (s : m.S) (x : Result (core.result.Result m.S m.E)) :
    Except Nat Out → Prop
  | .error c => ∃ e, x = ok (.Err e) ∧ m.code e = c
  | .ok o => ∃ c, m.frozen c = m.writes s o ∧ m.rest c = m.rest s ∧ x = m.encThen c

/-- The statements: when a candidate is returned, the conversion has returned; the refusals of the
    checks are the function's, before the conversion; and when the conversion returns `x`, the
    function is `freeze` of its answer and the fields read. -/
structure Refines (m : Model) : Prop where
  quotes : ∀ mg s mi mc d c,
    m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d = ok (.Ok c) →
      ∃ x, m.quote mg s d = ok x
  refuses : ∀ mg s mi mc d k, checks (m.inp mg s mi mc) = .error k →
    ∃ e, m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d = ok (.Err e) ∧
      m.code e = k
  freeze : ∀ mg s mi mc d x, m.quote mg s d = ok x →
    m.Answer s (m.candidate_freeze_terminal_coverage_core_vnext mg s mi mc d)
      (freeze (m.quoteR x) (m.inp mg s mi mc))

end Interface.FreezeCore
