/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CloseoutRefresh
public import Props.CloseoutRefresh

/-!
# Headline theorems on the extracted `candidate_refresh_closeout_capacity_vnext`

Headline theorems on the extracted `candidate_refresh_closeout_capacity_vnext` (programs/engine
at commit d8a4d29f), from `Interface.CloseoutRefresh` and the properties in
`Props/CloseoutRefresh.lean`. An account is read through the fields the refresh reads (`rd`).

Rust source: `accounting/liquidation.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.CloseoutRefresh` gives it.

The theorems take the `Refines` statements of `Interface.CloseoutRefresh` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.CloseoutRefresh
open Interface.CloseoutRefresh RealSpec.CloseoutRefreshM
open RealSpec.CloseoutCap (U64_MAX)

variable {m : Model}

/-- When the candidate after its encoding is returned, it is the candidate itself. -/
theorem encThen_ok {c c' : m.S} (h : m.encThen c' = ok (.Ok c)) : c = c' := by
  unfold Model.encThen at h
  cases hx : m.encode c' with
  | ret r =>
    rw [hx, bind_tc_ok] at h
    cases r with
    | Ok v => dsimp only at h; cases Result.ok_injective h; rfl
    | Err e => cases Result.ok_injective h
  | vis i k => rw [hx, bind_tc_vis] at h; exact absurd h vis_not_ok
  | div => rw [hx, bind_tc_div] at h; exact absurd h div_not_ok

/-- A candidate the function returns: the conversion returned `x`; either the specification
    answers that the account stays as it is and the candidate is the account, or it answers a
    fresh certificate absorbing `b` and the candidate is the account with the refresh's fields
    written at the next solvency revision `a`. -/
theorem candidate (h : Refines m) {mg : m.Mg} {s : m.S} {d : Std.U8} {em es : Std.U64} {c : m.S}
    (hc : m.candidate_refresh_closeout_capacity_vnext mg s d em es = ok (.Ok c)) :
    ∃ x, m.quote mg s d = ok x ∧
      ((refresh (m.quoteR x) (m.inp mg s em es) = .ok .same ∧ c = s) ∨
        ∃ a b : Std.U64, refresh (m.quoteR x) (m.inp mg s em es) =
            .ok (.fresh (decide ((m.rd mg s).badDebt = 0)) b.val) ∧
          a.val = (m.rd mg s).solvencyRevision + 1 ∧ c = m.set mg s a b) := by
  obtain ⟨x, hx⟩ := h.quotes mg s d em es c hc
  have ha := h.refresh mg s d em es x hx
  cases hs : refresh (m.quoteR x) (m.inp mg s em es) with
  | error k =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hc] at he; cases Result.ok_injective he
  | ok o =>
    cases o with
    | same =>
      rw [hs] at ha
      have ha' : m.candidate_refresh_closeout_capacity_vnext mg s d em es = ok (.Ok s) := ha
      rw [hc] at ha'
      have hcs : c = s := core.result.Result.Ok.inj (Result.ok_injective ha')
      exact ⟨x, hx, Or.inl ⟨hs, hcs⟩⟩
    | fresh r mx =>
      rw [hs] at ha
      obtain ⟨a, b, h1, h2, h3⟩ := ha
      rw [hc] at h3
      obtain ⟨w, -, -, hrr, -⟩ := refresh_fresh hs
      have hrr' : r = decide ((m.rd mg s).badDebt = 0) := hrr
      exact ⟨x, hx, Or.inr ⟨a, b, by rw [hs, h2, hrr'], h1, encThen_ok h3.symm⟩⟩

/-- What the refresh checked: both revisions were the ones expected, the margin and solvency
    accounts are linked, the solvency account is live, and its last observation hash is not 32
    zero bytes. -/
theorem refresh_checked (h : Refines m) {mg : m.Mg} {s : m.S} {d : Std.U8} {em es : Std.U64}
    {c : m.S} (hc : m.candidate_refresh_closeout_capacity_vnext mg s d em es = ok (.Ok c)) :
    (m.rd mg s).marginRevision = em.val ∧ (m.rd mg s).solvencyRevision = es.val ∧
      (m.rd mg s).linked = true ∧ (m.rd mg s).live = true ∧ (m.rd mg s).obsZero = false := by
  obtain ⟨x, -, hs | ⟨a, b, hs, -, -⟩⟩ := candidate h hc
  · exact checks_ok (refresh_ok hs.1).1
  · exact checks_ok (refresh_ok hs).1

/-- The certificate a refresh writes: a candidate that is not the account itself is the account
    at the next solvency revision, with every other field the refresh reads unchanged, holding a
    certificate that is ready exactly when the margin has no bad debt, absorbs the smaller of the
    conversion value `w` and `u64::MAX`, less the bad debt and floored at 0, and is accepted at
    the margin's revision and at the account's solvency revision, with the hash and the acceptance
    slot of the account's last observation. -/
theorem fresh_certificate (h : Refines m) {mg : m.Mg} {s : m.S} {d : Std.U8} {em es : Std.U64}
    {c : m.S} (hc : m.candidate_refresh_closeout_capacity_vnext mg s d em es = ok (.Ok c))
    (hne : c ≠ s) :
    ∃ x w, m.quote mg s d = ok x ∧ m.quoteR x = .ok w ∧
      m.rd mg c = { m.rd mg s with
        solvencyRevision := (m.rd mg s).solvencyRevision + 1,
        cert := some ⟨decide ((m.rd mg s).badDebt = 0), min w U64_MAX - (m.rd mg s).badDebt,
          (m.rd mg s).marginRevision, (m.rd mg s).solvencyRevision, true,
              (m.rd mg s).obsSlot⟩ } := by
  obtain ⟨x, hx, hs | ⟨a, b, hs, ha, hcs⟩⟩ := candidate h hc
  · exact absurd hs.2 hne
  · obtain ⟨w, hq, hmx, -, -, -, -⟩ := refresh_fresh hs
    have hmx' : b.val = min w U64_MAX - (m.rd mg s).badDebt := hmx
    refine ⟨x, w, hx, hq, ?_⟩
    rw [hcs, h.set_reads, ha, hmx']

/-- A refresh settles: refreshing its candidate again, at the same margin revision and at the
    candidate's solvency revision, returns the candidate unchanged. -/
theorem refresh_settles (h : Refines m) {mg : m.Mg} {s : m.S} {d : Std.U8} {em es : Std.U64}
    {c : m.S} (hc : m.candidate_refresh_closeout_capacity_vnext mg s d em es = ok (.Ok c))
    (es' : Std.U64) (he : es'.val = (m.rd mg c).solvencyRevision) :
    m.candidate_refresh_closeout_capacity_vnext mg c d em es' = ok (.Ok c) := by
  obtain ⟨x, hx, hs | ⟨a, b, hs, ha, hcs⟩⟩ := candidate h hc
  · obtain ⟨hsame, hcs⟩ := hs
    subst hcs
    have hes := (checks_ok (refresh_ok hsame).1).2.1
    have hi : m.inp mg c em es' = m.inp mg c em es := by
      unfold Model.inp
      have : es'.val = es.val := he.trans hes
      rw [this]
    have hans := h.refresh mg c d em es' x hx
    rw [hi, hsame] at hans
    exact hans
  · subst hcs
    have hq2 : m.quote mg (m.set mg s a b) d = ok x := (h.quote_set mg s a b d).trans hx
    have hans := h.refresh mg (m.set mg s a b) d em es' x hq2
    rw [h.set_reads] at he
    have he' : es'.val = (m.rd mg s).solvencyRevision + 1 := he.trans ha
    have hi : m.inp mg (m.set mg s a b) em es' =
        next (m.inp mg s em es) (decide ((m.rd mg s).badDebt = 0)) b.val := by
      simp only [Model.inp, next, h.set_reads, he', ha]
    rw [hi, RealSpec.CloseoutRefreshM.refresh_settles hs] at hans
    exact hans

/-- A revision that is not the one expected is refused with `StateVersionMismatch`, before the
    conversion. -/
theorem refuses_revision (h : Refines m) (mg : m.Mg) (s : m.S) (d : Std.U8) (em es : Std.U64)
    (hr : (m.rd mg s).marginRevision ≠ em.val ∨ (m.rd mg s).solvencyRevision ≠ es.val) :
    ∃ e, m.candidate_refresh_closeout_capacity_vnext mg s d em es = ok (.Err e) ∧
      m.code e = STATE_VERSION_MISMATCH :=
  h.refuses mg s d em es _ (checks_revision (i := m.inp mg s em es) hr)

/-- With both revisions the ones expected, accounts not linked, a solvency account that is not
    live or a last observation hash of 32 zero bytes are refused with
    `OperationSequenceMismatch`, before the conversion. -/
theorem refuses_link (h : Refines m) (mg : m.Mg) (s : m.S) (d : Std.U8) (em es : Std.U64)
    (h1 : (m.rd mg s).marginRevision = em.val) (h2 : (m.rd mg s).solvencyRevision = es.val)
    (hl : (m.rd mg s).linked = false ∨ (m.rd mg s).live = false ∨ (m.rd mg s).obsZero = true) :
    ∃ e, m.candidate_refresh_closeout_capacity_vnext mg s d em es = ok (.Err e) ∧
      m.code e = SEQUENCE :=
  h.refuses mg s d em es _ (checks_link (i := m.inp mg s em es) h1 h2 hl)

end Headline.CloseoutRefresh
