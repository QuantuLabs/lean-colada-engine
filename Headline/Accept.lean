/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Accept

/-!
# Headline theorems on the extracted `candidate_accept_joint_observation_secure_vnext`

Headline theorems on the extracted `candidate_accept_joint_observation_secure_vnext`
(programs/engine at commit d8a4d29f), from `Interface.Accept` and the properties in
`Props/Accept.lean`, on every input on which the encoder returns for the account and for the
candidate: what an answer that is not a refusal requires; when the function writes nothing;
what a commit writes; and the refusal of mismatched secure references.

Rust source: `accounting/solvency.rs` under `programs/engine/src` at commit d8a4d29f, as
`Interface.Accept` gives it.

The theorems take the `Refines` statements of `Interface.Accept` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Accept
open Interface.Accept RealSpec.AcceptM RealSpec.SolvencyCheck
open RealSpec.ValidateLive (Live)
open RealSpec.SolvencyEncodes (encodesTo)

variable {m : Model}

/-- A function that returns an answer had an answer of the specification. -/
theorem spec_ok (h : Refines m) {s : m.S} {j : m.J} {f : m.F} {l : m.L} {k : m.K} {n : m.N}
    {y1 y2 : core.result.Result m.B m.E} (h1 : m.encode s = ok y1)
    (h2 : m.encode (m.cand s j f l n) = ok y2) {o : m.O}
    (hc : m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok (.Ok o)) :
    ∃ st, @accept m.B m.dec (m.encR y1) (m.encR y2) (m.rd s j f l k n) = .ok st := by
  have ha := h.accept s j f l k n y1 y2 h1 h2
  cases hs : @accept m.B m.dec (m.encR y1) (m.encR y2) (m.rd s j f l k n) with
  | error c =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    rw [hc] at he; cases Result.ok_injective he
  | ok st => exact ⟨st, rfl⟩

/-- What an answer that is not a refusal requires: the next and the current secure references are
    both set or both unset; the account was encoded, is live, inactive, not frozen, with its four
    keys set, and its last joint observation has the identity shape; the live liability candidate
    has its shape; the observation has the identity shape; the funding revision did not overflow;
    and the funding candidate passes its tests. -/
theorem requires (h : Refines m) {s : m.S} {j : m.J} {f : m.F} {l : m.L} {k : m.K} {n : m.N}
    {y1 y2 : core.result.Result m.B m.E} (h1 : m.encode s = ok y1)
    (h2 : m.encode (m.cand s j f l n) = ok y2) {o : m.O}
    (hc : m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok (.Ok o)) :
    (m.rd s j f l k n).secureNext = (m.rd s j f l k n).secureCur ∧
      (∃ b, m.encR y1 = .ok b) ∧ (m.rd s j f l k n).live.ready ∧
      (m.rd s j f l k n).last.identity ∧
      liabilityShape (m.rd s j f l k n).base (m.rd s j f l k n).entry
        (m.rd s j f l k n).funding (m.rd s j f l k n).count (m.rd s j f l k n).upper = .ok () ∧
      (m.rd s j f l k n).obs.identity ∧
      ¬ ((m.rd s j f l k n).f.changed = true ∧ 2 ^ 64 ≤ (m.rd s j f l k n).fundingRevision + 1) ∧
      fundingOk (m.rd s j f l k n) = true := by
  obtain ⟨st, hst⟩ := spec_ok h h1 h2 hc
  obtain ⟨hs, hl, ho, b, hb, hr, hla, ht⟩ := @accept_ok m.B m.dec _ _ _ _ hst
  obtain ⟨hno, hf, -⟩ := @tail_ok m.B m.dec _ _ _ _ ht
  exact ⟨hs, ⟨b, hb⟩, hr, hla, hl, ho, hno, hf⟩

/-- No write: when the function writes nothing, the commit kind is `Observe` and the encoder
    writes the candidate to the bytes it writes for the account. -/
theorem noWrite (h : Refines m) {s : m.S} {j : m.J} {f : m.F} {l : m.L} {k : m.K} {n : m.N}
    {y1 y2 : core.result.Result m.B m.E} (h1 : m.encode s = ok y1)
    (h2 : m.encode (m.cand s j f l n) = ok y2)
    (hc : m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok (.Ok m.noWrite)) :
    (m.rd s j f l k n).observe = true ∧ ∃ b, m.encR y1 = .ok b ∧ m.encR y2 = .ok b := by
  obtain ⟨st, hst⟩ := spec_ok h h1 h2 hc
  have ha := h.accept s j f l k n y1 y2 h1 h2
  obtain ⟨hs, hl, ho, b, hb, hr, hla, ht⟩ := @accept_ok m.B m.dec _ _ _ _ hst
  obtain ⟨hno, hf, u, hu, hcase⟩ := @tail_ok m.B m.dec _ _ _ _ ht
  rcases hcase with ⟨rfl, hob, rfl⟩ | ⟨rfl, -, -⟩
  · refine ⟨hob, b, hb, ?_⟩
    exact (@RealSpec.SolvencyEncodes.encodesTo_true _ m.dec _ _).1 hu
  · rw [hst] at ha
    obtain ⟨c, -, -, hx⟩ := ha
    rw [hc] at hx
    unfold Model.encThen at hx
    cases hy : m.encode c with
    | ret r =>
      rw [hy, bind_tc_ok] at hx
      cases r with
      | Ok v =>
        dsimp only at hx
        have hq := Result.ok_injective hx
        injection hq with hq
        exact absurd hq.symm (h.distinct c)
      | Err e => cases Result.ok_injective hx
    | vis i k' => rw [hy, bind_tc_vis] at hx; exact absurd hx.symm vis_not_ok
    | div => rw [hy, bind_tc_div] at hx; exact absurd hx.symm div_not_ok

/-- What a commit writes: an answer other than no write is the commit, after its encoding, of an
    account whose solvency revision is the account's plus one, below `2^64`, and whose other
    fields are the candidate's (the observation, the funding candidate's four fields, the live
    liability candidate and the next secure reference written on the account); and the answer is
    not an observation whose candidate encodes to the account's bytes. -/
theorem commit (h : Refines m) {s : m.S} {j : m.J} {f : m.F} {l : m.L} {k : m.K} {n : m.N}
    {y1 y2 : core.result.Result m.B m.E} (h1 : m.encode s = ok y1)
    (h2 : m.encode (m.cand s j f l n) = ok y2) {o : m.O}
    (hc : m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok (.Ok o))
    (hw : o ≠ m.noWrite) :
    ∃ c, m.revision c = (m.rd s j f l k n).revision + 1 ∧
      (m.rd s j f l k n).revision + 1 < 2 ^ 64 ∧ m.rest c = m.rest (m.cand s j f l n) ∧
      m.candidate_accept_joint_observation_secure_vnext s j f l k n = m.encThen c ∧
      ¬ ((m.rd s j f l k n).observe = true ∧
        ∃ b, m.encR y1 = .ok b ∧ m.encR y2 = .ok b) := by
  obtain ⟨st, hst⟩ := spec_ok h h1 h2 hc
  have ha := h.accept s j f l k n y1 y2 h1 h2
  obtain ⟨hs, hl, ho, b, hb, hr, hla, ht⟩ := @accept_ok m.B m.dec _ _ _ _ hst
  obtain ⟨hno, hf, u, hu, hcase⟩ := @tail_ok m.B m.dec _ _ _ _ ht
  rcases hcase with ⟨rfl, -, -⟩ | ⟨rfl, hn, hlt⟩
  · rw [hst] at ha
    exact absurd (Result.ok_injective (ha.symm.trans hc)) (fun e => hw (by cases e; rfl))
  · rw [hst] at ha
    obtain ⟨c, hrev, hrest, hx⟩ := ha
    refine ⟨c, hrev, hlt, hrest, hx, ?_⟩
    rintro ⟨hob, b', hb1, hb2⟩
    rw [hb] at hb1; cases hb1
    have : u = true := by
      have := (@RealSpec.SolvencyEncodes.encodesTo_true _ m.dec (m.encR y2) b).2 hb2
      rw [hu] at this; cases this; rfl
    exact hn ⟨hob, this⟩

/-- No write, both ways: an answer of the function that is not a refusal is no write exactly when
    the commit kind is `Observe` and the encoder writes the candidate to the bytes it writes for
    the account. -/
theorem noWrite_iff (h : Refines m) {s : m.S} {j : m.J} {f : m.F} {l : m.L} {k : m.K} {n : m.N}
    {y1 y2 : core.result.Result m.B m.E} (h1 : m.encode s = ok y1)
    (h2 : m.encode (m.cand s j f l n) = ok y2) {o : m.O}
    (hc : m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok (.Ok o)) :
    o = m.noWrite ↔ ((m.rd s j f l k n).observe = true ∧
      ∃ b, m.encR y1 = .ok b ∧ m.encR y2 = .ok b) := by
  constructor
  · rintro rfl
    exact noWrite h h1 h2 hc
  · intro hq
    by_cases hw : o = m.noWrite
    · exact hw
    · obtain ⟨c, -, -, -, -, hn⟩ := commit h h1 h2 hc hw
      exact absurd hq hn

/-- Mismatched secure references (exactly one of the next and the current set) are refused with
    `InvalidAccountData`. -/
theorem refuses_secure (h : Refines m) {s : m.S} {j : m.J} {f : m.F} {l : m.L} {k : m.K}
    {n : m.N} {y1 y2 : core.result.Result m.B m.E} (h1 : m.encode s = ok y1)
    (h2 : m.encode (m.cand s j f l n) = ok y2)
    (hs : (m.rd s j f l k n).secureNext ≠ (m.rd s j f l k n).secureCur) :
    ∃ e, m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok (.Err e) ∧
      m.code e = INVALID_DATA := by
  have ha := h.accept s j f l k n y1 y2 h1 h2
  rw [@accept_secure m.B m.dec _ _ _ hs] at ha
  exact ha

end Headline.Accept
