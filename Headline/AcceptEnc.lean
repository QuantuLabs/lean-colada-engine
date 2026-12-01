/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.AcceptEnc
public import Headline.Accept

/-!
# Headline theorems on `candidate_accept_joint_observation_secure_vnext` and its encoder

Headline theorems on `candidate_accept_joint_observation_secure_vnext` with the solvency encoder
it calls (`Interface.AcceptEnc`): the acceptance returns on every input, refuses with
`InvalidAccountData` an account the encoder refuses, writes nothing exactly for an observation
whose candidate the encoder writes to the account's bytes, and commits only an account the
encoder accepts; the statements of `Headline/Accept.lean` that assumed that the encoder returns
hold with no hypothesis on the encoder's answer.

Rust source: `accounting/solvency.rs` and `state/accounts.rs` under `programs/engine/src` at commit
d8a4d29f, as `Interface.AcceptEnc` gives it.

The theorems take the `Refines` statements of `Interface.AcceptEnc` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.AcceptEnc
open Interface.AcceptEnc RealSpec.AcceptM RealSpec.SolvencyCheck
open RealSpec.SolvencyEncodes (encodesTo encodesTo_error)

variable {m : Model}

/-- On an account the encoder accepts, its answer is the bytes `img`. -/
theorem encA_valid {s : m.S} (hv : m.valid s = true) : m.encA s = .ok (m.img s) := by
  simp [Model.encA, hv]

/-- An account on which the encoder's answer is bytes is one the encoder accepts. -/
theorem valid_of_encA {s : m.S} {b : m.B} (hb : m.encA s = .ok b) : m.valid s = true := by
  cases hv : m.valid s
  · simp [Model.encA, hv] at hb
  · rfl

/-- The encoder returns on every account, and its answer, read as `Interface.Accept` reads it, is
    `encA`. -/
theorem encode_encA (h : Refines m) (s : m.S) :
    ∃ y, m.encode s = ok y ∧ m.toModel.encR y = m.encA s := by
  cases hv : m.valid s
  · obtain ⟨e, he, hc⟩ := h.encode_err s hv
    refine ⟨_, he, ?_⟩
    show Except.error (m.code e) = m.encA s
    rw [hc]
    simp [Model.encA, hv]
  · refine ⟨_, h.encode_ok s hv, ?_⟩
    show Except.ok (m.img s) = m.encA s
    simp [Model.encA, hv]

/-- The encoder returns on every account. -/
theorem encode_total (h : Refines m) (s : m.S) : ∃ y, m.encode s = ok y := by
  obtain ⟨y, hy, -⟩ := encode_encA h s
  exact ⟨y, hy⟩

/-- A commit after its encoding is returned when the encoder accepts the account, and refused with
    `InvalidAccountData` otherwise. -/
theorem encThen_valid (h : Refines m) (c : m.S) :
    (m.valid c = true ∧ m.encThen c = ok (.Ok (m.commit c))) ∨
      (m.valid c = false ∧ ∃ e, m.encThen c = ok (.Err e) ∧ m.code e = INVALID_DATA) := by
  cases hv : m.valid c
  · obtain ⟨e, he, hc⟩ := h.encode_err c hv
    refine Or.inr ⟨rfl, e, ?_, hc⟩
    unfold Interface.Accept.Model.encThen
    rw [he, bind_tc_ok]
  · refine Or.inl ⟨rfl, ?_⟩
    unfold Interface.Accept.Model.encThen
    rw [h.encode_ok c hv, bind_tc_ok]

/-- On every input, the acceptance returns (it never panics) and answers as `Model.spec`, with the
    commit's encoding resolved as `Model.Final` says: `accept` of `Spec/AcceptM.lean` on the
    encoder's answers for the account and for the candidate (its bytes when it accepts them,
    `InvalidAccountData` otherwise); a commit returned when the encoder accepts it and refused with
    `InvalidAccountData` otherwise. -/
theorem answer (h : Refines m) (s : m.S) (j : m.J) (f : m.F) (l : m.L) (k : m.K) (n : m.N) :
    m.Final (m.cand s j f l n) (m.candidate_accept_joint_observation_secure_vnext s j f l k n)
      (m.spec s j f l k n) := by
  obtain ⟨y1, h1, e1⟩ := encode_encA h s
  obtain ⟨y2, h2, e2⟩ := encode_encA h (m.cand s j f l n)
  have ha := h.base.accept s j f l k n y1 y2 h1 h2
  rw [e1, e2] at ha
  unfold Model.spec
  cases hs : @accept m.B m.dec (m.encA s) (m.encA (m.cand s j f l n)) (m.rd s j f l k n) with
  | error c =>
    rw [hs] at ha
    exact ha
  | ok st =>
    rw [hs] at ha
    cases st with
    | noWrite => exact ha
    | commit r =>
      obtain ⟨c, hr, hrest, hx⟩ := ha
      refine ⟨c, hr, hrest, ?_⟩
      rw [hx]
      exact encThen_valid h c

/-- The acceptance returns on every input. -/
theorem returns (h : Refines m) (s : m.S) (j : m.J) (f : m.F) (l : m.L) (k : m.K) (n : m.N) :
    ∃ r, m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok r := by
  have ha := answer h s j f l k n
  cases hs : m.spec s j f l k n with
  | error c =>
    rw [hs] at ha
    obtain ⟨e, he, -⟩ := ha
    exact ⟨_, he⟩
  | ok st =>
    rw [hs] at ha
    cases st with
    | noWrite => exact ⟨_, ha⟩
    | commit r =>
      obtain ⟨c, -, -, ⟨-, hx⟩ | ⟨-, e, hx, -⟩⟩ := ha
      · exact ⟨_, hx⟩
      · exact ⟨_, hx⟩

/-- An account the encoder refuses (one `validate_intrinsic` refuses, or whose last joint
    observation `validate_common` refuses) is refused with `InvalidAccountData`, whatever the
    observation, the funding candidate, the live liability candidate, the commit kind and the next
    secure reference. -/
theorem invalid_refused (h : Refines m) {s : m.S} (hv : m.valid s = false) (j : m.J) (f : m.F)
    (l : m.L) (k : m.K) (n : m.N) :
    ∃ e, m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok (.Err e) ∧
      m.code e = INVALID_DATA := by
  have ha := answer h s j f l k n
  have he : m.encA s = .error INVALID_DATA := by simp [Model.encA, hv]
  have hs : m.spec s j f l k n = .error INVALID_DATA := by
    unfold Model.spec
    rw [he]
    by_cases hq : (m.rd s j f l k n).secureNext = (m.rd s j f l k n).secureCur
    · exact @accept_live m.B m.dec _ _ _ _ hq rfl
    · exact @accept_secure m.B m.dec _ _ _ hq
  rw [hs] at ha
  exact ha

/-- An answer of the acceptance that is not a refusal comes from an account the encoder accepts
    and a candidate the encoder accepts. -/
theorem ok_valid (h : Refines m) {s : m.S} {j : m.J} {f : m.F} {l : m.L} {k : m.K} {n : m.N}
    {o : m.O} (hc : m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok (.Ok o)) :
    m.valid s = true ∧ m.valid (m.cand s j f l n) = true := by
  obtain ⟨y1, h1, e1⟩ := encode_encA h s
  obtain ⟨y2, h2, e2⟩ := encode_encA h (m.cand s j f l n)
  obtain ⟨st, hst⟩ := Headline.Accept.spec_ok h.base h1 h2 hc
  rw [e1, e2] at hst
  obtain ⟨-, -, -, b, hb, -, -, ht⟩ := @accept_ok m.B m.dec _ _ _ _ hst
  obtain ⟨-, -, u, hu, -⟩ := @tail_ok m.B m.dec _ _ _ _ ht
  refine ⟨valid_of_encA hb, ?_⟩
  cases hq : m.encA (m.cand s j f l n) with
  | error c =>
    rw [hq, @encodesTo_error m.B m.dec _ c] at hu
    cases hu
  | ok v => exact valid_of_encA hq

/-- No write, both ways: an answer of the acceptance that is not a refusal is no write exactly when
    the commit kind is `Observe` and the encoder writes the candidate to the bytes it writes for the
    account. -/
theorem noWrite_iff (h : Refines m) {s : m.S} {j : m.J} {f : m.F} {l : m.L} {k : m.K} {n : m.N}
    {o : m.O} (hc : m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok (.Ok o)) :
    o = m.noWrite ↔
      ((m.rd s j f l k n).observe = true ∧ m.img (m.cand s j f l n) = m.img s) := by
  obtain ⟨y1, h1, e1⟩ := encode_encA h s
  obtain ⟨y2, h2, e2⟩ := encode_encA h (m.cand s j f l n)
  obtain ⟨hs, hcv⟩ := ok_valid h hc
  refine (Headline.Accept.noWrite_iff h.base h1 h2 hc).trans ?_
  rw [e1, e2, encA_valid hs, encA_valid hcv]
  constructor
  · rintro ⟨hob, b, hb1, hb2⟩
    injection hb1 with hb1
    injection hb2 with hb2
    exact ⟨hob, hb2.trans hb1.symm⟩
  · rintro ⟨hob, he⟩
    exact ⟨hob, m.img s, rfl, by rw [he]⟩

/-- What a commit writes: an answer other than no write is the commit of an account the encoder
    accepts, whose solvency revision is the account's plus one, below `2^64`, and whose other fields
    are the candidate's (the observation, the funding candidate's four fields, the live liability
    candidate and the next secure reference written on the account); and the answer is not an
    observation whose candidate the encoder writes to the account's bytes. -/
theorem commit (h : Refines m) {s : m.S} {j : m.J} {f : m.F} {l : m.L} {k : m.K} {n : m.N}
    {o : m.O} (hc : m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok (.Ok o))
    (hw : o ≠ m.noWrite) :
    ∃ c, o = m.commit c ∧ m.valid c = true ∧
      m.revision c = (m.rd s j f l k n).revision + 1 ∧ (m.rd s j f l k n).revision + 1 < 2 ^ 64 ∧
      m.rest c = m.rest (m.cand s j f l n) ∧
      ¬ ((m.rd s j f l k n).observe = true ∧ m.img (m.cand s j f l n) = m.img s) := by
  obtain ⟨y1, h1, -⟩ := encode_encA h s
  obtain ⟨y2, h2, -⟩ := encode_encA h (m.cand s j f l n)
  obtain ⟨c, hrev, hlt, hrest, hx, -⟩ := Headline.Accept.commit h.base h1 h2 hc hw
  have hco : m.encThen c = ok (.Ok o) := hx.symm.trans hc
  rcases encThen_valid h c with ⟨hv, he⟩ | ⟨-, e, he, -⟩
  · rw [he] at hco
    have hq := Result.ok_injective hco
    injection hq with hq
    exact ⟨c, hq.symm, hv, hrev, hlt, hrest, fun hn => hw ((noWrite_iff h hc).2 hn)⟩
  · rw [he] at hco
    cases Result.ok_injective hco

/-- Mismatched secure references (exactly one of the next and the current set) are refused with
    `InvalidAccountData`. -/
theorem refuses_secure (h : Refines m) {s : m.S} {j : m.J} {f : m.F} {l : m.L} {k : m.K}
    {n : m.N} (hs : (m.rd s j f l k n).secureNext ≠ (m.rd s j f l k n).secureCur) :
    ∃ e, m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok (.Err e) ∧
      m.code e = INVALID_DATA := by
  obtain ⟨y1, h1, -⟩ := encode_encA h s
  obtain ⟨y2, h2, -⟩ := encode_encA h (m.cand s j f l n)
  exact Headline.Accept.refuses_secure h.base h1 h2 hs

/-- What an answer that is not a refusal requires: the next and the current secure references are
    both set or both unset; the encoder accepts the account and the candidate; the account is live,
    inactive, not frozen, with its four keys set, and its last joint observation has the identity
    shape; the live liability candidate has its shape; the observation has the identity shape; the
    funding revision did not overflow; and the funding candidate passes its tests. -/
theorem requires (h : Refines m) {s : m.S} {j : m.J} {f : m.F} {l : m.L} {k : m.K} {n : m.N}
    {o : m.O} (hc : m.candidate_accept_joint_observation_secure_vnext s j f l k n = ok (.Ok o)) :
    (m.rd s j f l k n).secureNext = (m.rd s j f l k n).secureCur ∧
      m.valid s = true ∧ m.valid (m.cand s j f l n) = true ∧ (m.rd s j f l k n).live.ready ∧
      (m.rd s j f l k n).last.identity ∧
      liabilityShape (m.rd s j f l k n).base (m.rd s j f l k n).entry
        (m.rd s j f l k n).funding (m.rd s j f l k n).count (m.rd s j f l k n).upper = .ok () ∧
      (m.rd s j f l k n).obs.identity ∧
      ¬ ((m.rd s j f l k n).f.changed = true ∧ 2 ^ 64 ≤ (m.rd s j f l k n).fundingRevision + 1) ∧
      fundingOk (m.rd s j f l k n) = true := by
  obtain ⟨y1, h1, -⟩ := encode_encA h s
  obtain ⟨y2, h2, -⟩ := encode_encA h (m.cand s j f l n)
  obtain ⟨hs, -, hr, hla, hl, ho, hno, hf⟩ := Headline.Accept.requires h.base h1 h2 hc
  obtain ⟨hv1, hv2⟩ := ok_valid h hc
  exact ⟨hs, hv1, hv2, hr, hla, hl, ho, hno, hf⟩

end Headline.AcceptEnc
