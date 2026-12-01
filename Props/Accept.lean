/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.AcceptM

/-!
# Properties of the acceptance `accept`

Properties of the acceptance `accept` (`Spec/AcceptM.lean`): its answer at each step, and what
an answer that is not a refusal requires.

Rust source: `accounting/solvency.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.AcceptM` gives it.
-/

@[expose] public section

namespace RealSpec.AcceptM
open RealSpec.SolvencyCheck
open RealSpec.ValidateLive (Live validateLive)
open RealSpec.SolvencyEncodes (encodesTo)

variable {B : Type} [DecidableEq B] {e1 e2 : Except Nat B} {i : In}

theorem accept_secure (h : i.secureNext ≠ i.secureCur) : accept e1 e2 i = .error INVALID_DATA := by
  unfold accept; rw [if_pos h]

theorem accept_live {c : Nat} (hs : i.secureNext = i.secureCur)
    (h : validateLive e1 i.live i.last = .error c) : accept e1 e2 i = .error c := by
  unfold accept; rw [if_neg (fun h' => h' hs), h]

theorem accept_liab {b : B} {c : Nat} (hs : i.secureNext = i.secureCur)
    (hv : validateLive e1 i.live i.last = .ok b)
    (h : liabilityShape i.base i.entry i.funding i.count i.upper = .error c) :
    accept e1 e2 i = .error c := by
  unfold accept; rw [if_neg (fun h' => h' hs), hv]; dsimp only; rw [h]

theorem accept_obs {b : B} {c : Nat} (hs : i.secureNext = i.secureCur)
    (hv : validateLive e1 i.live i.last = .ok b)
    (hl : liabilityShape i.base i.entry i.funding i.count i.upper = .ok ())
    (h : identityShape i.obs = .error c) : accept e1 e2 i = .error c := by
  unfold accept; rw [if_neg (fun h' => h' hs), hv]; dsimp only; rw [hl]; dsimp only; rw [h]

theorem accept_last {b : B} {c : Nat} (hs : i.secureNext = i.secureCur)
    (hv : validateLive e1 i.live i.last = .ok b)
    (hl : liabilityShape i.base i.entry i.funding i.count i.upper = .ok ())
    (ho : identityShape i.obs = .ok ()) (h : identityShape i.last = .error c) :
    accept e1 e2 i = .error c := by
  unfold accept; rw [if_neg (fun h' => h' hs), hv]; dsimp only; rw [hl]; dsimp only; rw [ho]
  dsimp only; rw [h]

theorem accept_tail {b : B} (hs : i.secureNext = i.secureCur)
    (hv : validateLive e1 i.live i.last = .ok b)
    (hl : liabilityShape i.base i.entry i.funding i.count i.upper = .ok ())
    (ho : identityShape i.obs = .ok ()) (hla : identityShape i.last = .ok ()) :
    accept e1 e2 i = tail e2 b i := by
  unfold accept; rw [if_neg (fun h' => h' hs), hv]; dsimp only; rw [hl]; dsimp only; rw [ho]
  dsimp only; rw [hla]

variable {b : B}

theorem tail_ovf (h : i.f.changed = true ∧ 2 ^ 64 ≤ i.fundingRevision + 1) :
    tail e2 b i = .error OVERFLOW := by
  unfold tail; rw [if_pos h]

theorem tail_sv (h : ¬ (i.f.changed = true ∧ 2 ^ 64 ≤ i.fundingRevision + 1))
    (hf : fundingOk i = false) : tail e2 b i = .error STATE_VERSION := by
  unfold tail; rw [if_neg h, if_pos hf]

theorem tail_enc {c : Nat} (h : ¬ (i.f.changed = true ∧ 2 ^ 64 ≤ i.fundingRevision + 1))
    (hf : fundingOk i = true) (he : encodesTo e2 b = .error c) : tail e2 b i = .error c := by
  unfold tail; rw [if_neg h, if_neg (by rw [hf]; decide), he]

theorem tail_noWrite (h : ¬ (i.f.changed = true ∧ 2 ^ 64 ≤ i.fundingRevision + 1))
    (hf : fundingOk i = true) (he : encodesTo e2 b = .ok true) (ho : i.observe = true) :
    tail e2 b i = .ok .noWrite := by
  unfold tail; rw [if_neg h, if_neg (by rw [hf]; decide), he]; dsimp only
  rw [if_pos ⟨ho, rfl⟩]

theorem tail_ovf2 {u : Bool} (h : ¬ (i.f.changed = true ∧ 2 ^ 64 ≤ i.fundingRevision + 1))
    (hf : fundingOk i = true) (he : encodesTo e2 b = .ok u) (hn : ¬ (i.observe = true ∧ u = true))
    (hr : 2 ^ 64 ≤ i.revision + 1) : tail e2 b i = .error OVERFLOW := by
  unfold tail; rw [if_neg h, if_neg (by rw [hf]; decide), he]; dsimp only
  rw [if_neg hn, if_pos hr]

theorem tail_commit {u : Bool} (h : ¬ (i.f.changed = true ∧ 2 ^ 64 ≤ i.fundingRevision + 1))
    (hf : fundingOk i = true) (he : encodesTo e2 b = .ok u) (hn : ¬ (i.observe = true ∧ u = true))
    (hr : ¬ 2 ^ 64 ≤ i.revision + 1) : tail e2 b i = .ok (.commit (i.revision + 1)) := by
  unfold tail; rw [if_neg h, if_neg (by rw [hf]; decide), he]; dsimp only
  rw [if_neg hn, if_neg hr]

/-- An answer of `tail` that is not a refusal: no funding overflow, the funding tests pass, the
    encoder answers on the candidate, and the answer is no write for an observation whose
    candidate encodes to the bytes given, otherwise the solvency revision plus one, below
    `2^64`. -/
theorem tail_ok {st : Step} (h : tail e2 b i = .ok st) :
    ¬ (i.f.changed = true ∧ 2 ^ 64 ≤ i.fundingRevision + 1) ∧ fundingOk i = true ∧
      ∃ u, encodesTo e2 b = .ok u ∧
        ((st = .noWrite ∧ i.observe = true ∧ u = true) ∨
          (st = .commit (i.revision + 1) ∧ ¬ (i.observe = true ∧ u = true) ∧
            i.revision + 1 < 2 ^ 64)) := by
  unfold tail at h
  by_cases h1 : i.f.changed = true ∧ 2 ^ 64 ≤ i.fundingRevision + 1
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  cases hf : fundingOk i
  · rw [if_pos hf] at h; cases h
  rw [if_neg (by rw [hf]; decide)] at h
  cases he : encodesTo e2 b with
  | error c => rw [he] at h; cases h
  | ok u =>
    rw [he] at h; dsimp only at h
    refine ⟨h1, rfl, u, rfl, ?_⟩
    by_cases hn : i.observe = true ∧ u = true
    · rw [if_pos hn] at h; cases h; exact .inl ⟨rfl, hn⟩
    · rw [if_neg hn] at h
      by_cases hr : 2 ^ 64 ≤ i.revision + 1
      · rw [if_pos hr] at h; cases h
      · rw [if_neg hr] at h; cases h; exact .inr ⟨rfl, hn, by omega⟩

/-- An answer of `accept` that is not a refusal: the secure references are both set or both
    unset; the account was encoded, is ready and its last joint observation has the identity
    shape; the live liability candidate has its shape; the observation has the identity shape;
    and the answer is `tail` on the account's bytes. -/
theorem accept_ok {st : Step} (h : accept e1 e2 i = .ok st) :
    i.secureNext = i.secureCur ∧ liabilityShape i.base i.entry i.funding i.count i.upper = .ok () ∧
      i.obs.identity ∧ ∃ b, e1 = .ok b ∧ i.live.ready ∧ i.last.identity ∧ tail e2 b i = .ok st := by
  unfold accept at h
  by_cases hs : i.secureNext ≠ i.secureCur
  · rw [if_pos hs] at h; cases h
  rw [if_neg hs] at h
  have hs' : i.secureNext = i.secureCur := Decidable.byContradiction hs
  cases hv : validateLive e1 i.live i.last with
  | error c => rw [hv] at h; cases h
  | ok b =>
    rw [hv] at h; dsimp only at h
    obtain ⟨he1, hr, hid⟩ := RealSpec.ValidateLive.validateLive_ok hv
    cases hl : liabilityShape i.base i.entry i.funding i.count i.upper with
    | error c => rw [hl] at h; cases h
    | ok u =>
      rw [hl] at h; dsimp only at h
      cases ho : identityShape i.obs with
      | error c => rw [ho] at h; cases h
      | ok u2 =>
        rw [ho] at h; dsimp only at h
        cases hla : identityShape i.last with
        | error c => rw [hla] at h; cases h
        | ok u3 =>
          rw [hla] at h; dsimp only at h
          have hoid : i.obs.identity := by
            unfold identityShape at ho; split at ho
            · assumption
            · cases ho
          exact ⟨hs', rfl, hoid, b, he1, hr, hid, h⟩

end RealSpec.AcceptM
