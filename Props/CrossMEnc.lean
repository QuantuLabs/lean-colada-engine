/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Props.CrossM
public import Spec.CrossMEnc

/-!
# Properties of the status rule of `Spec/CrossMEnc.lean` against the eight cross moves

Properties of the status rule of `Spec/CrossMEnc.lean` against the eight cross moves
(`Spec.CrossM`): an allocation that a funding, a reservation, a cancellation or a sweep
writes passes the rule, whatever the allocation before; a consumption, a decrease and a pending
return write an allocation that passes it when the allocation before passed it. Pure
natural-number facts.

Rust source: `cross.rs` and `state/cross.rs` under `programs/engine/src` at commit d8a4d29f, as
`Spec.CrossMEnc` gives it.

Proven on the specification only; `Headline.CrossMEnc` states them on the extracted functions.
-/

@[expose] public section

namespace Spec.CrossMEnc
open Spec.CrossM

theorem write_snd {nb b' : Bucket} {na a' : Alloc}
    (h : (Step.write (nb, na) : Step (Bucket × Alloc)) = .write (b', a')) : na = a' :=
  congrArg Prod.snd (Step.write.inj h)

/-- The status rule of a `Ready` allocation. -/
theorem statusOk_ready {a : Alloc} (hs : a.status = .ready) :
    statusOk a = true ↔ a.funded = 0 ∧ a.required = 0 ∧ a.returnable = 0 := by
  simp only [statusOk, hs, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- The status rule of an `Active` allocation. -/
theorem statusOk_active {a : Alloc} (hs : a.status = .active) :
    statusOk a = true ↔ a.funded ≠ 0 ∧ a.required ≠ 0 ∧ a.returnable = 0 := by
  simp only [statusOk, hs, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, and_assoc]

/-- The status rule of a `PendingReturn` allocation. -/
theorem statusOk_pending {a : Alloc} (hs : a.status = .pendingReturn) :
    statusOk a = true ↔ a.funded ≠ 0 := by
  simp only [statusOk, hs, bne_iff_ne, ne_eq]

/-- The status rule of a `Swept` allocation. -/
theorem statusOk_swept {a : Alloc} (hs : a.status = .swept) :
    statusOk a = true ↔ a.funded = 0 ∧ a.required = 0 ∧ a.returnable = 0 := by
  simp only [statusOk, hs, Bool.and_eq_true, beq_iff_eq, and_assoc]

/-- The status rule of a `Reserved` allocation. -/
theorem statusOk_reserved {a : Alloc} (hs : a.status = .reserved) :
    statusOk a = true ↔
      a.funded ≠ 0 ∧ a.required ≠ 0 ∧ a.required ≤ a.funded ∧ a.returnable = 0 := by
  simp only [statusOk, hs, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, decide_eq_true_eq,
    and_assoc]

/-- An allocation a funding writes passes the rule: `Active`, a basis and a margin other than 0,
    nothing returnable. -/
theorem fund_status {b : Bucket} {a : Alloc} {eb ea f q : Nat} {inc : Bool} {nb : Bucket}
    {na : Alloc} (h : fund b a eb ea f q inc = .ok (.write (nb, na))) : statusOk na = true := by
  obtain ⟨_, _, _, hf, hq, _, _, _, _, _, _, _, hst⟩ := fund_ok h
  rw [write_snd hst, statusOk_active rfl]
  refine ⟨?_, ?_, rfl⟩ <;> dsimp only <;> omega

/-- An allocation a reservation writes passes the rule: `Reserved`, a basis and a margin other
    than 0, the margin at most the basis, nothing returnable. -/
theorem reserve_status {b : Bucket} {a : Alloc} {eb ea f q : Nat} {nb : Bucket} {na : Alloc}
    (h : reserve b a eb ea f q = .ok (.write (nb, na))) : statusOk na = true := by
  obtain ⟨_, _, _, hf, hq, hqf, _, _, _, _, hst⟩ := reserve_ok h
  rw [write_snd hst, statusOk_reserved rfl]
  exact ⟨hf, hq, hqf, rfl⟩

/-- An allocation a cancellation writes passes the rule: `Ready` and empty. -/
theorem cancel_status {b : Bucket} {a : Alloc} {eb ea : Nat} {nb : Bucket} {na : Alloc}
    (h : cancel b a eb ea = .ok (.write (nb, na))) : statusOk na = true := by
  obtain ⟨_, _, _, _, _, _, _, hst⟩ := cancel_ok h
  rw [write_snd hst, statusOk_ready rfl]
  exact ⟨rfl, rfl, rfl⟩

/-- An allocation a sweep writes passes the rule: `Swept` and empty. -/
theorem sweep_status {b : Bucket} {a : Alloc} {eb ea : Nat} {nb : Bucket} {na : Alloc}
    (h : sweep b a eb ea = .ok (.write (nb, na))) : statusOk na = true := by
  rcases sweep_ok h with ⟨_, hst⟩ | ⟨_, _, _, _, _, _, _, hst⟩
  · cases hst
  · rw [write_snd hst, statusOk_swept rfl]
    exact ⟨rfl, rfl, rfl⟩

/-- A consumption of a `Reserved` allocation that passed the rule writes an `Active` allocation
    that passes it (the returnable atoms, kept, are 0). -/
theorem consume_status {b : Bucket} {a : Alloc} {eb ea f q : Nat} {nb : Bucket} {na : Alloc}
    (ha : statusOk a = true) (h : consume b a eb ea f q = .ok (.write (nb, na))) :
    statusOk na = true := by
  obtain ⟨_, _, hs, hf, hq, _, _, _, hd⟩ := consume_ok h
  obtain ⟨_, _, _, hr⟩ := (statusOk_reserved hs).1 ha
  have hna : na = consumed a f q := by
    rcases hd with ⟨_, hst⟩ | ⟨_, _, _, _, _, hst⟩ <;> exact write_snd hst
  rw [hna, statusOk_active rfl]
  exact ⟨hf, hq, hr⟩

/-- A decrease of an `Active` allocation that passed the rule writes one that passes it. -/
theorem decrease_status {a : Alloc} {er q : Nat} {na : Alloc} (ha : statusOk a = true)
    (h : decrease a er q = .ok (.write na)) : statusOk na = true := by
  obtain ⟨_, hs, hq, _, _, hst⟩ := decrease_ok h
  obtain ⟨hf, _, hr⟩ := (statusOk_active hs).1 ha
  rw [Step.write.inj hst]
  exact (statusOk_active (a := { a with required := q, revision := a.revision + 1 }) hs).2
    ⟨hf, hq, hr⟩

/-- A pending return that writes (an `Active` allocation that passed the rule made
    `PendingReturn`) writes an allocation that passes it. -/
theorem pendingReturn_status {a : Alloc} {er r : Nat} {na : Alloc} (ha : statusOk a = true)
    (h : pendingReturn a er r = .ok (.write na)) : statusOk na = true := by
  obtain ⟨_, ⟨hs, _, hst⟩ | ⟨_, _, hst⟩ | ⟨_, _, hst⟩⟩ := pendingReturn_ok h
  · obtain ⟨hf, _, _⟩ := (statusOk_active hs).1 ha
    rw [Step.write.inj hst, statusOk_pending rfl]
    exact hf
  · cases hst
  · cases hst

end Spec.CrossMEnc
