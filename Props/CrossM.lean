/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.CrossM

/-!
# Properties of the hand specification of the eight cross collateral moves

Properties of the hand specification of the eight cross collateral moves (`Spec.CrossM`):
for each move, what an answer that is not a refusal requires and what it answers; for the
principal move and the sweep, the converse. Pure natural-number facts; they carry over to the
extracted Rust through `Interface.CrossM.Refines`.

Rust source: `cross.rs` under `programs/engine/src` at commit d8a4d29f, as `Spec.CrossM` gives it.

Proven on the specification only; `Headline.CrossM` states them on the extracted functions.
-/

@[expose] public section

namespace Spec.CrossM

theorem not_ne_or {α β : Type} {x y : α} {z t : β} (h1 : x = y) (h2 : z = t) :
    ¬ (x ≠ y ∨ z ≠ t) :=
  fun hc => hc.elim (· h1) (· h2)

theorem not_lt_or {x y z t : Nat} (h1 : x ≤ y) (h2 : z ≤ t) : ¬ (y < x ∨ t < z) :=
  fun hc => hc.elim (Nat.not_lt.2 h1) (Nat.not_lt.2 h2)

theorem not_lt_or3 {x y z t u v : Nat} (h1 : x ≤ y) (h2 : z ≤ t) (h3 : u ≤ v) :
    ¬ (y < x ∨ t < z ∨ v < u) :=
  fun hc => hc.elim (Nat.not_lt.2 h1) (not_lt_or h2 h3)

theorem not_shape {A : Prop} {f q : Nat} (hA : A) (hf : f ≠ 0) (hq : q ≠ 0) (hqf : q ≤ f) :
    ¬ (¬ A ∨ f = 0 ∨ q = 0 ∨ f < q) :=
  fun hc => hc.elim (· hA) fun hc => hc.elim hf fun hc => hc.elim hq (Nat.not_lt.2 hqf)

/-- An answer of `principal` that is not a refusal: the amount is not 0, the expected sequence
    and revision are the stored ones, a withdrawal is at most the free atoms, a deposit keeps
    them at most `u64::MAX`, the sequence and the revision are below `u64::MAX`; and the answer
    writes the free atoms down (withdrawal) or up (deposit) by the amount, the sequence and the
    revision up by 1. -/
theorem principal_ok {b : Bucket} {amount s r : Nat} {w : Bool} {st : Step Bucket}
    (h : principal b amount s r w = .ok st) :
    amount ≠ 0 ∧ b.sequence = s ∧ b.revision = r ∧ (w = true → amount ≤ b.free) ∧
      (w = false → b.free + amount ≤ U64_MAX) ∧ b.sequence + 1 ≤ U64_MAX ∧
      b.revision + 1 ≤ U64_MAX ∧
      st = .write { b with free := if w then b.free - amount else b.free + amount,
                           sequence := b.sequence + 1, revision := b.revision + 1 } := by
  unfold principal at h
  by_cases h0 : amount = 0
  · rw [ite_eq_left h0] at h; cases h
  rw [ite_eq_right h0] at h
  by_cases h1 : b.sequence ≠ s ∨ b.revision ≠ r
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : w = true ∧ b.free < amount
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : w = false ∧ U64_MAX < b.free + amount
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h4 : U64_MAX < b.sequence + 1 ∨ U64_MAX < b.revision + 1
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  cases h
  exact ⟨h0, Decidable.byContradiction fun hc => h1 (.inl hc),
    Decidable.byContradiction fun hc => h1 (.inr hc),
    fun hw => Nat.not_lt.1 fun hc => h2 ⟨hw, hc⟩, fun hw => Nat.not_lt.1 fun hc => h3 ⟨hw, hc⟩,
    Nat.not_lt.1 fun hc => h4 (.inl hc), Nat.not_lt.1 fun hc => h4 (.inr hc), rfl⟩

/-- The converse of `principal_ok`: under its conditions `principal` writes the bucket it
    describes. -/
theorem principal_write {b : Bucket} {amount s r : Nat} {w : Bool} (h0 : amount ≠ 0)
    (h1 : b.sequence = s) (h2 : b.revision = r) (h3 : w = true → amount ≤ b.free)
    (h4 : w = false → b.free + amount ≤ U64_MAX) (h5 : b.sequence + 1 ≤ U64_MAX)
    (h6 : b.revision + 1 ≤ U64_MAX) :
    principal b amount s r w =
      .ok (.write { b with free := if w then b.free - amount else b.free + amount,
                           sequence := b.sequence + 1, revision := b.revision + 1 }) := by
  unfold principal
  rw [ite_eq_right h0, ite_eq_right (not_ne_or h1 h2),
    ite_eq_right (show ¬ (w = true ∧ b.free < amount) from fun hc => Nat.not_lt.2 (h3 hc.1) hc.2),
    ite_eq_right (show ¬ (w = false ∧ U64_MAX < b.free + amount) from
      fun hc => Nat.not_lt.2 (h4 hc.1) hc.2),
    ite_eq_right (not_lt_or h5 h6)]

/-- An answer of `fund` that is not a refusal: the expected revisions are the stored ones, the
    allocation is one the funding accepts, the basis and the margin are not 0, the margin is at
    most the basis and the basis at most the free atoms, no sum passes `u64::MAX`; and the answer
    writes the bucket and the allocation that `fund` describes. -/
theorem fund_ok {b : Bucket} {a : Alloc} {eb ea f q : Nat} {inc : Bool}
    {st : Step (Bucket × Alloc)} (h : fund b a eb ea f q inc = .ok st) :
    b.revision = eb ∧ a.revision = ea ∧ FundAccepts a inc ∧ f ≠ 0 ∧ q ≠ 0 ∧ q ≤ f ∧
      f ≤ b.free ∧ b.deployed + f ≤ U64_MAX ∧ b.revision + 1 ≤ U64_MAX ∧
      (if inc then a.funded else 0) + f ≤ U64_MAX ∧
      (if inc then a.required else 0) + q ≤ U64_MAX ∧ a.revision + 1 ≤ U64_MAX ∧
      st = .write ({ b with free := b.free - f, deployed := b.deployed + f,
                            revision := b.revision + 1 },
                   { status := .active, funded := (if inc then a.funded else 0) + f,
                     required := (if inc then a.required else 0) + q, returnable := 0,
                     revision := a.revision + 1 }) := by
  unfold fund at h
  by_cases h1 : b.revision ≠ eb ∨ a.revision ≠ ea
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : ¬ FundAccepts a inc ∨ f = 0 ∨ q = 0 ∨ f < q
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : b.free < f
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h4 : U64_MAX < b.deployed + f ∨ U64_MAX < b.revision + 1 ∨
      U64_MAX < (if inc then a.funded else 0) + f ∨
      U64_MAX < (if inc then a.required else 0) + q ∨ U64_MAX < a.revision + 1
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  cases h
  exact ⟨Decidable.byContradiction fun hc => h1 (.inl hc),
    Decidable.byContradiction fun hc => h1 (.inr hc),
    Decidable.byContradiction fun hc => h2 (.inl hc), fun hc => h2 (.inr (.inl hc)),
    fun hc => h2 (.inr (.inr (.inl hc))), Nat.not_lt.1 fun hc => h2 (.inr (.inr (.inr hc))),
    Nat.not_lt.1 h3, Nat.not_lt.1 fun hc => h4 (.inl hc),
    Nat.not_lt.1 fun hc => h4 (.inr (.inl hc)), Nat.not_lt.1 fun hc => h4 (.inr (.inr (.inl hc))),
    Nat.not_lt.1 fun hc => h4 (.inr (.inr (.inr (.inl hc)))),
    Nat.not_lt.1 fun hc => h4 (.inr (.inr (.inr (.inr hc)))), rfl⟩

/-- An answer of `reserve` that is not a refusal: the expected revisions are the stored ones, the
    allocation is reusable, the basis and the margin are not 0, the margin is at most the basis
    and the basis at most the free atoms, no sum passes `u64::MAX`; and the answer writes the
    bucket and the allocation that `reserve` describes. -/
theorem reserve_ok {b : Bucket} {a : Alloc} {eb ea f q : Nat} {st : Step (Bucket × Alloc)}
    (h : reserve b a eb ea f q = .ok st) :
    b.revision = eb ∧ a.revision = ea ∧ Reusable a ∧ f ≠ 0 ∧ q ≠ 0 ∧ q ≤ f ∧ f ≤ b.free ∧
      b.deployed + f ≤ U64_MAX ∧ b.revision + 1 ≤ U64_MAX ∧ a.revision + 1 ≤ U64_MAX ∧
      st = .write ({ b with free := b.free - f, deployed := b.deployed + f,
                            revision := b.revision + 1 },
                   { status := .reserved, funded := f, required := q, returnable := 0,
                     revision := a.revision + 1 }) := by
  unfold reserve at h
  by_cases h1 : b.revision ≠ eb ∨ a.revision ≠ ea
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : ¬ Reusable a ∨ f = 0 ∨ q = 0 ∨ f < q
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : b.free < f
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h4 : U64_MAX < b.deployed + f ∨ U64_MAX < b.revision + 1 ∨ U64_MAX < a.revision + 1
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  cases h
  exact ⟨Decidable.byContradiction fun hc => h1 (.inl hc),
    Decidable.byContradiction fun hc => h1 (.inr hc),
    Decidable.byContradiction fun hc => h2 (.inl hc), fun hc => h2 (.inr (.inl hc)),
    fun hc => h2 (.inr (.inr (.inl hc))), Nat.not_lt.1 fun hc => h2 (.inr (.inr (.inr hc))),
    Nat.not_lt.1 h3, Nat.not_lt.1 fun hc => h4 (.inl hc),
    Nat.not_lt.1 fun hc => h4 (.inr (.inl hc)), Nat.not_lt.1 fun hc => h4 (.inr (.inr hc)), rfl⟩

/-- An answer of `cancel` that is not a refusal: the expected revisions are the stored ones, the
    allocation is `Reserved`, its basis is at most the deployed basis, no sum passes `u64::MAX`;
    and the answer writes the bucket and the allocation that `cancel` describes. -/
theorem cancel_ok {b : Bucket} {a : Alloc} {eb ea : Nat} {st : Step (Bucket × Alloc)}
    (h : cancel b a eb ea = .ok st) :
    b.revision = eb ∧ a.revision = ea ∧ a.status = .reserved ∧ b.free + a.funded ≤ U64_MAX ∧
      a.funded ≤ b.deployed ∧ b.revision + 1 ≤ U64_MAX ∧ a.revision + 1 ≤ U64_MAX ∧
      st = .write ({ b with free := b.free + a.funded, deployed := b.deployed - a.funded,
                            revision := b.revision + 1 },
                   { status := .ready, funded := 0, required := 0, returnable := 0,
                     revision := a.revision + 1 }) := by
  unfold cancel at h
  by_cases h1 : b.revision ≠ eb ∨ a.revision ≠ ea
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : a.status ≠ .reserved
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : U64_MAX < b.free + a.funded
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h4 : b.deployed < a.funded
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  by_cases h5 : U64_MAX < b.revision + 1 ∨ U64_MAX < a.revision + 1
  · rw [ite_eq_left h5] at h; cases h
  rw [ite_eq_right h5] at h
  cases h
  exact ⟨Decidable.byContradiction fun hc => h1 (.inl hc),
    Decidable.byContradiction fun hc => h1 (.inr hc), Decidable.byContradiction h2,
    Nat.not_lt.1 h3, Nat.not_lt.1 h4, Nat.not_lt.1 fun hc => h5 (.inl hc),
    Nat.not_lt.1 fun hc => h5 (.inr hc), rfl⟩

/-- An answer of `consume` that is not a refusal: the expected revisions are the stored ones, the
    allocation is `Reserved` with a basis at most the deployed basis, the new basis and margin
    are not 0 and the margin is at most the basis; the allocation becomes `consumed a f q`; the
    bucket is kept when the new basis is the reserved one, and otherwise holds the reserved basis
    back in the free atoms and the new basis out of them (at most the free atoms plus the
    reserved basis), with its revision up by 1. -/
theorem consume_ok {b : Bucket} {a : Alloc} {eb ea f q : Nat} {st : Step (Bucket × Alloc)}
    (h : consume b a eb ea f q = .ok st) :
    b.revision = eb ∧ a.revision = ea ∧ a.status = .reserved ∧ f ≠ 0 ∧ q ≠ 0 ∧ q ≤ f ∧
      a.funded ≤ b.deployed ∧ a.revision + 1 ≤ U64_MAX ∧
      ((f = a.funded ∧ st = .write (b, consumed a f q)) ∨
        (f ≠ a.funded ∧ b.free + a.funded ≤ U64_MAX ∧ f ≤ b.free + a.funded ∧
          b.deployed - a.funded + f ≤ U64_MAX ∧ b.revision + 1 ≤ U64_MAX ∧
          st = .write ({ b with free := b.free + a.funded - f,
                                deployed := b.deployed - a.funded + f,
                                revision := b.revision + 1 }, consumed a f q))) := by
  unfold consume at h
  by_cases h1 : b.revision ≠ eb ∨ a.revision ≠ ea
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : a.status ≠ .reserved ∨ f = 0 ∨ q = 0 ∨ f < q ∨ b.deployed < a.funded
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  have e1 : b.revision = eb := Decidable.byContradiction fun hc => h1 (.inl hc)
  have e2 : a.revision = ea := Decidable.byContradiction fun hc => h1 (.inr hc)
  have e3 : a.status = .reserved := Decidable.byContradiction fun hc => h2 (.inl hc)
  have e4 : f ≠ 0 := fun hc => h2 (.inr (.inl hc))
  have e5 : q ≠ 0 := fun hc => h2 (.inr (.inr (.inl hc)))
  have e6 : q ≤ f := Nat.not_lt.1 fun hc => h2 (.inr (.inr (.inr (.inl hc))))
  have e7 : a.funded ≤ b.deployed := Nat.not_lt.1 fun hc => h2 (.inr (.inr (.inr (.inr hc))))
  by_cases h3 : f = a.funded
  · rw [ite_eq_left h3] at h
    by_cases h4 : U64_MAX < a.revision + 1
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    cases h
    exact ⟨e1, e2, e3, e4, e5, e6, e7, Nat.not_lt.1 h4, .inl ⟨h3, rfl⟩⟩
  rw [ite_eq_right h3] at h
  by_cases h5 : U64_MAX < b.free + a.funded
  · rw [ite_eq_left h5] at h; cases h
  rw [ite_eq_right h5] at h
  by_cases h6 : b.free + a.funded < f
  · rw [ite_eq_left h6] at h; cases h
  rw [ite_eq_right h6] at h
  by_cases h7 : U64_MAX < b.deployed - a.funded + f ∨ U64_MAX < b.revision + 1 ∨
      U64_MAX < a.revision + 1
  · rw [ite_eq_left h7] at h; cases h
  rw [ite_eq_right h7] at h
  cases h
  exact ⟨e1, e2, e3, e4, e5, e6, e7, Nat.not_lt.1 fun hc => h7 (.inr (.inr hc)),
    .inr ⟨h3, Nat.not_lt.1 h5, Nat.not_lt.1 h6, Nat.not_lt.1 fun hc => h7 (.inl hc),
      Nat.not_lt.1 fun hc => h7 (.inr (.inl hc)), rfl⟩⟩

/-- An answer of `decrease` that is not a refusal: the expected revision is the stored one, the
    allocation is `Active`, the new margin is not 0 and at most the current one, the revision is
    below `u64::MAX`; and the answer writes the margin and the revision up by 1. -/
theorem decrease_ok {a : Alloc} {er q : Nat} {st : Step Alloc} (h : decrease a er q = .ok st) :
    a.revision = er ∧ a.status = .active ∧ q ≠ 0 ∧ q ≤ a.required ∧ a.revision + 1 ≤ U64_MAX ∧
      st = .write { a with required := q, revision := a.revision + 1 } := by
  unfold decrease at h
  by_cases h1 : a.revision ≠ er
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : a.status ≠ .active ∨ q = 0 ∨ a.required < q
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : U64_MAX < a.revision + 1
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  cases h
  exact ⟨Decidable.byContradiction h1, Decidable.byContradiction fun hc => h2 (.inl hc),
    fun hc => h2 (.inr (.inl hc)), Nat.not_lt.1 fun hc => h2 (.inr (.inr hc)), Nat.not_lt.1 h3,
    rfl⟩

/-- An answer of `pendingReturn` that is not a refusal: the expected revision is the stored one;
    and either the allocation is `Active` and becomes `PendingReturn` with `r` returnable atoms
    and its revision up by 1, or it is `PendingReturn` with `r` returnable atoms already, or
    `Swept` and asked for 0, and is returned as it is. -/
theorem pendingReturn_ok {a : Alloc} {er r : Nat} {st : Step Alloc}
    (h : pendingReturn a er r = .ok st) :
    a.revision = er ∧
      ((a.status = .active ∧ a.revision + 1 ≤ U64_MAX ∧
          st = .write { a with status := .pendingReturn, returnable := r,
                               revision := a.revision + 1 }) ∨
        (a.status = .pendingReturn ∧ a.returnable = r ∧ st = .same) ∨
        (a.status = .swept ∧ r = 0 ∧ st = .same)) := by
  unfold pendingReturn at h
  by_cases h1 : a.revision ≠ er
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  refine ⟨Decidable.byContradiction h1, ?_⟩
  cases hs : a.status <;> rw [hs] at h <;> try dsimp only at h
  · cases h
  · by_cases h3 : U64_MAX < a.revision + 1
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    cases h
    exact .inl ⟨rfl, Nat.not_lt.1 h3, rfl⟩
  · by_cases h4 : a.returnable = r
    · rw [ite_eq_left h4] at h; cases h; exact .inr (.inl ⟨rfl, h4, rfl⟩)
    · rw [ite_eq_right h4] at h; cases h
  · by_cases h5 : r = 0
    · rw [ite_eq_left h5] at h; cases h; exact .inr (.inr ⟨rfl, h5, rfl⟩)
    · rw [ite_eq_right h5] at h; cases h
  · cases h

/-- An answer of `sweep` that is not a refusal: the allocation is `Swept` and both are returned
    as they are; or the allocation is `PendingReturn`, the expected revisions are the stored
    ones, its basis is at most the deployed basis, no sum passes `u64::MAX`, and the answer
    writes the bucket and the allocation that `sweep` describes. -/
theorem sweep_ok {b : Bucket} {a : Alloc} {eb ea : Nat} {st : Step (Bucket × Alloc)}
    (h : sweep b a eb ea = .ok st) :
    (a.status = .swept ∧ st = .same) ∨
      (a.status = .pendingReturn ∧ b.revision = eb ∧ a.revision = ea ∧ a.funded ≤ b.deployed ∧
        b.free + a.returnable ≤ U64_MAX ∧ b.revision + 1 ≤ U64_MAX ∧ a.revision + 1 ≤ U64_MAX ∧
        st = .write ({ b with deployed := b.deployed - a.funded, free := b.free + a.returnable,
                              revision := b.revision + 1 },
                     { status := .swept, funded := 0, required := 0, returnable := 0,
                       revision := a.revision + 1 })) := by
  unfold sweep at h
  by_cases h0 : a.status = .swept
  · rw [ite_eq_left h0] at h; cases h; exact .inl ⟨h0, rfl⟩
  rw [ite_eq_right h0] at h
  by_cases h1 : b.revision ≠ eb ∨ a.revision ≠ ea
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : a.status ≠ .pendingReturn
  · rw [ite_eq_left h2] at h; cases h
  rw [ite_eq_right h2] at h
  by_cases h3 : b.deployed < a.funded
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h4 : U64_MAX < b.free + a.returnable ∨ U64_MAX < b.revision + 1 ∨
      U64_MAX < a.revision + 1
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  cases h
  exact .inr ⟨Decidable.byContradiction h2, Decidable.byContradiction fun hc => h1 (.inl hc),
    Decidable.byContradiction fun hc => h1 (.inr hc), Nat.not_lt.1 h3,
    Nat.not_lt.1 fun hc => h4 (.inl hc), Nat.not_lt.1 fun hc => h4 (.inr (.inl hc)),
    Nat.not_lt.1 fun hc => h4 (.inr (.inr hc)), rfl⟩

/-- The converse of the second case of `sweep_ok`: under its conditions `sweep` writes the bucket
    and the allocation it describes. -/
theorem sweep_write {b : Bucket} {a : Alloc} {eb ea : Nat} (h0 : a.status = .pendingReturn)
    (h1 : b.revision = eb) (h2 : a.revision = ea) (h3 : a.funded ≤ b.deployed)
    (h4 : b.free + a.returnable ≤ U64_MAX) (h5 : b.revision + 1 ≤ U64_MAX)
    (h6 : a.revision + 1 ≤ U64_MAX) :
    sweep b a eb ea =
      .ok (.write ({ b with deployed := b.deployed - a.funded, free := b.free + a.returnable,
                            revision := b.revision + 1 },
                   { status := .swept, funded := 0, required := 0, returnable := 0,
                     revision := a.revision + 1 })) := by
  unfold sweep
  rw [ite_eq_right (show ¬ a.status = .swept by rw [h0]; exact fun hc => Status.noConfusion hc),
    ite_eq_right (not_ne_or h1 h2), ite_eq_right
        (show ¬ a.status ≠ .pendingReturn from fun hc => hc h0),
    ite_eq_right (Nat.not_lt.2 h3), ite_eq_right (not_lt_or3 h4 h5 h6)]

end Spec.CrossM
