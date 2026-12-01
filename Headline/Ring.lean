/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Ring

/-!
# Headline theorems on `plan_trader_ring` and `advance_trader_ring` of `accounting::ring`

Headline theorems on `accounting::ring::plan_trader_ring` and
`accounting::ring::advance_trader_ring` at 3131d3ec, from `Interface.Ring`: the mask of an enabled
plan has the bits of the matured cells; applying the plan (as `apply_trader_ring_plan`, ring.rs:179,
writes it) adds exactly `atoms` to the mature amount plus the 50 cells; advancing a side leaves its
mature amount plus its 50 cells unchanged.

The theorems take the `Refines` statements of `Interface.Ring` as hypotheses; the extracted code and
the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.Ring
open Interface.Ring

/-- The ring once an enabled plan is applied: the issue cell holds the new issue amount, the cells
    whose bit is set in the mask are empty, the other cells are unchanged. -/
def after (ring : Nat → Nat) (p : Plan) (i : Nat) : Nat :=
  if i = p.issueIndex then p.nextIssueCellAmount else if p.clearMask.testBit i then 0 else ring i

theorem testBit_maskFrom (cells : List Nat) : ∀ (m j : Nat),
    (maskFrom m cells).testBit j = true ↔ m.testBit j = true ∨ j ∈ cells := by
  induction cells with
  | nil => intro m j; simp [maskFrom]
  | cons i is ih =>
    intro m j
    have e : maskFrom m (i :: is) = maskFrom (m ||| 2 ^ i) is := rfl
    rw [e, ih]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inr h

/-- The bits of `maskFrom 0 cells` are the cells. -/
theorem testBit_mask (cells : List Nat) (j : Nat) :
    (maskFrom 0 cells).testBit j = true ↔ j ∈ cells := by
  rw [testBit_maskFrom]; simp

/-- The matured cells are cells of the ring. -/
theorem matured_lt (slot gap c : Nat) (h : c ∈ matured slot gap) : c < 50 := by
  unfold matured at h
  split at h
  · exact List.mem_range.mp h
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp h
    exact Nat.mod_lt _ (by decide)

/-- No cell matures twice. -/
theorem matured_nodup (slot gap : Nat) : (matured slot gap).Nodup := by
  unfold matured
  split
  · exact List.nodup_range
  · rename_i hg
    refine List.Nodup.map_on ?_ List.nodup_range'
    intro a ha b hb e
    rw [List.mem_range'] at ha hb
    omega

theorem sum_ite_eq (l : List Nat) (hl : l.Nodup) (j a : Nat) :
    (l.map (fun i => if i = j then a else 0)).sum = if j ∈ l then a else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons, ih hl.2, List.mem_cons]
    by_cases hx : x = j
    · subst hx; simp [hl.1]
    · simp only [hx, if_false, Nat.zero_add]
      by_cases hj : j ∈ xs
      · simp [hj]
      · simp [hj, Ne.symm hx]

theorem sum_ite_mem (r : Nat → Nat) (l : List Nat) (hl : l.Nodup) : ∀ (cells : List Nat),
    cells.Nodup → (∀ c ∈ cells, c ∈ l) →
    (l.map (fun i => if i ∈ cells then r i else 0)).sum = (cells.map r).sum := by
  intro cells
  induction cells with
  | nil => intro _ _; simp
  | cons c cs ih =>
    intro hn hs
    rw [List.nodup_cons] at hn
    have split : ∀ i, (if i ∈ c :: cs then r i else 0) =
        (if i = c then r c else 0) + (if i ∈ cs then r i else 0) := by
      intro i
      by_cases hic : i = c
      · subst hic; simp [hn.1]
      · simp [hic]
    rw [List.map_congr_left (fun i _ => split i), List.sum_map_add, ih hn.2
      (fun x hx => hs x (List.mem_cons_of_mem _ hx)), sum_ite_eq l hl c (r c),
      if_pos (hs c List.mem_cons_self)]
    simp

/-- The shape of an enabled plan. -/
theorem plan_enabled {ring : Nat → Nat} {mature cursor slot issueSlot atoms : Nat} {p : Plan}
    (h : plan ring mature cursor slot issueSlot atoms = .ok p) (he : p.enabled = true) :
    issueSlot + 50 < 2 ^ 64 ∧ cursor = slot % 50 ∧ slot ≤ issueSlot ∧
    p = ⟨true, maskFrom 0 (matured slot (issueSlot - slot)), issueSlot % 50, issueSlot % 50,
      issueSlot, mature + ((matured slot (issueSlot - slot)).map ring).sum,
      (if issueSlot % 50 ∈ matured slot (issueSlot - slot) then 0 else ring (issueSlot % 50)) +
        atoms⟩ := by
  simp only [plan] at h
  by_cases h0 : atoms = 0
  · rw [if_pos h0] at h; cases h; exact absurd he (by simp [disabled])
  rw [if_neg h0] at h
  by_cases h1 : 2 ^ 64 ≤ issueSlot + 50
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : 50 ≤ cursor ∨ cursor ≠ slot % 50
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  by_cases h3 : issueSlot < slot
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h
  by_cases h4 : 2 ^ 64 ≤ mature + ((matured slot (issueSlot - slot)).map ring).sum
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  by_cases h5 : 2 ^ 64 ≤ (if issueSlot % 50 ∈ matured slot (issueSlot - slot) then 0
      else ring (issueSlot % 50)) + atoms
  · rw [if_pos h5] at h; cases h
  rw [if_neg h5] at h
  cases h
  refine ⟨Nat.lt_of_not_le h1, ?_, Nat.le_of_not_lt h3, rfl⟩
  omega

/-- An enabled plan clears exactly the matured cells. -/
theorem plan_mask {ring : Nat → Nat} {mature cursor slot issueSlot atoms : Nat} {p : Plan}
    (h : plan ring mature cursor slot issueSlot atoms = .ok p) (he : p.enabled = true) (j : Nat) :
    p.clearMask.testBit j = true ↔ j ∈ matured slot (issueSlot - slot) := by
  obtain ⟨_, _, _, rfl⟩ := plan_enabled h he
  exact testBit_mask _ j

/-- Applying an enabled plan conserves atoms: the new mature amount plus the 50 cells after the
    plan are the mature amount plus the 50 cells before it, plus `atoms`. -/
theorem plan_balance {ring : Nat → Nat} {mature cursor slot issueSlot atoms : Nat} {p : Plan}
    (h : plan ring mature cursor slot issueSlot atoms = .ok p) (he : p.enabled = true) :
    p.nextMatureAmount + ((List.range 50).map (after ring p)).sum =
      mature + ((List.range 50).map ring).sum + atoms := by
  obtain ⟨_, _, _, hp⟩ := plan_enabled h he
  set cells := matured slot (issueSlot - slot) with hcells
  have hnd : cells.Nodup := matured_nodup _ _
  have hsub : ∀ c ∈ cells, c ∈ List.range 50 := fun c hc =>
    List.mem_range.mpr (matured_lt _ _ c hc)
  have hii : issueSlot % 50 ∈ List.range 50 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  let hold : Nat → Nat := fun i => if i ∈ cells then 0 else ring i
  have hafter : ∀ i, after ring p i = hold i + (if i = issueSlot % 50 then atoms else 0) := by
    intro i
    rw [hp]
    simp only [after, hold, testBit_mask]
    by_cases hi : i = issueSlot % 50
    · subst hi; simp
    · simp [hi]
  have hring : ∀ i, ring i = hold i + (if i ∈ cells then ring i else 0) := by
    intro i
    by_cases hi : i ∈ cells
    · simp [hold, hi]
    · simp [hold, hi]
  have s1 : ((List.range 50).map (after ring p)).sum =
      ((List.range 50).map hold).sum + atoms := by
    rw [List.map_congr_left (fun i _ => hafter i), List.sum_map_add,
      sum_ite_eq _ List.nodup_range _ atoms, if_pos hii]
  have s2 : ((List.range 50).map ring).sum =
      ((List.range 50).map hold).sum + (cells.map ring).sum := by
    conv_lhs => rw [List.map_congr_left (fun i _ => hring i)]
    rw [List.sum_map_add, sum_ite_mem ring _ List.nodup_range cells hnd hsub]
  rw [s1, s2, hp]
  simp only
  omega

/-- On the extracted function: an enabled plan that `plan_trader_ring` returns clears exactly the
    cells that mature from the maturity slot to the issue slot. -/
theorem mask {m : Model} (hm : Refines m) (r : Array Std.U64 50#usize)
    (mature : Std.U64) (cursor : Std.U8) (slot issueSlot atoms : Std.U64) {v : m.P}
    (hv : m.plan_trader_ring r mature cursor slot issueSlot atoms = ok (.Ok v))
    (he : (m.read v).enabled = true) (j : Nat) :
    (m.read v).clearMask.testBit j = true ↔ j ∈ matured slot.val (issueSlot.val - slot.val) :=
  plan_mask (Interface.Refines.ok_spec (hm.plan_eq r mature cursor slot issueSlot atoms) hv) he j

/-- On the extracted function: when `plan_trader_ring` returns an enabled plan, applying it adds
    exactly `atoms` to the mature amount plus the 50 cells. -/
theorem balance {m : Model} (hm : Refines m) (r : Array Std.U64 50#usize)
    (mature : Std.U64) (cursor : Std.U8) (slot issueSlot atoms : Std.U64) {v : m.P}
    (hv : m.plan_trader_ring r mature cursor slot issueSlot atoms = ok (.Ok v))
    (he : (m.read v).enabled = true) :
    (m.read v).nextMatureAmount + ((List.range 50).map (after (cell r) (m.read v))).sum =
      mature.val + ((List.range 50).map (cell r)).sum + atoms.val :=
  plan_balance (Interface.Refines.ok_spec (hm.plan_eq r mature cursor slot issueSlot atoms) hv) he

/-- `advance` moves atoms and creates none: the mature amount plus the 50 cells of the side it
    returns are those of the side it was given. -/
theorem advance_balance {s s' : Side} {now : Nat} (h : advance s now = .ok s') :
    s'.mature + ((List.range 50).map s'.ring).sum =
      s.mature + ((List.range 50).map s.ring).sum := by
  simp only [advance] at h
  by_cases h1 : 50 ≤ s.cursor ∨ s.cursor ≠ s.slot % 50
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : now < s.slot
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  by_cases h3 : 2 ^ 64 ≤ s.mature + ((matured s.slot (now - s.slot)).map s.ring).sum
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h
  cases h
  have hnd : (matured s.slot (now - s.slot)).Nodup := matured_nodup _ _
  have hsub : ∀ c ∈ matured s.slot (now - s.slot), c ∈ List.range 50 := fun c hc =>
    List.mem_range.mpr (matured_lt _ _ c hc)
  have hring : ∀ i, s.ring i = clear s.ring (matured s.slot (now - s.slot)) i +
      (if i ∈ matured s.slot (now - s.slot) then s.ring i else 0) := by
    intro i
    by_cases hi : i ∈ matured s.slot (now - s.slot)
    · simp [clear, hi]
    · simp [clear, hi]
  have s2 : ((List.range 50).map s.ring).sum =
      ((List.range 50).map (clear s.ring (matured s.slot (now - s.slot)))).sum +
        ((matured s.slot (now - s.slot)).map s.ring).sum := by
    conv_lhs => rw [List.map_congr_left (fun i _ => hring i)]
    rw [List.sum_map_add, sum_ite_mem s.ring _ List.nodup_range _ hnd hsub]
  rw [s2]
  simp only
  omega

/-- On the extracted function: when `advance_trader_ring` returns `Ok`, the mature amount plus the
    50 cells of the side its kind names are unchanged. -/
theorem advance_conserves {m : AdvanceModel} (hm : AdvanceRefines m) (b : m.B) (k : m.K)
    (now : Std.U64) {b' : m.B} (hv : m.advance_trader_ring b k now = ok (.Ok (), b')) :
    (m.side k b').mature + ((List.range 50).map (m.side k b').ring).sum =
      (m.side k b).mature + ((List.range 50).map (m.side k b).ring).sum := by
  obtain ⟨r, b'', h1, h2, _⟩ := hm.advance_eq b k now
  rw [hv] at h1
  have e := Result.ok_injective h1
  cases e
  simp only [Interface.readR] at h2
  exact advance_balance h2.symm

end Headline.Ring
