/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OracleEvidence

/-!
# Properties of `layout` and `classicLiveDepth` of `Spec/OracleEvidence.lean`

Properties of `layout` and `classicLiveDepth` of `Spec/OracleEvidence.lean` (`oracle::evidence`
`layout`, evidence.rs:225, and `classic_live_depth`, evidence.rs:272): every refusal of either is
`InvalidAccountData`; an accepted layout's rows end inside the account, with `n + s` rows at their
offsets, the converter after the feed's rows and empty slots past `n + s`; an accepted live depth
has an accepted layout and a non-zero mask, and is a value from 1 to `2^128 - 1`.

Proven on the specification only; `Headline.OracleEvidenceLayout` states them on the extracted
functions.
-/

@[expose] public section

namespace Props.OracleEvidenceLayout
open RealSpec.OracleEvidence

/-! ## Refusals -/

theorem dualDescriptor_error (d : List Nat) (c : Nat) (h : dualDescriptor d = .error c) :
    c = INVALID_ACCOUNT_DATA := by
  unfold dualDescriptor at h
  split at h
  · cases h
  split at h
  · cases h
  · cases h; rfl

theorem rowStep_error (x : List Nat) (n : Nat) (a : Acc) (r c : Nat)
    (h : rowStep x n a r = .error c) : c = INVALID_ACCOUNT_DATA := by
  simp only [rowStep] at h
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · rename_i c' hc'
    cases h
    exact dualDescriptor_error _ _ hc'
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  split at h
  · cases h; rfl
  · cases h

theorem moduleStep_error (x : List Nat) (n c r e : Nat) (h : moduleStep x n c r = .error e) :
    e = INVALID_ACCOUNT_DATA := by
  simp only [moduleStep] at h
  split at h
  · cases h; rfl
  · cases h

theorem depthStep_error (x : List Nat) (mask slot : Nat) (st : Nat × Nat) (o c : Nat)
    (h : depthStep x mask slot st o = .error c) : c = INVALID_ACCOUNT_DATA := by
  simp only [depthStep] at h
  split at h
  · cases h; rfl
  split at h
  · cases h
  split at h
  · cases h; rfl
  · cases h

theorem fold_error {α β : Type} (f : β → α → Except Nat β)
    (hf : ∀ b a c, f b a = .error c → c = INVALID_ACCOUNT_DATA) :
    ∀ (l : List α) (b : β) (c : Nat), l.foldlM f b = .error c → c = INVALID_ACCOUNT_DATA
  | [], b, c, h => by
    simp only [List.foldlM_nil] at h
    cases h
  | a :: l, b, c, h => by
    rw [List.foldlM_cons] at h
    cases h1 : f b a with
    | error c' =>
      rw [h1] at h
      cases h
      exact hf b a _ h1
    | ok b' =>
      rw [h1] at h
      exact fold_error f hf l b' c h

/-- Every refusal of `layout` is `InvalidAccountData`. -/
theorem layout_error (x : List Nat) (n s c : Nat) (h : layout x n s = .error c) :
    c = INVALID_ACCOUNT_DATA := by
  unfold layout at h
  split at h
  · rename_i c' hc'
    cases h
    exact fold_error _ (fun b a c h => rowStep_error x n b a c h) _ _ _ hc'
  split at h
  · rename_i a ha c' hc'
    cases h
    exact fold_error _ (fun b a c h => moduleStep_error x n b a c h) _ _ _ hc'
  split at h
  · cases h; rfl
  · cases h

/-- Every refusal of `classicLiveDepth` is `InvalidAccountData`. -/
theorem classicLiveDepth_error (x : List Nat) (c : Nat) (h : classicLiveDepth x = .error c) :
    c = INVALID_ACCOUNT_DATA := by
  simp only [classicLiveDepth] at h
  split at h
  · rename_i c' hc'
    cases h
    exact layout_error _ _ _ _ hc'
  split at h
  · rename_i c' hc'
    cases h
    exact fold_error _ (fun b a c h => depthStep_error x _ _ b a c h) _ _ _ hc'
  split at h
  · cases h; rfl
  · cases h

/-! ## Accepted layouts -/

theorem rowStep_cursor (x : List Nat) (n : Nat) (a a' : Acc) (j : Nat)
    (h : rowStep x n a j = .ok a') : a.cursor ≤ a'.cursor := by
  simp only [rowStep] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  simp

theorem fold_rows_mono (x : List Nat) (n : Nat) :
    ∀ (l : List Nat) (a a' : Acc), l.foldlM (rowStep x n) a = .ok a' → a.cursor ≤ a'.cursor
  | [], a, a', h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact Nat.le_refl _
  | j :: l, a, a', h => by
    rw [List.foldlM_cons] at h
    cases h1 : rowStep x n a j with
    | error c => rw [h1] at h; cases h
    | ok b =>
      rw [h1] at h
      exact Nat.le_trans (rowStep_cursor x n a b j h1) (fold_rows_mono x n l b a' h)

theorem moduleStep_cursor (x : List Nat) (n c r v : Nat) (h : moduleStep x n c r = .ok v) :
    c ≤ v := by
  simp only [moduleStep] at h
  split at h
  · cases h
  · cases h
    exact Nat.le_add_right _ _

theorem fold_mod_mono (x : List Nat) (n : Nat) :
    ∀ (l : List Nat) (c c' : Nat), l.foldlM (moduleStep x n) c = .ok c' → c ≤ c'
  | [], c, c', h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact Nat.le_refl _
  | j :: l, c, c', h => by
    rw [List.foldlM_cons] at h
    cases h1 : moduleStep x n c j with
    | error e => rw [h1] at h; cases h
    | ok b =>
      rw [h1] at h
      exact Nat.le_trans (moduleStep_cursor x n c j b h1) (fold_mod_mono x n l b c' h)

/-- An accepted layout: the rows' records start at `rowsEnd n s` and end inside the account, the
    geometry has `n + s` rows, row `r` starts at `rowStart n r`, the converter at `1558 + 944 n`,
    and the slots from `n + s` to 9 are empty. -/
theorem layout_ok (x : List Nat) (n s : Nat) (G : Geom) (h : layout x n s = .ok G) :
    rowsEnd n s ≤ x.length ∧ G.w = n + s ∧ G.converter = ROWS + ROW_LEN * n ∧
      (∀ r, r < n + s → r < 10 → (G.rows[r]!).1 = rowStart n r) ∧
      (∀ r, n + s ≤ r → r < 10 → G.rows[r]! = (0, 0) ∧ G.members[r]! = 0) := by
  unfold layout at h
  split at h
  · cases h
  rename_i a ha
  split at h
  · cases h
  rename_i c hc
  split at h
  · cases h
  rename_i hcx
  cases h
  have h1 := fold_rows_mono x n _ _ _ ha
  have h2 := fold_mod_mono x n _ _ _ hc
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  · simp only at h1
    omega
  · intro r hr hr10
    simp [List.getElem!_eq_getElem?_getD, hr, hr10]
  · intro r hr hr10
    have hn : ¬ r < n + s := by omega
    simp [List.getElem!_eq_getElem?_getD, hn, hr10]

/-! ## Accepted live depths -/

theorem depthStep_mono (x : List Nat) (mask slot : Nat) (st st' : Nat × Nat) (o : Nat)
    (h : depthStep x mask slot st o = .ok st') : st'.2 ≤ st.2 ∧ (0 < st.2 → 0 < st'.2) := by
  simp only [depthStep] at h
  split at h
  · cases h
  split at h
  · cases h
    exact ⟨Nat.le_refl _, id⟩
  split at h
  · cases h
  rename_i hb
  cases h
  have hv : le ((x.drop (o + 400)).take 544) 112 16 ≠
      0 := fun hz => hb (Or.inr (Or.inr (Or.inr hz)))
  refine ⟨Nat.min_le_left _ _, fun hp => ?_⟩
  simp only
  omega

theorem fold_depth_mono (x : List Nat) (mask slot : Nat) :
    ∀ (l : List Nat) (st st' : Nat × Nat), l.foldlM (depthStep x mask slot) st = .ok st' →
      st'.2 ≤ st.2 ∧ (0 < st.2 → 0 < st'.2)
  | [], st, st', h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨Nat.le_refl _, id⟩
  | o :: l, st, st', h => by
    rw [List.foldlM_cons] at h
    cases h1 : depthStep x mask slot st o with
    | error c => rw [h1] at h; cases h
    | ok b =>
      rw [h1] at h
      obtain ⟨a1, a2⟩ := depthStep_mono x mask slot st b o h1
      obtain ⟨b1, b2⟩ := fold_depth_mono x mask slot l b st' h
      exact ⟨Nat.le_trans b1 a1, fun hp => b2 (a2 hp)⟩

/-- An accepted live depth: the layout of the account (with `n` = byte 649 and `s` = byte 650) is
    accepted, the mask (u64 at 294) is not zero, and the depth is from 1 to `2^128 - 1`. -/
theorem classicLiveDepth_ok (x : List Nat) (v : Nat) (h : classicLiveDepth x = .ok v) :
    (∃ G, layout x x[649]! x[650]! = .ok G) ∧ le x 294 8 ≠ 0 ∧ 0 < v ∧ v ≤ 2 ^ 128 - 1 := by
  simp only [classicLiveDepth] at h
  split at h
  · cases h
  rename_i G hG
  split at h
  · cases h
  rename_i seen depth hf
  split at h
  · cases h
  rename_i hc
  cases h
  obtain ⟨d1, d2⟩ := fold_depth_mono x _ _ _ _ _ hf
  refine ⟨⟨G, hG⟩, fun hz => hc (Or.inl hz), d2 (by decide), d1⟩

end Props.OracleEvidenceLayout
