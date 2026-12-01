/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.OracleEvidence
public import Spec.EvidenceHelpers
/-!
# The functions of `oracle/evidence.rs` on every input

Hand-written specifications, on every input, of the functions of
`programs/engine/src/oracle/evidence.rs` at the program commit 5b65de6c (engine tree 35112c97)
whose specifications in `Spec/OracleEvidence.lean` are stated on a domain (a minimum length of
the data, at most 10 rows): `membership_len` (:307), `dual_decision` (:174), `evidence` (:189),
`snapshot_matches` (:269), `layout` (:310), `contributor_ring_slot` (:369) and
`classic_live_depth` (:396).

Each answer is an `Except Stop (Except Nat V)`: `.error` where the Rust stops without returning
(an index outside a slice or an array, a range outside a slice, or a `usize` addition or product
above `umax`, the largest `usize`; the program is built with overflow checks), otherwise the
`Result` it returns, read as an error code or a value. Each `…Total_long` theorem shows that on
the domain of `Spec/OracleEvidence.lean` the answer is the one of that file. The refusal terms
that read bytes on every input are those of `Spec/EvidenceHelpers.lean`.

Plain Lean on natural numbers; a byte string is the list of its byte values. Nothing here is
extracted. This file does not establish what the callers pass.
-/
@[expose] public section

namespace RealSpec.OracleEvidenceTotal
open RealSpec.OracleEvidence RealSpec.EvidenceHelpers

/-- Where a function stops without returning a `Result`. -/
inductive Stop where
  /-- An index outside a slice or an array. -/
  | index
  /-- A range outside a slice (`&x[a..b]` with `b` past the end of `x`). -/
  | range
  /-- An addition or a product above the largest value of its type. -/
  | overflow
deriving DecidableEq

/-! ## `membership_len` and `dual_decision` -/

/-- `membership_len` (evidence.rs:307) on every descriptor `d`: it stops (index 15 outside the
    descriptor) on a descriptor of 15 bytes or fewer, and returns `membershipLen` otherwise. -/
def membershipLenTotal (d : List Nat) : Except Stop Nat :=
  if d.length ≤ 15 then .error .index else .ok (membershipLen d)

/-- On a descriptor of 16 bytes or more, `membershipLenTotal` is `membershipLen`. -/
theorem membershipLenTotal_long {d : List Nat} (h : 16 ≤ d.length) :
    membershipLenTotal d = .ok (membershipLen d) := by
  unfold membershipLenTotal
  rw [ite_eq_right (by omega)]

/-- `dual_decision` (evidence.rs:174) on every input: the refusal of `dualDescriptor` when it
    refuses; otherwise it stops (index 7 outside the record) on a record `ev` of 7 bytes or
    fewer, and answers `dualDecision` on a longer one. -/
def dualDecisionTotal (d tuple ev : List Nat) : Except Stop (Except Nat Bool) :=
  match dualDescriptor d with
  | .error c => .ok (.error c)
  | .ok _ => if ev.length ≤ 7 then .error .index else .ok (dualDecision d tuple ev)

/-- On a record of 8 bytes or more, `dualDecisionTotal` is `dualDecision`. -/
theorem dualDecisionTotal_long {ev : List Nat} (h : 8 ≤ ev.length) (d tuple : List Nat) :
    dualDecisionTotal d tuple ev = .ok (dualDecision d tuple ev) := by
  unfold dualDecisionTotal
  cases hd : dualDescriptor d with
  | error c => simp only [dualDecision, hd]
  | ok b => simp only [ite_eq_right (show ¬ ev.length ≤ 7 by omega)]

/-! ## `evidence` -/

/-- `evidence` (evidence.rs:189) on every record `ev` and snapshot `snap`. It stops (index 7
    outside the record) on a record of 7 bytes or fewer, and returns `InvalidInstructionData` on
    a record of 8 to 79 bytes (the `u64` at 8 or the `u128` at 64 passes its end). On a record of
    80 bytes or more: the first twelve terms of `refusals`, in order (`InvalidAccountData`); then
    the snapshot term `floorUnbackedAt` on every snapshot (it stops where that term is `none`,
    returns its error, refuses when it holds); then the last three terms of `refusals`, the stale
    band and the floor and support of `evidence`. -/
def evidenceTotal (ev snap : List Nat) (nowSlot : Nat) (now : Int) (maxAge maxConf : Nat)
    (maxQuiet : Int) : Except Stop (Except Nat (Option Nat × Option (Nat × Nat))) :=
  if ev.length ≤ 7 then .error .index
  else if ev.length < 80 then .ok (.error INVALID_INSTRUCTION_DATA)
  else if ((refusals ev snap nowSlot now maxAge maxQuiet).take 12).any id then
    .ok (.error INVALID_ACCOUNT_DATA)
  else match floorUnbackedAt snap ev[7]! (le ev 64 16) with
    | none => .error .index
    | some (.error c) => .ok (.error c)
    | some (.ok true) => .ok (.error INVALID_ACCOUNT_DATA)
    | some (.ok false) =>
      if ((refusals ev snap nowSlot now maxAge maxQuiet).drop 13).any id then
        .ok (.error INVALID_ACCOUNT_DATA)
      else if staleBand ev ev[7]! maxConf then .ok (.error ORDER_STALE_PRICE)
      else .ok (match supportOf ev with
        | .error c => .error c
        | .ok sup => .ok (if le ev 64 16 = 0 then none else some (le ev 64 16), sup))

/-- The sixteen refusals of `evidence` split around the snapshot term (the thirteenth). -/
theorem refusals_split (ev snap : List Nat) (nowSlot : Nat) (now : Int) (maxAge : Nat)
    (maxQuiet : Int) :
    (refusals ev snap nowSlot now maxAge maxQuiet).any id =
      (((refusals ev snap nowSlot now maxAge maxQuiet).take 12).any id ||
        floorUnbacked snap ev[7]! (le ev 64 16) ||
        ((refusals ev snap nowSlot now maxAge maxQuiet).drop 13).any id) := by
  simp only [refusals, List.take, List.drop, List.any_cons, List.any_nil, id_eq, Bool.or_false,
    Bool.or_assoc]

/-- On a record of 80 bytes or more and a snapshot of 472 bytes or more, `evidenceTotal` is
    `evidence`. -/
theorem evidenceTotal_long {ev snap : List Nat} (h1 : 80 ≤ ev.length) (h2 : 472 ≤ snap.length)
    (nowSlot : Nat) (now : Int) (maxAge maxConf : Nat) (maxQuiet : Int) :
    evidenceTotal ev snap nowSlot now maxAge maxConf maxQuiet =
      .ok (evidence ev snap nowSlot now maxAge maxConf maxQuiet) := by
  unfold evidenceTotal evidence
  rw [ite_eq_right (by omega), ite_eq_right (by omega), refusals_split, floorUnbackedAt_long h2]
  by_cases a : ((refusals ev snap nowSlot now maxAge maxQuiet).take 12).any id = true
  · simp only [a, Bool.true_or, ↓reduceIte]
  · simp only [a, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    cases floorUnbacked snap ev[7]! (le ev 64 16) with
    | true => simp only [Bool.true_or, ↓reduceIte]
    | false =>
      simp only [Bool.false_or]
      by_cases b : ((refusals ev snap nowSlot now maxAge maxQuiet).drop 13).any id = true
      · simp only [b, ↓reduceIte]
      · simp only [b, Bool.false_eq_true, ↓reduceIte]
        by_cases c : staleBand ev ev[7]! maxConf = true
        · simp only [c, ↓reduceIte]
        · simp only [c, Bool.false_eq_true, ↓reduceIte]
          cases supportOf ev <;> rfl

/-! ## `snapshot_matches` -/

/-- `snapshot_matches` (evidence.rs:269) on every snapshot `s` and record `ev`: the terms
    `converterPointAt` and `floorDiffersAt` on every input (it stops where they are `none`,
    returns their error, refuses when they hold); then `InvalidInstructionData` when the `u64` at
    96 or at 116 passes the end of the snapshot and a refusal when it is not `revision` or `slot`;
    it stops (an index outside the snapshot) when the snapshot has no byte 252 or no byte 429,
    with a refusal in between when byte 252 is not the record's byte 3; otherwise the last nine
    terms of `snapshotRefusals` in order (`InvalidAccountData`), and `()` when none holds. -/
def snapshotMatchesTotal (s ev : List Nat) (revision slot : Nat) (converter : Bool) :
    Except Stop (Except Nat Unit) :=
  match converterPointAt s converter with
  | none => .error .index
  | some true => .ok (.error INVALID_ACCOUNT_DATA)
  | some false =>
    match floorDiffersAt s ev converter with
    | none => .error .index
    | some (.error c) => .ok (.error c)
    | some (.ok true) => .ok (.error INVALID_ACCOUNT_DATA)
    | some (.ok false) =>
      if s.length < 104 then .ok (.error INVALID_INSTRUCTION_DATA)
      else if le s 96 8 ≠ revision then .ok (.error INVALID_ACCOUNT_DATA)
      else if s.length < 124 then .ok (.error INVALID_INSTRUCTION_DATA)
      else if le s 116 8 ≠ slot then .ok (.error INVALID_ACCOUNT_DATA)
      else if s.length ≤ 252 then .error .index
      else if s[252]! ≠ ev[3]! then .ok (.error INVALID_ACCOUNT_DATA)
      else if s.length ≤ 429 then .error .index
      else .ok (if ((snapshotRefusals s ev revision slot converter).drop 5).any id then
        .error INVALID_ACCOUNT_DATA else .ok ())

/-- On a snapshot of 472 bytes or more and a record of 80 bytes or more, `snapshotMatchesTotal`
    is `snapshotMatches`. -/
theorem snapshotMatchesTotal_long {s ev : List Nat} (hs : 472 ≤ s.length) (he : 80 ≤ ev.length)
    (revision slot : Nat) (converter : Bool) :
    snapshotMatchesTotal s ev revision slot converter =
      .ok (snapshotMatches s ev revision slot converter) := by
  unfold snapshotMatchesTotal snapshotMatches
  rw [converterPointAt_long (by omega), floorDiffersAt_long hs he]
  simp only [snapshotRefusals, List.drop, List.any_cons, List.any_nil, id_eq, Bool.or_false]
  rw [ite_eq_right (show ¬ s.length < 104 by omega),
    ite_eq_right (show ¬ s.length < 124 by omega),
    ite_eq_right (show ¬ s.length ≤ 252 by omega),
    ite_eq_right (show ¬ s.length ≤ 429 by omega)]
  generalize converterPoint s[107]! converter = c0
  generalize floorDiffers s[107]! (le ev 64 16) (le s 456 16) converter = c1
  cases c0 <;> cases c1 <;> simp only [Bool.true_or, Bool.false_or, ↓reduceIte]
  by_cases r : le s 96 8 = revision <;> by_cases l : le s 116 8 = slot <;>
    by_cases k : s[252]! = ev[3]! <;> simp_all

/-! ## `layout` and `classic_live_depth` -/

/-- `layout` (evidence.rs:310) of a feed with `n` rows and `s` converter rows on every account
    `x`, with `umax` the largest `usize`. It stops (overflow) when `n + s`, `944 n` or the
    converter start `1558 + 944 n` passes `umax`, or, with `s > 0`, when `944 s`, `1797 + 944 s`
    or the end of the rows `rowsEnd n s` passes it; it stops (index 10 outside the ten rows of a
    `Geometry`) when `n + s` is more than 10; otherwise it answers `layout`. -/
def layoutTotal (umax : Nat) (x : List Nat) (n s : Nat) : Except Stop (Except Nat Geom) :=
  if umax < n + s ∨ umax < 944 * n ∨ umax < 1558 + 944 * n then .error .overflow
  else if 0 < s ∧ (umax < 944 * s ∨ umax < 1797 + 944 * s ∨ umax < rowsEnd n s) then
    .error .overflow
  else if 10 < n + s then .error .index
  else .ok (layout x n s)

/-- For at most 10 rows in all and a `umax` of at least 12,795 (the largest end of the rows),
    `layoutTotal` is `layout`. -/
theorem layoutTotal_long {n s : Nat} (hns : n + s ≤ 10) {umax : Nat} (hu : 12795 ≤ umax)
    (x : List Nat) : layoutTotal umax x n s = .ok (layout x n s) := by
  unfold layoutTotal
  have hr : rowsEnd n s ≤ 12795 := by
    unfold rowsEnd ROWS ROW_LEN CONVERTER_FIXED
    split <;> omega
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- A row accepted by `rowStep` moves the cursor by its membership record: at most 524 bytes
    (`4 + 65 · 8`). -/
theorem rowStep_cursor_le {x : List Nat} {n : Nat} {a a' : Acc} {r : Nat}
    (h : rowStep x n a r = .ok a') : a'.cursor ≤ a.cursor + 524 := by
  unfold rowStep at h
  dsimp only at h
  generalize (x.drop (rowStart n r)).take 16 = d at h
  by_cases c1 : x.length < rowStart n r + 16
  · rw [ite_eq_left c1] at h
    cases h
  rw [ite_eq_right c1] at h
  by_cases c2 : descriptorOk d = true
  case neg =>
    rw [ite_eq_left (by simpa using c2)] at h
    cases h
  rw [ite_eq_right (by simpa using c2)] at h
  have hk : d[14]! ≤ 8 := by
    simp only [descriptorOk, Bool.and_eq_true, decide_eq_true_eq] at c2
    omega
  have hm : membershipLen d ≤ 524 := by
    unfold membershipLen
    split <;> omega
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            simp only
            omega

/-- Each entry of `MODULE_LENS`, and its default 0 past the end, is at most 1280. -/
theorem moduleLens_le (t : Nat) : MODULE_LENS[t]! ≤ 1280 := by
  unfold MODULE_LENS
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => decide
  | t + 7 => simp

/-- A module block accepted by `moduleStep` moves the cursor by at most 1280 bytes (the largest
    entry of `MODULE_LENS`). -/
theorem moduleStep_cursor_le {x : List Nat} {n c c' r : Nat} (h : moduleStep x n c r = .ok c') :
    c' ≤ c + 1280 := by
  unfold moduleStep at h
  dsimp only at h
  generalize (x.drop (rowStart n r)).take 16 = d at h
  split at h
  · cases h
  · rename_i hm
    cases h
    have hlen : le d 8 2 = MODULE_LENS[d[3]!]! :=
      Decidable.byContradiction fun hne => hm (Or.inl hne)
    have := moduleLens_le d[3]!
    omega

/-- A fold whose steps each add at most `K` to a measure adds at most `K` per element. -/
theorem foldlM_measure_le {α : Type} (f : α → Nat → Except Nat α) (m : α → Nat) (K : Nat)
    (hf : ∀ a r a', f a r = .ok a' → m a' ≤ m a + K) :
    ∀ (l : List Nat) (a a' : α), l.foldlM f a = .ok a' → m a' ≤ m a + K * l.length := by
  intro l
  induction l with
  | nil =>
    intro a a' h
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at h
    subst h
    omega
  | cons r rs ih =>
    intro a a' h
    simp only [List.foldlM_cons] at h
    cases hfa : f a r with
    | error c => rw [hfa] at h; cases h
    | ok b =>
      rw [hfa] at h
      have h1 := hf a r b hfa
      have h2 := ih b a' h
      simp only [List.length_cons, Nat.mul_succ]
      omega

/-- An account that `layout` accepts with at most 10 rows in all has at most 30,835 bytes: the
    rows end at 12,795 at most, each membership record has at most 524 bytes and each module
    block at most 1280. -/
theorem layout_ok_length_le {x : List Nat} {n s : Nat} {G : Geom} (hns : n + s ≤ 10)
    (h : layout x n s = .ok G) : x.length ≤ 30835 := by
  unfold layout at h
  cases h1 : (List.range (n + s)).foldlM (rowStep x n) ⟨[], [], rowsEnd n s, false, 0⟩ with
  | error c =>
    rw [h1] at h
    cases h
  | ok a =>
    rw [h1] at h
    simp only at h
    cases h2 : (List.range (n + s)).foldlM (moduleStep x n) a.cursor with
    | error c =>
      rw [h2] at h
      cases h
    | ok cursor =>
      rw [h2] at h
      simp only at h
      split at h
      · cases h
      · rename_i hc
        have b1 := foldlM_measure_le (rowStep x n) Acc.cursor 524
          (fun _ _ _ hs => rowStep_cursor_le hs) _ _ _ h1
        have b2 := foldlM_measure_le (moduleStep x n) id 1280
          (fun _ _ _ hs => moduleStep_cursor_le hs) _ _ _ h2
        simp only [List.length_range, id] at b1 b2
        have b0 : rowsEnd n s ≤ 12795 := by
          unfold rowsEnd ROWS ROW_LEN CONVERTER_FIXED
          split <;> omega
        omega

/-- `classic_live_depth` (evidence.rs:396) on every account `x`: it stops (index 649 or 650
    outside the account) on an account of 650 bytes or fewer, and (index 10 outside the ten rows
    of a `Geometry`, in `layout`) when its row counts, bytes 649 and 650, add up to more than 10;
    otherwise it answers `classicLiveDepth`. -/
def classicLiveDepthTotal (x : List Nat) : Except Stop (Except Nat Nat) :=
  if x.length ≤ 650 then .error .index
  else if 10 < x[649]! + x[650]! then .error .index
  else .ok (classicLiveDepth x)

/-- On an account of 651 bytes or more whose row counts add up to at most 10,
    `classicLiveDepthTotal` is `classicLiveDepth`. -/
theorem classicLiveDepthTotal_long {x : List Nat} (h : 650 < x.length)
    (hns : x[649]! + x[650]! ≤ 10) : classicLiveDepthTotal x = .ok (classicLiveDepth x) := by
  unfold classicLiveDepthTotal
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- An account of more than 30,835 bytes whose row counts add up to at most 10 is refused by
    `classicLiveDepth` (its layout cannot end at the end of the account). -/
theorem classicLiveDepth_large {x : List Nat} (hns : x[649]! + x[650]! ≤ 10)
    (hx : 30835 < x.length) : ∃ c, classicLiveDepth x = .error c := by
  unfold classicLiveDepth
  cases hl : layout x x[H_N]! x[H_S]! with
  | error c => exact ⟨c, rfl⟩
  | ok G =>
    have := layout_ok_length_le (show x[H_N]! + x[H_S]! ≤ 10 from hns) hl
    omega

/-! ## `contributor_ring_slot` -/

/-- One row of `contributor_ring_slot` (evidence.rs:383) at the geometry row offset `o`, on
    every input: it stops (overflow) when the ring's end `o + 944` passes `umax`, stops (a range
    outside the account) when that end passes the end of the account `x`, and otherwise answers
    `ringSlotStep`. -/
def ringSlotStepTotal (umax : Nat) (x : List Nat) (mask nowSlot : Nat) (st : Nat × Nat × Nat)
    (o : Nat) : Except Stop (Except Nat (Nat × Nat × Nat)) :=
  if umax < o + 944 then .error .overflow
  else if x.length < o + 944 then .error .range
  else .ok (ringSlotStep x mask nowSlot st o)

/-- The rows `rs` of `contributor_ring_slot` in order, over the ten row offsets `rows` of a
    geometry: a row index of 10 or more stops (an index outside the ten rows); a row that
    refuses ends the loop with its refusal. -/
def ringSlotRowsTotal (umax : Nat) (x rows : List Nat) (mask nowSlot : Nat) :
    List Nat → Nat × Nat × Nat → Except Stop (Except Nat (Nat × Nat × Nat))
  | [], st => .ok (.ok st)
  | r :: rs, st =>
    if 10 ≤ r then .error .index
    else match ringSlotStepTotal umax x mask nowSlot st rows[r]! with
      | .error e => .error e
      | .ok (.error c) => .ok (.error c)
      | .ok (.ok st') => ringSlotRowsTotal umax x rows mask nowSlot rs st'

/-- `contributor_ring_slot` (evidence.rs:369) over the first `n` rows of a geometry whose ten row
    offsets are `rows`, on every input: `InvalidInstructionData` when the snapshot `s` has no
    `u64` at 294 (the source mask); then the rows `0 .. n` by `ringSlotRowsTotal` from nothing
    seen and both slots at `2^64 - 1`; then the checks of `contributorRingSlot`. -/
def contributorRingSlotTotal (umax : Nat) (x rows : List Nat) (n : Nat) (s : List Nat)
    (nowSlot : Nat) : Except Stop (Except Nat (Nat × Nat)) :=
  if s.length < 302 then .ok (.error INVALID_INSTRUCTION_DATA)
  else
    match ringSlotRowsTotal umax x rows (le s 294 8) nowSlot (List.range n)
        (0, 2 ^ 64 - 1, 2 ^ 64 - 1) with
    | .error e => .error e
    | .ok (.error c) => .ok (.error c)
    | .ok (.ok (seen, all, oldest)) =>
      .ok (if le s 294 8 = 0 ∨ seen ≠ le s 294 8 ∨ ones64 seen ≠ s[252]! then
        .error INVALID_ACCOUNT_DATA else .ok (all, oldest))

/-- Inside the account and below `umax`, the rows of `ringSlotRowsTotal` are the fold of
    `ringSlotStep` over their offsets. -/
theorem ringSlotRowsTotal_long (umax : Nat) (x rows : List Nat) (mask nowSlot : Nat)
    (hx : x.length ≤ umax) :
    ∀ (l : List Nat) (st : Nat × Nat × Nat),
      (∀ r ∈ l, r < 10 ∧ rows[r]! + 944 ≤ x.length) →
      ringSlotRowsTotal umax x rows mask nowSlot l st =
        .ok ((l.map (fun r => rows[r]!)).foldlM (ringSlotStep x mask nowSlot) st) := by
  intro l
  induction l with
  | nil => intro st _; rfl
  | cons r rs ih =>
    intro st hl
    obtain ⟨hr, hin⟩ := hl r (List.mem_cons_self ..)
    have hrs : ∀ t ∈ rs, t < 10 ∧ rows[t]! + 944 ≤ x.length :=
      fun t ht => hl t (List.mem_cons_of_mem _ ht)
    simp only [ringSlotRowsTotal, List.map_cons, List.foldlM_cons]
    rw [ite_eq_right (by omega)]
    unfold ringSlotStepTotal
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    cases ringSlotStep x mask nowSlot st rows[r]! with
    | error c => rfl
    | ok st' => exact ih st' hrs

/-- For at most 10 rows, each ring inside an account of at most `umax` bytes,
    `contributorRingSlotTotal` is `contributorRingSlot` over the first `n` offsets. -/
theorem contributorRingSlotTotal_long {umax : Nat} {x rows : List Nat} {n : Nat}
    (hrows : rows.length = 10) (hn : n ≤ 10) (hin : ∀ r, r < n → rows[r]! + 944 ≤ x.length)
    (hx : x.length ≤ umax) (s : List Nat) (nowSlot : Nat) :
    contributorRingSlotTotal umax x rows n s nowSlot =
      .ok (contributorRingSlot x (rows.take n) s nowSlot) := by
  unfold contributorRingSlotTotal contributorRingSlot
  by_cases h302 : s.length < 302
  · rw [ite_eq_left h302, ite_eq_left h302]
  · rw [ite_eq_right h302, ite_eq_right h302]
    dsimp only
    rw [ringSlotRowsTotal_long umax x rows _ nowSlot hx (List.range n) _
      (fun r hr => by rw [List.mem_range] at hr; exact ⟨by omega, hin r hr⟩)]
    have hmap : (List.range n).map (fun r => rows[r]!) = rows.take n := by
      apply List.ext_getElem
      · simp only [List.length_map, List.length_range, List.length_take, hrows]
        omega
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_take]
        rw [getElem!_pos rows i (by simp at h1; omega)]
    rw [hmap]
    cases (rows.take n).foldlM (ringSlotStep x (le s 294 8) nowSlot) (0, 2 ^ 64 - 1, 2 ^ 64 - 1)
      with
    | error c => rfl
    | ok st =>
      obtain ⟨a, b, c⟩ := st
      rfl

end RealSpec.OracleEvidenceTotal
