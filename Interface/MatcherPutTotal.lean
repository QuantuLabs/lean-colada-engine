/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.MatcherBytes
public import Interface.Codec
public import Interface.Stop
public import Interface.EpisodeReadTotal

/-!
# The matcher byte writers on every input

`Interface.MatcherBytes.Refines.put` states `put` (`state/matcher.rs:798` under
programs/engine/src, program commit 5b65de6c) when `offset + value.len()` is at most the output's
length, and `Interface.Codec.Refines` states the read back of `put_u16`, `put_u32`, `put_i32`,
`put_u64`, `put_i64` and `put_u128` (`:803` to `:828`) under the same premise for their 2, 4, 4,
8, 8 and 16 bytes. The release profile of the program checks integer overflow, so the Rust
expression `out[offset..offset + value.len()]` stops in two ways outside that premise: the
addition above `usize::MAX`, and the range ending past the output (a slice index panic).

`putTotal` gives the answer of `put` on every input; `PutStops` states the two stops of the
extracted `put` and `put_total` joins them to `Refines.put` in one statement. `NumOutcome` is the
same answer for a writer of `n` bytes whose little-endian value is `v`, and `WritersTotal` states
the six fixed-width writers with it. `numOutcome_of_put` derives a writer's `NumOutcome` from the
outcome of `put` on its bytes.

No extracted body: the extracted code and the proofs of `PutStops` and `WritersTotal` are kept
outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.MatcherPutTotal
open Interface.StateBytes (WritesAt WritesNum)
open Interface.EpisodeReadTotal (usize_max_ge)

/-- `put` on every input: the overflow stop when `off + value.length` is above `usize::MAX`, the
    slice index panic when it is past the output's length, and otherwise the output with the
    value's bytes at `off` and every other byte kept. -/
def putTotal (out : List Std.U8) (off : Nat) (value : List Std.U8) :
    Except RealSpec.Stop (List Std.U8) :=
  if Usize.max < off + value.length then .error .integerOverflow
  else if out.length < off + value.length then .error .panic
  else .ok (out.take off ++ value ++ out.drop (off + value.length))

/-- The outcome of `put` outside the premise of `Interface.MatcherBytes.Refines.put`:
    `integerOverflow` when `offset + value.len()` is above `usize::MAX`, `panic` when it is at
    most `usize::MAX` and past the output's length. -/
structure PutStops (m : Interface.MatcherBytes.Model) : Prop where
  overflow : ∀ (out : Slice Std.U8) (off : Std.Usize) (value : Slice Std.U8),
    Usize.max < off.val + value.val.length → m.put out off value = fail .integerOverflow
  panic : ∀ (out : Slice Std.U8) (off : Std.Usize) (value : Slice Std.U8),
    off.val + value.val.length ≤ Usize.max → out.val.length < off.val + value.val.length →
      m.put out off value = fail .panic

/-- `put` on every input: the outcome of `putTotal`, the returned slice read as its bytes. -/
theorem put_total {m : Interface.MatcherBytes.Model} (h : Interface.MatcherBytes.Refines m)
    (t : PutStops m) (out : Slice Std.U8) (off : Std.Usize) (value : Slice Std.U8) :
    Interface.Outcome (fun s : Slice Std.U8 => s.val) (m.put out off value)
      (putTotal out.val off.val value.val) := by
  unfold putTotal
  by_cases h1 : Usize.max < off.val + value.val.length
  · simp only [h1, ↓reduceIte, Interface.Outcome]
    exact t.overflow out off value h1
  · by_cases h2 : out.val.length < off.val + value.val.length
    · simp only [h1, h2, ↓reduceIte, Interface.Outcome]
      exact t.panic out off value (by omega) h2
    · simp only [h1, h2, ↓reduceIte, Interface.Outcome]
      obtain ⟨out', hput, hw⟩ := h.put out off value (by omega)
      exact ⟨out', hput, hw⟩

/-- Inside the premise, `putTotal` is the output with the value's bytes at `off`. -/
theorem putTotal_of_le {out value : List Std.U8} {off : Nat}
    (h : off + value.length ≤ out.length) (hm : out.length ≤ Usize.max) :
    putTotal out off value = .ok (out.take off ++ value ++ out.drop (off + value.length)) := by
  unfold putTotal
  have h1 : ¬ Usize.max < off + value.length := by omega
  have h2 : ¬ out.length < off + value.length := by omega
  simp only [h1, h2, ↓reduceIte]

/-- A writer's result `x` of `n` bytes at `off` into `out` on every input: the overflow stop when
    `off + n` is above `usize::MAX`, the slice index panic when it is past the output's length,
    and otherwise an output equal to `out` but for `n` bytes at `off` whose little-endian value
    is `v`. -/
def NumOutcome (n v : Nat) (out : Slice Std.U8) (off : Std.Usize) (x : Result (Slice Std.U8)) :
    Prop :=
  if Usize.max < off.val + n then x = fail .integerOverflow
  else if out.val.length < off.val + n then x = fail .panic
  else ∃ out', x = ok out' ∧ WritesNum out out' off n v

/-- A writer's `NumOutcome` from the outcome of `put` on bytes `w` of length `n` and value `v`. -/
theorem numOutcome_of_put {n v : Nat} {out : Slice Std.U8} {off : Std.Usize}
    {x : Result (Slice Std.U8)} (w : List Std.U8) (hn : w.length = n) (hv : leNum w = v)
    (hx : Interface.Outcome (fun s : Slice Std.U8 => s.val) x (putTotal out.val off.val w)) :
    NumOutcome n v out off x := by
  subst hn
  unfold NumOutcome
  unfold putTotal at hx
  by_cases h1 : Usize.max < off.val + w.length
  · simp only [h1, ↓reduceIte, Interface.Outcome] at hx ⊢
    exact hx
  · by_cases h2 : out.val.length < off.val + w.length
    · simp only [h1, h2, ↓reduceIte, Interface.Outcome] at hx ⊢
      exact hx
    · simp only [h1, h2, ↓reduceIte, Interface.Outcome] at hx ⊢
      obtain ⟨out', hput, hval⟩ := hx
      exact ⟨out', hput, w, rfl, hv, hval⟩

/-- Inside the premise, `NumOutcome` is the statement of a write of `n` bytes of value `v`. -/
theorem NumOutcome.of_le {n v : Nat} {out : Slice Std.U8} {off : Std.Usize}
    {x : Result (Slice Std.U8)} (hx : NumOutcome n v out off x)
    (h : off.val + n ≤ out.val.length) :
    ∃ out', x = ok out' ∧ WritesNum out out' off n v := by
  have hm : out.val.length ≤ Usize.max := out.property
  unfold NumOutcome at hx
  have h1 : ¬ Usize.max < off.val + n := by omega
  have h2 : ¬ out.val.length < off.val + n := by omega
  simp only [h1, h2, ↓reduceIte] at hx
  exact hx

/-- The six fixed-width writers on every input: 2, 4, 4, 8, 8 and 16 bytes whose little-endian
    value is the value written, its two's complement bits for `i32` and `i64`. -/
structure WritersTotal (m : Interface.Codec.Model) : Prop where
  put_u16 : ∀ (out : Slice Std.U8) (off : Std.Usize) (v : Std.U16),
    NumOutcome 2 v.val out off (m.put_u16 out off v)
  put_u32 : ∀ (out : Slice Std.U8) (off : Std.Usize) (v : Std.U32),
    NumOutcome 4 v.val out off (m.put_u32 out off v)
  put_i32 : ∀ (out : Slice Std.U8) (off : Std.Usize) (v : Std.I32),
    NumOutcome 4 v.bv.toNat out off (m.put_i32 out off v)
  put_u64 : ∀ (out : Slice Std.U8) (off : Std.Usize) (v : Std.U64),
    NumOutcome 8 v.val out off (m.put_u64 out off v)
  put_i64 : ∀ (out : Slice Std.U8) (off : Std.Usize) (v : Std.I64),
    NumOutcome 8 v.bv.toNat out off (m.put_i64 out off v)
  put_u128 : ∀ (out : Slice Std.U8) (off : Std.Usize) (v : Std.U128),
    NumOutcome 16 v.val out off (m.put_u128 out off v)

/-- Witness: one byte written at offset 1 of a two-byte output. -/
theorem putTotal_witness : putTotal [0#u8, 0#u8] 1 [1#u8] = .ok [0#u8, 1#u8] := by
  have h := usize_max_ge
  rw [putTotal_of_le (by simp) (by simp; omega)]
  rfl

/-- Witness: an empty value at an offset equal to the output's length leaves the output. -/
theorem putTotal_empty_end : putTotal [0#u8, 0#u8] 2 [] = .ok [0#u8, 0#u8] := by
  have h := usize_max_ge
  rw [putTotal_of_le (by simp) (by simp; omega)]
  rfl

/-- Negative control: one byte at offset 2 of a two-byte output is the slice index panic. -/
theorem putTotal_panic : putTotal [0#u8, 0#u8] 2 [1#u8] = .error .panic := by
  have h := usize_max_ge
  unfold putTotal
  have h1 : ¬ Usize.max < 2 + [1#u8].length := by simp; omega
  have h2 : [0#u8, 0#u8].length < 2 + [1#u8].length := by simp
  simp only [h1, h2, ↓reduceIte]

/-- Negative control: one byte at offset `usize::MAX` is the overflow stop. -/
theorem putTotal_overflow (out : List Std.U8) :
    putTotal out Usize.max [1#u8] = .error .integerOverflow := by
  unfold putTotal
  have h1 : Usize.max < Usize.max + [1#u8].length := by simp
  simp only [h1, ↓reduceIte]

end Interface.MatcherPutTotal
