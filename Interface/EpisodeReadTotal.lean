/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.EpisodeCodec
public import Interface.Stop

/-!
# The episode reader `read_array` on every input

`Interface.EpisodeCodec.Refines.read_array` states `read_array` (`state/episode.rs:127` under
programs/engine/src, program commit 5b65de6c) when `offset + 32` is at most `usize::MAX`: the
32 bytes at the offset when they are inside the input, `InvalidAccountData` otherwise. `Stops`
states it on every other input: the checked `usize` addition `offset + 32` fails with
`integerOverflow`. `readArrayTotal` gives the answer on every input and `read_array_total` joins
the two statements into one.

No extracted body: the extracted code and the proof of `Stops` are kept outside this
repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.EpisodeReadTotal
open Interface.EpisodeCodec (Model)

/-- `read_array` on every input: the 32 bytes at `off` when they are inside the input,
    `InvalidAccountData` when they are not, and the overflow stop when `off + 32` is above
    `usize::MAX`. -/
def readArrayTotal (input : Slice Std.U8) (off : Nat) :
    Except RealSpec.Stop (Except Nat (List Std.U8)) :=
  if off + 32 ≤ Usize.max then
    .ok (if off + 32 ≤ input.val.length then .ok (id (input.val.slice off (off + 32)))
      else .error Spec.EpisodeCodec.INVALID_ACCOUNT_DATA)
  else .error .integerOverflow

/-- The outcome of `read_array` outside the premise of `Refines`: an offset with `offset + 32`
    above `usize::MAX` fails with `integerOverflow`. -/
structure Stops (m : Model) : Prop where
  read_array : ∀ (input : Slice Std.U8) (off : Std.Usize), Usize.max < off.val + 32 →
    m.read_array input off = fail .integerOverflow

/-- `read_array` on every input: the outcome of `readArrayTotal`, the Rust `Result` read with
    the bytes of the array and the error's code. -/
theorem read_array_total {m : Model} (h : Interface.EpisodeCodec.Refines m) (t : Stops m)
    (input : Slice Std.U8) (off : Std.Usize) :
    Interface.Outcome (Interface.readR m.code (fun a : Array Std.U8 32#usize => a.val))
      (m.read_array input off) (readArrayTotal input off.val) := by
  unfold readArrayTotal
  by_cases hp : off.val + 32 ≤ Usize.max
  · simp only [hp, ↓reduceIte]
    exact Interface.Outcome.of_refines (h.read_array input off hp)
  · simp only [hp, ↓reduceIte, Interface.Outcome]
    exact t.read_array input off (by omega)

/-- `usize::MAX` is at least `2^32 - 1`. -/
theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rw [Usize.max_def, Usize.numBits_def, UScalarTy.Usize_numBits_eq]
  have h : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
  omega

/-- Witness: an offset of 0 keeps `off + 32` inside `usize`. -/
theorem readArrayTotal_witness (input : Slice Std.U8) :
    readArrayTotal input 0 = .ok (if 0 + 32 ≤ input.val.length then
      .ok (id (input.val.slice 0 (0 + 32)))
      else .error Spec.EpisodeCodec.INVALID_ACCOUNT_DATA) := by
  unfold readArrayTotal
  have h : 0 + 32 ≤ Usize.max := by
    have := usize_max_ge
    omega
  simp only [h, ↓reduceIte]

/-- Negative control: an offset of `usize::MAX` stops. -/
theorem readArrayTotal_stop (input : Slice Std.U8) :
    readArrayTotal input Usize.max = .error .integerOverflow := by
  unfold readArrayTotal
  have h : ¬ Usize.max + 32 ≤ Usize.max := by omega
  simp only [h, ↓reduceIte]

end Interface.EpisodeReadTotal
