/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Exposure
public import Interface.Stop

/-!
# The beta-limit readers on every input

`Interface.Exposure.Refines` states `read_beta_limit_raw` (`exposure.rs:9` under
programs/engine/src, program commit 5b65de6c) and `beta_limit_quote_e6` (`:23`) when the three
bytes at the offset are inside the slice (`offset + 2 < length`). `Stops` states them on every
other input: the translation's index failure (`arrayOutOfBounds`, Rust's index panic) at the
first byte past the end; no offset addition overflows first, a slice holding at most
`usize::MAX` bytes. `readBetaTotal` and `betaLimitTotal` give the answer on every input;
`read_beta_limit_raw_total` and `beta_limit_total` join the two statements into one.

No extracted body: the extracted code and the proof of `Stops` are kept outside this
repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.ExposureReadTotal
open Interface.Exposure (Model bytes3)
open RealSpec.ExposureRiskM (betaLimit)

/-- `read_beta_limit_raw` on every input: the little-endian value of the three bytes at `o`
    when they are inside the slice, the index failure otherwise. -/
def readBetaTotal (s : Slice Std.U8) (o : Nat) : Except RealSpec.Stop Nat :=
  if o + 2 < s.val.length then .ok (bytes3 s o) else .error .arrayOutOfBounds

/-- `beta_limit_quote_e6` on every input: `betaLimit` of the three bytes at `o` when they are
    inside the slice, the index failure otherwise. -/
def betaLimitTotal (s : Slice Std.U8) (o start : Nat) : Except RealSpec.Stop (Option Nat) :=
  if o + 2 < s.val.length then .ok (betaLimit (bytes3 s o) start) else .error .arrayOutOfBounds

/-- The outcome of the two readers outside the premise of `Refines`: a slice that ends at or
    before `offset + 2` fails with `arrayOutOfBounds`. -/
structure Stops (m : Model) : Prop where
  read_beta_limit_raw : ∀ (s : Slice Std.U8) (o : Std.Usize), s.val.length ≤ o.val + 2 →
    m.read_beta_limit_raw s o = fail .arrayOutOfBounds
  beta_limit : ∀ (s : Slice Std.U8) (o : Std.Usize) (start : Std.U32),
    s.val.length ≤ o.val + 2 → m.beta_limit_quote_e6 s o start = fail .arrayOutOfBounds

/-- `read_beta_limit_raw` on every input: the outcome of `readBetaTotal`. -/
theorem read_beta_limit_raw_total {m : Model} (h : Interface.Exposure.Refines m) (t : Stops m)
    (s : Slice Std.U8) (o : Std.Usize) :
    Interface.Outcome (fun r : Std.U32 => r.val) (m.read_beta_limit_raw s o)
      (readBetaTotal s o.val) := by
  unfold readBetaTotal
  by_cases hl : o.val + 2 < s.val.length
  · simp only [hl, ↓reduceIte, Interface.Outcome]
    exact h.read_beta_limit_raw s o hl
  · simp only [hl, ↓reduceIte, Interface.Outcome]
    exact t.read_beta_limit_raw s o (by omega)

/-- `beta_limit_quote_e6` on every input: the outcome of `betaLimitTotal`. -/
theorem beta_limit_total {m : Model} (h : Interface.Exposure.Refines m) (t : Stops m)
    (s : Slice Std.U8) (o : Std.Usize) (start : Std.U32) :
    Interface.Outcome (fun r : Option Std.U64 => r.map (·.val)) (m.beta_limit_quote_e6 s o start)
      (betaLimitTotal s o.val start.val) := by
  unfold betaLimitTotal
  by_cases hl : o.val + 2 < s.val.length
  · simp only [hl, ↓reduceIte, Interface.Outcome]
    exact h.beta_limit s o start hl
  · simp only [hl, ↓reduceIte, Interface.Outcome]
    exact t.beta_limit s o start (by omega)

/-- Witness: on a slice of at least three bytes, the value at offset 0 is read. -/
theorem readBetaTotal_witness (s : Slice Std.U8) (h : 3 ≤ s.val.length) :
    readBetaTotal s 0 = .ok (bytes3 s 0) := by
  unfold readBetaTotal
  have h' : 0 + 2 < s.val.length := by omega
  simp only [h', ↓reduceIte]

/-- Negative control: on a slice of at most two bytes, the read at offset 0 stops. -/
theorem readBetaTotal_short (s : Slice Std.U8) (h : s.val.length ≤ 2) :
    readBetaTotal s 0 = .error .arrayOutOfBounds := by
  unfold readBetaTotal
  have h' : ¬ 0 + 2 < s.val.length := by omega
  simp only [h', ↓reduceIte]

end Interface.ExposureReadTotal
