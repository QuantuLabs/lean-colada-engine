/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OracleFrontier
public import Spec.Stop

/-!
# The frontier readers and checks on every input

`Spec/OracleFrontier.lean` states the readers `u16a`, `u32a`, `u64a` and the checks `validate_f1`,
`validate_o1` (`oracle/frontier.rs` :19, :21, :23, :84, :122 under programs/engine/src, program
commit 5b65de6c) with default zero reads past the end of the data, where the Rust stops. The
`…Total` functions answer, for every input, the existing specification inside its premise and
otherwise what the Rust does: the first read past the end stops it (an element index stops with
an index stop, a range index `&d[a..b]` with a range stop, the addition `a + 8` of `u64a` above
`usizeMax` with an overflow stop), unless a rule checked before that read refuses. `usizeMax` is
the largest `usize`, a parameter. Each `…Total_of_le` theorem states the agreement inside the
premise. Nothing extracted.
-/

@[expose] public section

namespace RealSpec.OracleFrontier

/-- `u16a` on every input: `u16`, or an index stop when the 2 bytes pass the end. -/
def u16Total (l : List Nat) (a : Nat) : Except Stop Nat :=
  if a + 2 ≤ l.length then .ok (u16 l a) else .error .arrayOutOfBounds

/-- `u32a` on every input: `u32`, or an index stop when the 4 bytes pass the end. -/
def u32Total (l : List Nat) (a : Nat) : Except Stop Nat :=
  if a + 4 ≤ l.length then .ok (u32 l a) else .error .arrayOutOfBounds

/-- `u64a` on every input: an overflow stop when `a + 8` is above `usizeMax`, a range stop when
    the 8 bytes pass the end, `u64` otherwise. -/
def u64Total (usizeMax : Nat) (l : List Nat) (a : Nat) : Except Stop Nat :=
  if usizeMax < a + 8 then .error .integerOverflow
  else if a + 8 ≤ l.length then .ok (u64 l a) else .error .panic

/-- `validate_f1` on every input: `validateF1` on at least 253 bytes. Below: an index stop at
    byte 187 on at most 187 bytes; then the rules `reserved`, `eligibility-code` and `count`
    (byte 185 outside 1 to 5) in the order of the code; an index stop at byte 252 otherwise. -/
def validateF1Total (l : List Nat) : Except Stop (Except Rule Unit) :=
  if 253 ≤ l.length then .ok (validateF1 l)
  else if l.length ≤ 187 then .error .arrayOutOfBounds
  else if l[187]! ≠ 0 then .ok (.error .reserved)
  else if 1 < l[186]! then .ok (.error .eligibilityCode)
  else if ¬ (1 ≤ l[185]! ∧ l[185]! ≤ 5) then .ok (.error .count)
  else .error .arrayOutOfBounds

/-- `validate_o1` on every input: `validateO1` on at least 430 bytes. Below, the reads of the
    code in order, each stopping when past the end, and the two rules they feed: the range
    `156..164` (range stop below 164 bytes), the range `174..184` (range stop below 184 bytes),
    bytes 186 and 187 (index stops), `reserved` when one of them is not zero; byte 185 and byte
    252 (index stop), `count` when one is not 1; an index stop at byte 429 otherwise. -/
def validateO1Total (l : List Nat) : Except Stop (Except Rule Unit) :=
  if 430 ≤ l.length then .ok (validateO1 l)
  else if l.length < 164 then .error .panic
  else if zero (range l 156 164) = false then .ok (.error .reserved)
  else if l.length < 184 then .error .panic
  else if zero (range l 174 184) = false then .ok (.error .reserved)
  else if l.length ≤ 186 then .error .arrayOutOfBounds
  else if l[186]! ≠ 0 then .ok (.error .reserved)
  else if l.length ≤ 187 then .error .arrayOutOfBounds
  else if l[187]! ≠ 0 then .ok (.error .reserved)
  else if l[185]! ≠ 1 then .ok (.error .count)
  else if l.length ≤ 252 then .error .arrayOutOfBounds
  else if l[252]! ≠ 1 then .ok (.error .count)
  else .error .arrayOutOfBounds

theorem u16Total_of_le {l : List Nat} {a : Nat} (h : a + 2 ≤ l.length) :
    u16Total l a = .ok (u16 l a) := by
  simp only [u16Total, h, ↓reduceIte]

theorem u32Total_of_le {l : List Nat} {a : Nat} (h : a + 4 ≤ l.length) :
    u32Total l a = .ok (u32 l a) := by
  simp only [u32Total, h, ↓reduceIte]

theorem u64Total_of_le {usizeMax : Nat} {l : List Nat} {a : Nat} (h : a + 8 ≤ l.length)
    (hm : l.length ≤ usizeMax) : u64Total usizeMax l a = .ok (u64 l a) := by
  simp only [u64Total, show ¬ usizeMax < a + 8 by omega, h, ↓reduceIte]

theorem validateF1Total_of_le {l : List Nat} (h : 253 ≤ l.length) :
    validateF1Total l = .ok (validateF1 l) := by
  simp only [validateF1Total, h, ↓reduceIte]

theorem validateO1Total_of_le {l : List Nat} (h : 430 ≤ l.length) :
    validateO1Total l = .ok (validateO1 l) := by
  simp only [validateO1Total, h, ↓reduceIte]

/-- On the empty data the existing `u16` answers 0, the total one the index stop. -/
theorem u16Total_empty : u16 [] 0 = 0 ∧ u16Total [] 0 = .error .arrayOutOfBounds :=
  ⟨rfl, rfl⟩

/-- On the empty snapshot the total answer is the index stop of the Rust's read of byte 187
    (`validateF1` answers `count` there, through its default zero reads). -/
theorem validateF1Total_empty : validateF1Total [] = .error .arrayOutOfBounds :=
  rfl

set_option maxRecDepth 4000 in
/-- On 200 zero bytes both answer `count`: byte 185 is 0, outside 1 to 5. -/
theorem validateF1Total_zeros200 :
    validateF1Total (List.replicate 200 0) = .ok (.error .count) :=
  rfl

/-- On the empty snapshot the total answer is the range stop of the Rust's slice `156..164`
    (`validateO1` answers `count` there, through its default zero reads). -/
theorem validateO1Total_empty : validateO1Total [] = .error .panic :=
  rfl

end RealSpec.OracleFrontier
