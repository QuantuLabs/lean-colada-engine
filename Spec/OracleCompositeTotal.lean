/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OracleComposite
public import Spec.Stop

/-!
# The composite specifications on every input

`Spec/OracleComposite.lean` states `Layout::row`, `Layout::ring_at`, `membership_len`, the checked
readers `a32`, `u16a`, `u64a`, `u128a` and `facts` (`oracle/composite.rs` :33, :37, :56, :81–95,
:193 under programs/engine/src, program commit 5b65de6c) as natural-number functions that also
answer where the Rust stops: an offset above `usize::MAX` (`row`, `ringAt`), an end offset
`off + n` above `usize::MAX` (`readAt`), and default zero reads past the end of the data
(`membershipLen`, `facts`). The `…Total` functions answer the stop on those inputs and the
existing specification on the others; `usizeMax` is the largest `usize`, a parameter (the
specification carries no machine width). Each `…Total_of_…` theorem states the agreement with the
existing specification inside its premise, and each `…Total_stop` theorem the stop outside it.
Nothing extracted.
-/

@[expose] public section

namespace RealSpec.OracleComposite

/-- `Layout::row` on every input: the row start, or an overflow stop when it is above
    `usizeMax`. -/
def rowTotal (usizeMax : Nat) (l : Layout) (r : Nat) : Except Stop Nat :=
  if row l r ≤ usizeMax then .ok (row l r) else .error .integerOverflow

/-- `Layout::ring_at` on every input: the ring start, or an overflow stop when it is above
    `usizeMax`. -/
def ringAtTotal (usizeMax : Nat) (l : Layout) (r : Nat) : Except Stop Nat :=
  if ringAt l r ≤ usizeMax then .ok (ringAt l r) else .error .integerOverflow

/-- `membership_len` on every input: `membershipLen`, or an index stop on fewer than 16 bytes
    (the Rust reads byte 15 first). -/
def membershipLenTotal (d : List Nat) : Except Stop Nat :=
  if 16 ≤ d.length then .ok (membershipLen d) else .error .arrayOutOfBounds

/-- A checked reader of the `n` bytes at `off` on every input: `readAt`, or an overflow stop when
    the end offset `off + n` is above `usizeMax` (the Rust adds before it reads). -/
def readAtTotal {V : Type} (usizeMax : Nat) (f : List Nat → V) (x : List Nat) (off n : Nat) :
    Except Stop (Except Nat V) :=
  if off + n ≤ usizeMax then .ok (readAt f x off n) else .error .integerOverflow

/-- `facts` on every input: `facts`, or an index stop when the account is shorter than the bytes
    it reads (`factsLen`). -/
def factsTotal (s : List Nat) : Except Stop (List Nat) :=
  if factsLen s ≤ s.length then .ok (facts s) else .error .arrayOutOfBounds

theorem rowTotal_of_le {usizeMax : Nat} {l : Layout} {r : Nat} (h : row l r ≤ usizeMax) :
    rowTotal usizeMax l r = .ok (row l r) := by
  simp only [rowTotal, h, ↓reduceIte]

theorem rowTotal_stop {usizeMax : Nat} {l : Layout} {r : Nat} (h : usizeMax < row l r) :
    rowTotal usizeMax l r = .error .integerOverflow := by
  simp only [rowTotal, show ¬ row l r ≤ usizeMax by omega, ↓reduceIte]

theorem ringAtTotal_of_le {usizeMax : Nat} {l : Layout} {r : Nat}
    (h : ringAt l r ≤ usizeMax) : ringAtTotal usizeMax l r = .ok (ringAt l r) := by
  simp only [ringAtTotal, h, ↓reduceIte]

theorem ringAtTotal_stop {usizeMax : Nat} {l : Layout} {r : Nat} (h : usizeMax < ringAt l r) :
    ringAtTotal usizeMax l r = .error .integerOverflow := by
  simp only [ringAtTotal, show ¬ ringAt l r ≤ usizeMax by omega, ↓reduceIte]

theorem membershipLenTotal_of_le {d : List Nat} (h : 16 ≤ d.length) :
    membershipLenTotal d = .ok (membershipLen d) := by
  simp only [membershipLenTotal, h, ↓reduceIte]

theorem membershipLenTotal_stop {d : List Nat} (h : d.length < 16) :
    membershipLenTotal d = .error .arrayOutOfBounds := by
  simp only [membershipLenTotal, show ¬ 16 ≤ d.length by omega, ↓reduceIte]

theorem readAtTotal_of_le {V : Type} {usizeMax : Nat} {f : List Nat → V} {x : List Nat}
    {off n : Nat} (h : off + n ≤ usizeMax) :
    readAtTotal usizeMax f x off n = .ok (readAt f x off n) := by
  simp only [readAtTotal, h, ↓reduceIte]

theorem readAtTotal_stop {V : Type} {usizeMax : Nat} {f : List Nat → V} {x : List Nat}
    {off n : Nat} (h : usizeMax < off + n) :
    readAtTotal usizeMax f x off n = .error .integerOverflow := by
  simp only [readAtTotal, show ¬ off + n ≤ usizeMax by omega, ↓reduceIte]

theorem factsTotal_of_le {s : List Nat} (h : factsLen s ≤ s.length) :
    factsTotal s = .ok (facts s) := by
  simp only [factsTotal, h, ↓reduceIte]

theorem factsTotal_stop {s : List Nat} (h : s.length < factsLen s) :
    factsTotal s = .error .arrayOutOfBounds := by
  simp only [factsTotal, show ¬ factsLen s ≤ s.length by omega, ↓reduceIte]

/-- On the empty descriptor the existing specification answers 4 and the total one the index
    stop of the Rust's read of byte 15. -/
theorem membershipLenTotal_empty :
    membershipLen [] = 4 ∧ membershipLenTotal [] = .error .arrayOutOfBounds :=
  ⟨rfl, rfl⟩

/-- On sixteen zero bytes both answer 4. -/
theorem membershipLenTotal_zeros :
    membershipLenTotal (List.replicate 16 0) = .ok 4 :=
  rfl

/-- On the empty account the existing `facts` answers eleven zeros, the total one the index
    stop of the Rust's read of byte 248. -/
theorem factsTotal_empty : factsTotal [] = .error .arrayOutOfBounds :=
  rfl

end RealSpec.OracleComposite
