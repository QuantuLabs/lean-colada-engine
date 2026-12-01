/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.EmptyLiveBook

/-!
# Interface of `accounting::solvency::empty_live_book`

`accounting::solvency::empty_live_book` (solvency.rs:433 at the program's release tree 5b65de6c,
engine tree 35112c97): its signature as Aeneas gives it, and what it returns, stated against
`Spec/EmptyLiveBook.lean`. A solvency account is read as `Solv` of `Spec/LiveLiability.lean`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.EmptyLiveBook
open RealSpec.EmptyLiveBook (emptyLiveBook)

/-- The solvency account type `S`, read through `solv`, and the function. -/
structure Model where
  S : Type
  solv : S → RealSpec.LiveLiability.Solv
  empty_live_book : S → Result Bool

/-- On every account, `empty_live_book` returns (no panic) and answers `emptyLiveBook`. -/
structure Refines (m : Model) : Prop where
  empty_live_book : ∀ s, m.empty_live_book s = ok (emptyLiveBook (m.solv s))

end Interface.EmptyLiveBook
