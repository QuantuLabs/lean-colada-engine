/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.RouteGeneration

/-!
# Headline theorem on the extracted `oracle::route::generation`

Headline theorem on the extracted `oracle::route::generation`, from `Interface.RouteGeneration`.

The theorems take the `Refines` statements of `Interface.RouteGeneration` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.RouteGeneration
open Interface Interface.RouteGeneration

/-- `generation` returns the 8 bytes at 512..520 when the account has at least 520 bytes, and
    `InvalidAccountData` when it is shorter; it never panics. -/
theorem generation_bytes {m : Model} (h : Refines m) (x : Slice Std.U8) :
    (520 ≤ x.val.length →
      ∃ s, m.generation x = ok (.Ok s) ∧ s.val = x.val.slice 512 520) ∧
    (x.val.length < 520 →
      ∃ e, m.generation x = ok (.Err e) ∧ m.code e = INVALID_ACCOUNT_DATA) :=
  ⟨fun hl => (h.generation x).fits hl, fun hs => (h.generation x).short hs⟩

end Headline.RouteGeneration
