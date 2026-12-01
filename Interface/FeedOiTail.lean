/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.FeedOiTail
public import Aeneas.Std.Array

/-!
# Interface of the extracted `FeedOiAccount::reserved_tail_is_zero`

Interface of the extracted `FeedOiAccount::reserved_tail_is_zero` (state/feed_oi.rs:43),
programs/engine at the program candidate d8a4d29f. The feed account is abstract, read through its
40 reserved bytes (`reserved`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.FeedOiTail

/-- The extracted function; `FO` is the feed account type and `reserved` its field `reserved`. -/
structure Model where
  FO : Type
  reserved : FO → Array Std.U8 40#usize
  reserved_tail_is_zero : FO → Result Bool

/-- The statement: `reserved_tail_is_zero` returns (never panics) `Spec.FeedOiTail.tailIsZero` of
    the byte values of the account's reserved bytes. -/
structure Refines (m : Model) : Prop where
  tail : ∀ f, m.reserved_tail_is_zero f =
    ok (Spec.FeedOiTail.tailIsZero ((m.reserved f).val.map (·.val)))

end Interface.FeedOiTail
