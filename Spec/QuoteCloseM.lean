/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of `cached_close_revision_contract` (module copy)

Hand-written specification of `cached_close_revision_contract`,
`programs/engine/src/quote/execution.rs` (commit 006d4f53), on natural numbers. Nothing here is
extracted.

A hand-written model: `Interface.QuoteExecution` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.QuoteCloseM

/-- `cached_close_revision_contract` (execution.rs:259): the result revisions equal the observed
    ones; unless the parent is native, observed revision 0 is at least the requested one and
    revision 1 equals it; unless the collateral is native, observed revision 2 is at least the
    requested one. Each argument is a triple of revisions. -/
def cachedCloseRevision (r o q : Nat × Nat × Nat) (parentNative collateralNative : Bool) : Bool :=
  decide (r = o) && ((parentNative || (decide (q.1 ≤ o.1) && decide (o.2.1 = q.2.1))) &&
    (collateralNative || decide (q.2.2 ≤ o.2.2)))

end RealSpec.QuoteCloseM
