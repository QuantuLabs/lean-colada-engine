/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

import Spec.Quote

/-!
# Specification of `degraded_quote`

Hand-written specification of `degraded_quote`, `programs/engine/src/quote/execution.rs`
(commit 8f7606dd), built from the quote and closeout-bound specifications of `RealSpec.Quote`.
Nothing here is extracted.
-/

namespace RealSpec.QuoteDegraded
open RealSpec.Quote

/-- `degraded_quote` (execution.rs:336): the parent quote at the carried price, saturating, any
    refusal reported as `VNextArithmetic` (58); then the closeout bound at the carried price with
    the quote's next inventory skew and oracle premium, and the quote's spread and execution
    price, its refusal code kept. The specification of `degraded_quote` at commit 8f7606dd; no
    public statement uses it (the statements of `Interface.Quote` use
    `RealSpec.QuoteM.degradedQuoteQ32`). -/
def degradedQuote (m : Market) (carried depth : Nat) (skew prem : Int) (vol : Nat) (delta : Int) :
    Except Nat (Quote × Nat) :=
  match quoteExecution m ⟨carried, depth, skew, prem, vol⟩ delta true with
  | .error _ => .error 58
  | .ok q =>
    match maxAbsBound m ⟨carried, depth, q.nextSkew, q.nextPrem, vol⟩
        (some (q.totalSpread, q.execPrice)) true with
    | .error e => .error e
    | .ok b => .ok (q, b)

end RealSpec.QuoteDegraded
