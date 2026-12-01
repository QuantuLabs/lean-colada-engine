/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.PoolFee

/-!
# Interface of the two callers of the Open fee in `accounting/position.rs`

Interface of the two callers of the Open fee in `accounting/position.rs`, CANDIDATE
programs/engine at commit c28dc4d3: `candidate_open_allocation_with_pool_fee` (position.rs:103)
and `candidate_increase_allocation_with_pool_fee` (position.rs:190). What a successful call
returns is what `candidate_open_pool_fee` returns on an allocation candidate, so the statements
of `Interface.PoolFee` apply to it.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.PoolFeeCallers

/-- The Open fee model, the two callers, `candidate_open_allocation`, and the margin, trader bucket
    and position types they take. -/
structure Model extends Interface.PoolFee.Model where
  G : Type
  T : Type
  P : Type
  open_allocation : G → T → Std.U64 → Std.U64 → Result (core.result.Result Alloc E)
  open_with_fee : G → T → Std.U64 → Std.U64 → Std.U64 → Std.U64 → Std.U16 → Std.U16 →
    Std.U128 → Std.U128 → Std.U8 → Result (core.result.Result Out E)
  increase_with_fee : G → T → P → Std.U64 → Std.U64 → Std.U64 → Std.U64 → Std.U16 → Std.U16 →
    Std.U128 → Std.U128 → Std.U8 → Result (core.result.Result Out E)

/-- When a caller returns `r`: the Open fee returned `r` on an allocation candidate, with the same
    notional, pool cost, rates, price bounds and decimals; for an Open, that candidate is the one
    `candidate_open_allocation` returned on the same accounts. -/
structure Refines (m : Model) : Prop where
  open_with_fee : ∀ g t vault alloc n c tf ps plo phi dec r,
    m.open_with_fee g t vault alloc n c tf ps plo phi dec = ok (.Ok r) →
    ∃ a, m.open_allocation g t vault alloc = ok (.Ok a) ∧
      m.pool_fee a n c tf ps plo phi dec = ok (.Ok r)
  increase_with_fee : ∀ g t p vault alloc n c tf ps plo phi dec r,
    m.increase_with_fee g t p vault alloc n c tf ps plo phi dec = ok (.Ok r) →
    ∃ a, m.pool_fee a n c tf ps plo phi dec = ok (.Ok r)

end Interface.PoolFeeCallers
