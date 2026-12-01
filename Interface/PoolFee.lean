/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic

/-!
# Interface of the extracted Open fee of `accounting/position.rs`

Interface of the extracted Open fee of `accounting/position.rs`, CANDIDATE programs/engine at
commit c28dc4d3: `candidate_open_pool_fee`. The allocation and result types are abstract, read
through their atom fields; what a successful call does to those fields is stated.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.PoolFee

/-- The extracted function, its two account types and the fields read from them: the trader's
    free atoms, the pool backing, the fee claims and the creator share (bps) of the input; the
    same three balances, the debit, the protocol and creator atoms and the charge (quote e6) of
    the result. -/
structure Model where
  E : Type
  Alloc : Type
  Out : Type
  freeIn : Alloc → Std.U64
  backingIn : Alloc → Std.U64
  claimsIn : Alloc → Std.U64
  creatorShare : Alloc → Std.U16
  freeOut : Out → Std.U64
  backingOut : Out → Std.U64
  claimsOut : Out → Std.U64
  debit : Out → Std.U64
  protocol : Out → Std.U64
  creator : Out → Std.U64
  feeQuote : Out → Std.U64
  pool_fee : Alloc → Std.U64 → Std.U64 → Std.U16 → Std.U16 → Std.U128 → Std.U128 → Std.U8 →
    Result (core.result.Result Out E)

/-- When `candidate_open_pool_fee a n c tf ps plo phi dec` returns `r`, for a notional `n`, a pool
    cost `c`, a trader fee rate `tf` (centi-bps) and a protocol share `ps` (bps): the trader's
    free atoms pay the debit; the debit goes to the pool backing and to the protocol and creator
    claims; the charge is the trader fee plus the pool cost; the protocol and creator atoms are 0
    unless their share of the trader fee is not 0. -/
structure Refines (m : Model) : Prop where
  pool_fee : ∀ a n c tf ps plo phi dec r, m.pool_fee a n c tf ps plo phi dec = ok (.Ok r) →
    (m.freeOut r).val + (m.debit r).val = (m.freeIn a).val ∧
    (m.protocol r).val + (m.creator r).val ≤ (m.debit r).val ∧
    (m.backingOut r).val + (m.protocol r).val + (m.creator r).val =
      (m.backingIn a).val + (m.debit r).val ∧
    (m.claimsOut r).val = (m.claimsIn a).val + (m.protocol r).val + (m.creator r).val ∧
    (m.feeQuote r).val = n.val * tf.val / 1000000 + c.val ∧
    ((m.protocol r).val = 0 ∨ n.val * tf.val / 1000000 * ps.val / 10000 ≠ 0) ∧
    ((m.creator r).val = 0 ∨ n.val * tf.val / 1000000 * (m.creatorShare a).val / 10000 ≠ 0)

end Interface.PoolFee
