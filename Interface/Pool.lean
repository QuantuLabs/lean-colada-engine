/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.PoolM
public import Spec.PoolFeeM
public import Spec.PoolCountM

/-!
# Interface of the LP pool functions of `accounting/pool.rs` and the free-atoms reading

Interface of the extracted LP pool functions of `accounting/pool.rs` and of the free-atoms
reading of the margin account (`state/accounts.rs:393`), programs/engine at commit d8a4d29f:
`free_user_atoms_total`, `vnext_pool_add`, `vnext_pool_close`, `pool_lp_fee_claim_delta`,
`pending_pool_lp_position_fee_claim`, `checkpoint_pool_lp_position_fees` and the two
functions of the six-byte position count. The margin account and the LP position are abstract,
read through their fields; what each function returns is stated against `Spec/PoolM.lean`,
`Spec/PoolFeeM.lean` and `Spec/PoolCountM.lean`, an `EngineError` read as its code
(`Custom(n)` as `n`, the other variants as `2^32 + k`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Pool
open RealSpec.PoolM (PoolError Margin freeUserAtoms feeClaimDelta poolAdd poolClose)
open RealSpec.PoolFeeM (pendingClaim checkpointFees)
open RealSpec.PoolCountM (leValue COUNT_MAX)

/-- The `EngineError` code of each pool error: `InvalidArgument` is `2^32`, `InvalidAccountData`
    `2^32 + 2`, `ArithmeticOverflow` `2^32 + 3`; the other three are `Custom` of
    `ColadaError::Overflow` (12), `Underflow` (13) and `PoolMinimumOutNotMet` (103). -/
def poolCode : PoolError → Nat
  | .invalidArgument => 2 ^ 32
  | .invalidAccountData => 2 ^ 32 + 2
  | .arithmeticOverflow => 2 ^ 32 + 3
  | .overflow => 12
  | .underflow => 13
  | .minimumOutNotMet => 103

/-- The little-endian value of the six count bytes. -/
def countValue (raw : Array Std.U8 6#usize) : Nat := leValue (raw.val.map (·.val))

/-- The extracted functions, the error type `E` read through `code`, the margin account `MM`
    read as a `Margin` record (`closable`: active or settled), the result of an add (its margin
    account and minted shares) and the LP position (shares, pending claim, and the fee checkpoint
    as a number). -/
structure Model where
  E : Type
  code : E → Nat
  MM : Type
  margin : MM → Margin
  closable : MM → Bool
  AddOut : Type
  addMargin : AddOut → MM
  minted : AddOut → Std.U64
  Pos : Type
  shares : Pos → Std.U64
  pending : Pos → Std.U64
  checkpoint : Pos → Nat
  free_user_atoms_total : MM → Std.U64 → Result (core.result.Result Std.U64 E)
  vnext_pool_add : MM → Std.U64 → Std.U64 → Std.U64 → Std.U64 →
    Result (core.result.Result AddOut E)
  vnext_pool_close : MM → Std.U64 → Result (core.result.Result MM E)
  pool_lp_fee_claim_delta : Std.U64 → Std.U128 → Result (core.result.Result Std.U64 E)
  pending_pool_lp_position_fee_claim : Pos → Std.U128 → Result (core.result.Result Std.U64 E)
  checkpoint_pool_lp_position_fees : Pos → Std.U128 →
    Result (core.result.Result Std.U64 E × Pos)
  decode_count : Array Std.U8 6#usize → Result (core.result.Result Std.U64 E)
  encode_count : Std.U64 → Result (core.result.Result (Array Std.U8 6#usize) E)

/-- On every input, each function returns (no panic, no failed arithmetic check) and its Rust
    result reads as the specification of the same name; the checkpoint also writes the new
    checkpoint and pending claim of the specification and keeps the shares; the count decoder
    always answers the little-endian value of its six bytes; the encoder answers `Overflow` above
    `COUNT_MAX = 2^48 − 1` and otherwise six bytes whose value is the count. -/
structure Refines (m : Model) : Prop where
  free_user_atoms_total : ∀ a v, Interface.Refines m.code (m.free_user_atoms_total a v) (·.val)
    ((freeUserAtoms (m.margin a) v.val).mapError poolCode)
  vnext_pool_add : ∀ a c s mo d, Interface.Refines m.code (m.vnext_pool_add a c s mo d)
    (fun k => (m.margin (m.addMargin k), (m.minted k).val))
    ((poolAdd (m.margin a) c.val s.val mo.val d.val).mapError poolCode)
  vnext_pool_close : ∀ a pf, Interface.Refines m.code (m.vnext_pool_close a pf) m.margin
    ((poolClose (m.margin a) (m.closable a) pf.val).mapError poolCode)
  pool_lp_fee_claim_delta : ∀ sh d,
    Interface.Refines m.code (m.pool_lp_fee_claim_delta sh d) (·.val)
      ((feeClaimDelta sh.val d.val).mapError poolCode)
  pending_claim : ∀ p acc,
    Interface.Refines m.code (m.pending_pool_lp_position_fee_claim p acc) (·.val)
      ((pendingClaim (m.shares p).val (m.pending p).val (m.checkpoint p) acc.val).mapError
        poolCode)
  checkpoint_fees : ∀ p acc, ∃ r k, m.checkpoint_pool_lp_position_fees p acc = ok (r, k) ∧
    Interface.readR m.code (·.val) r =
      (checkpointFees (m.shares p).val (m.pending p).val (m.checkpoint p) acc.val).1.mapError
        poolCode ∧
    m.checkpoint k =
      (checkpointFees (m.shares p).val (m.pending p).val (m.checkpoint p) acc.val).2.1 ∧
    (m.pending k).val =
      (checkpointFees (m.shares p).val (m.pending p).val (m.checkpoint p) acc.val).2.2 ∧
    m.shares k = m.shares p
  decode_count : ∀ raw, ∃ w, m.decode_count raw = ok (.Ok w) ∧ w.val = countValue raw
  encode_refused : ∀ v, COUNT_MAX < v.val → ∃ e, m.encode_count v = ok (.Err e) ∧ m.code e = 12
  encode_value : ∀ v, v.val ≤ COUNT_MAX →
    ∃ raw, m.encode_count v = ok (.Ok raw) ∧ countValue raw = v.val

end Interface.Pool
