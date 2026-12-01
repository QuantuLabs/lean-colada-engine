/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.FundingM

/-!
# Specification of `pnl::close_owner_delta` (module copy)

Hand-written specification of `pnl::close_owner_delta` (programs/engine/src/pnl.rs:73, commit
8f7606dd): the owner's quote delta when a position closes. Two paths:
- funded (`funded_loss` present): the funded net of `funded_net_and_capped`, then the change the
carried funding remainder makes to the funding leg, clamped to `[-allocated, entry notional]`;
- plain: the price profit of `price_pnl_for_quote_notional` plus the funding of
`funding_pnl_for_signed_size_values` with the carried remainder.
Built on the engine's funding specification (`ColadaEngine.Funding`: `fundedNet`, `fundingPnl`,
`pricePnl`, `rustClamp`). Integers only, nothing extracted.
Module copy of `Spec/PnlClose.lean` (namespace `RealSpec.PnlCloseM`, on `Spec/FundingM.lean`).

A hand-written model: `Interface.Pnl` states the equality of the extracted functions with it.
-/

@[expose] public section

namespace RealSpec.PnlCloseM
open ColadaEngineM ColadaEngineM.Funding

/-- Errors of `close_owner_delta`, by origin. -/
inductive CloseError where
  /-- refused by `funded_net_and_capped` (before `From<MathError> for EngineError`) -/
  | math (e : MathError)
  /-- refused by `funding_pnl_for_signed_size_values` or `price_pnl_for_quote_notional` -/
  | funding (e : FundingError)
  /-- `u64::try_from(funding_remainder)` refused -/
  | invalidAccountData
  /-- a checked `i128` sum left `i128` -/
  | arithmeticOverflow

/-- The position fields `close_owner_delta` reads. -/
structure Pos where
  /-- `signed_size_quote_e6` (`i64`) -/
  size : Int
  /-- `entry_price_parent_mantissa` (`u64`) -/
  entry : Nat
  /-- `entry_notional_quote_e6` (`u64`) -/
  notional : Nat
  /-- `funding_checkpoint` (`i128`) -/
  checkpoint : Int
  /-- `funding_remainder` (`i128`) -/
  remainder : Int
  /-- `allocated_atoms` (`u64`) -/
  alloc : Nat

/-- `u64::try_from(funding_remainder)`, refused with InvalidAccountData (pnl.rs:100, :125). -/
def remainderU64 (r : Int) : Except CloseError Nat :=
  if 0 ≤ r ∧ r ≤ 2 ^ 64 - 1 then .ok r.toNat else .error .invalidAccountData

/-- The `admitted` closure (pnl.rs:103): all the funding when it is credited, its debit part
    otherwise. -/
def admitted (credit : Bool) (v : Int) : Int := if credit then v else min v 0

/-- A checked `i128` sum (pnl.rs:105, :108, :129). -/
def ckSum (v : Int) : Except CloseError Int :=
  if -2 ^ 127 ≤ v ∧ v ≤ 2 ^ 127 - 1 then .ok v else .error .arithmeticOverflow

/-- `close_owner_delta` (pnl.rs:73). `funded` = `funded_loss.is_some()`, `credit` =
    `secure_reference.is_none()`, `exec` the execution price, `cur` the cumulative funding index.
    The steps run in the Rust order, so the first refusal is the Rust one. -/
def closeOwnerDelta (funded credit : Bool) (p : Pos) (exec : Nat) (cur : Int) :
    Except CloseError Int :=
  if funded then do
    let net ← (fundedNet p.size p.entry exec p.checkpoint cur p.alloc credit).mapError .math
    let base ← (fundingPnl p.size p.checkpoint cur 0).mapError .funding
    let rem ← remainderU64 p.remainder
    let carried ← (fundingPnl p.size p.checkpoint cur rem).mapError .funding
    let adj ← ckSum (admitted credit carried.1 - admitted credit base.1)
    let adjusted ← ckSum (net.1 + adj)
    .ok (rustClamp adjusted (-(p.alloc : Int)) p.notional)
  else do
    let price ← (pricePnl p.size p.notional p.entry exec).mapError .funding
    let rem ← remainderU64 p.remainder
    let f ← (fundingPnl p.size p.checkpoint cur rem).mapError .funding
    ckSum (price + f.1)

end RealSpec.PnlCloseM
