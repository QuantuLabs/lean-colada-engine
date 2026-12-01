/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.Incentive

/-!
# Interface of the extracted forced-close and terminal incentives of `accounting/liquidation.rs`

Interface of the extracted forced-close and terminal incentives of `accounting/liquidation.rs`,
programs/engine at commit d8a4d29f: `apply_forced_close_incentive_vnext` (liquidation.rs:321),
`apply_terminal_liquidation_incentive_vnext` (:370) and
`apply_terminal_settlement_incentive_vnext` (:399), with the surplus route of a terminal finalize
`route_closed_terminal_surplus_vnext` (terminal.rs:558) and the close-only valuation test
`close_only_valuation_live_vnext` (liquidation.rs:280). The three plans and the joint
observation are abstract, read through the fields the functions read and write; `setL`, `setP`,
`setT`, `setF` and `setS` write those fields and nothing else (`setL` also writes the status
`Liquidated`). What each function returns is stated against `Spec/Incentive.lean`, an
`EngineError` read as its code (`Custom(n)` as `n`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Incentive
open RealSpec.Incentive (IncErr liquidate protect terminalLiquidate routeSurplus)

/-- The `EngineError` code of each error: `Custom` of `ColadaError::Overflow` (12) and
    `Underflow` (13). -/
def incCode : IncErr → Nat
  | .overflow => 12
  | .underflow => 13

/-- The extracted functions and the fields they touch. `PL`, the close plan
    (`LiveCloseFullApplyPlan`): released atoms, the bucket's next free atoms, the margin's next
    payable claims, the fee claim, the fee ring's next issued cell, the beneficiary reward and
    whether the final status is `Liquidated`. `Inc`, the incentive: `liquidation cap` or
    `protective`. `TC`, the terminal collect plan: released atoms, next free atoms, next claims,
    next forced-close reward revision, reward. `TF`, the terminal finalize plan: fee claim, fee
    ring's next issued cell, reward, next terminal total, next backing, next payable claims. `JO`,
    the joint observation, read through its last valid slot. Each `set` writes the fields it lists
    into a plan. -/
structure Model where
  E : Type
  code : E → Nat
  PL : Type
  released : PL → Std.U64
  free : PL → Std.U64
  claims : PL → Std.U64
  fee : PL → Std.U64
  cell : PL → Std.U64
  reward : PL → Std.U64
  liquidated : PL → Bool
  setL : PL → Std.U64 → Std.U64 → Std.U64 → PL
  setP : PL → Std.U64 → Std.U64 → Std.U64 → PL
  Inc : Type
  liquidation : Std.U64 → Inc
  protective : Inc
  TC : Type
  tReleased : TC → Std.U64
  tFree : TC → Std.U64
  tClaims : TC → Std.U64
  tRev : TC → Std.U64
  tReward : TC → Std.U64
  setT : TC → Std.U64 → Std.U64 → Std.U64 → Std.U64 → TC
  TF : Type
  fFee : TF → Std.U64
  fCell : TF → Std.U64
  fReward : TF → Std.U64
  setF : TF → Std.U64 → Std.U64 → Std.U64 → TF
  fTotal : TF → Std.U64
  fBacking : TF → Std.U64
  fClaims : TF → Std.U64
  setS : TF → Std.U64 → Std.U64 → TF
  JO : Type
  validUntil : JO → Std.U64
  apply_forced_close_incentive_vnext : PL → Inc → Result (core.result.Result PL E)
  apply_terminal_liquidation_incentive_vnext : TC → Std.U64 → Result (core.result.Result TC E)
  apply_terminal_settlement_incentive_vnext : TF → Result (core.result.Result TF E)
  route_closed_terminal_surplus_vnext : TF → Result (core.result.Result (TF × Std.U64) E)
  close_only_valuation_live_vnext : JO → Bool → Std.U64 → Result Bool

/-- On every input, each function returns (no panic, no failed arithmetic check) and its Rust
    result reads as the specification; a successful call returns the plan passed in with exactly
    the fields of its `set` written (and, for a liquidation, the status `Liquidated`). The
    close-only valuation is live when the band is carried or the slot is at most the
    observation's last valid slot. -/
structure Refines (m : Model) : Prop where
  forced_liquidation : ∀ p cap,
    Interface.Refines m.code (m.apply_forced_close_incentive_vnext p (m.liquidation cap))
      (fun k => ((m.free k).val, (m.claims k).val, (m.reward k).val))
      ((liquidate (m.released p).val cap.val (m.free p).val (m.claims p).val).mapError incCode)
  forced_liquidation_writes : ∀ p cap k,
    m.apply_forced_close_incentive_vnext p (m.liquidation cap) = ok (.Ok k) →
      k = m.setL p (m.free k) (m.claims k) (m.reward k) ∧ m.liquidated k = true
  forced_protective : ∀ p,
    Interface.Refines m.code (m.apply_forced_close_incentive_vnext p m.protective)
      (fun k => ((m.fee k).val, (m.cell k).val, (m.reward k).val))
      ((protect (m.fee p).val (m.cell p).val).mapError incCode)
  forced_protective_writes : ∀ p k,
    m.apply_forced_close_incentive_vnext p m.protective = ok (.Ok k) →
      k = m.setP p (m.fee k) (m.cell k) (m.reward k)
  terminal_liquidation : ∀ p cap,
    Interface.Refines m.code (m.apply_terminal_liquidation_incentive_vnext p cap)
      (fun k => ((m.tFree k).val, (m.tClaims k).val, (m.tRev k).val, (m.tReward k).val))
      ((terminalLiquidate (m.tReleased p).val cap.val (m.tFree p).val (m.tClaims p).val
        (m.tRev p).val).mapError incCode)
  terminal_liquidation_writes : ∀ p cap k,
    m.apply_terminal_liquidation_incentive_vnext p cap = ok (.Ok k) →
      k = m.setT p (m.tFree k) (m.tClaims k) (m.tRev k) (m.tReward k)
  terminal_settlement : ∀ p,
    Interface.Refines m.code (m.apply_terminal_settlement_incentive_vnext p)
      (fun k => ((m.fFee k).val, (m.fCell k).val, (m.fReward k).val))
      ((protect (m.fFee p).val (m.fCell p).val).mapError incCode)
  terminal_settlement_writes : ∀ p k,
    m.apply_terminal_settlement_incentive_vnext p = ok (.Ok k) →
      k = m.setF p (m.fFee k) (m.fCell k) (m.fReward k)
  route_surplus : ∀ p,
    Interface.Refines m.code (m.route_closed_terminal_surplus_vnext p)
      (fun r => ((m.fBacking r.1).val, (m.fClaims r.1).val, r.2.val))
      ((routeSurplus (m.fTotal p).val (m.fBacking p).val (m.fClaims p).val).mapError incCode)
  route_surplus_writes : ∀ p k s,
    m.route_closed_terminal_surplus_vnext p = ok (.Ok (k, s)) →
      k = m.setS p (m.fBacking k) (m.fClaims k)
  close_only_live : ∀ o carried slot, m.close_only_valuation_live_vnext o carried slot =
    ok (carried || decide (slot.val ≤ (m.validUntil o).val))

end Interface.Incentive
