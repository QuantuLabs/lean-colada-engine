/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.CloseExit
public import Interface.CloseoutCap
public import Interface.PoolFee
public import Interface.Pnl
public import Spec.ConvertWideM
public import Spec.SecureFillM

/-!
# Interface of four callers of the wide conversions and of the secure fill

Four callers of the wide conversions and of the secure fill, programs/engine at d8a4d29f:
`degraded_close_price` (accounting/close.rs:806), `liquidation_reward_cap_atoms`
(accounting/liquidation.rs:481), `closeout_capacity_sufficient_vnext` (liquidation.rs:289) and
`candidate_open_pool_fee` (accounting/position.rs:4). What each returns, with the answer of the
conversion or the fill it calls read as its specification (`Spec/ConvertM.lean`,
`Spec/SecureFillM.lean`). The models hold no conversion and no fill: the statements of
`Interface.CloseExit` and `Interface.CloseoutCap` that take that answer as a hypothesis, and the
conservation statements of `Interface.PoolFee`, are restated here without it.

No extracted body: `DegRefines`, `CapRefines` and `FeeRefines` state what the extracted functions
return; the extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.ConvertCallers
open ColadaEngineM ColadaEngineM.Convert RealSpec.SecureFillM
open RealSpec.CloseoutCap (Cap rewardCap sufficient live)

/-- A checked fill read as the fill `RealSpec.CloseExit.price` takes: its value, or no fill when
    it is refused. -/
def fillOf : Except MathError Nat → Option Nat
  | .ok f => some f
  | .error _ => none

/-- `degraded_close_price`, its `EngineError` read through `code`. -/
structure DegModel where
  E : Type
  code : E → Nat
  degraded_close_price : Std.U64 → Std.U64 → Array Std.U64 3#usize → Option Std.U128 → Bool →
    Std.U64 → Bool → Result (core.result.Result (Std.U64 × Std.U64) E)

/-- With a reference, on the carried band `[lower, point, upper]`, on every input:
    `degraded_close_price` returns and reads as `price` with the fill `checkedFill` gives at the
    quote, the carried point and the reference, and no fill when `checkedFill` refuses. -/
structure DegRefines (m : DegModel) : Prop where
  degraded_reference : ∀ q b c lo pt up ref buy lim rec, c.val = [lo, pt, up] →
    Interface.Refines m.code (m.degraded_close_price q b c (some ref) buy lim rec)
      (fun r => (r.1.val, r.2.val))
      ((RealSpec.CloseExit.price b.val lo.val up.val
        (fillOf (checkedFill q.val pt.val ref.val buy)) buy lim.val rec).mapError
          Interface.CloseExit.degCode)

/-- The two closeout functions, the accounts read through their fields as in
    `Interface.CloseoutCap.Model`, and the two fields the conversion reads: the margin's backing
    atoms and the observation's lower collateral price. -/
structure CapModel where
  E : Type
  code : E → Nat
  G : Type
  S : Type
  O : Type
  K : Type
  cert : S → Option K
  ready : K → Bool
  srcMargin : K → Nat
  srcSolvency : K → Nat
  maxAbsorb : K → Nat
  marginRev : G → Nat
  badDebt : G → Nat
  backing : G → Std.U64
  solvencyRev : S → Nat
  validUntil : S → Nat
  pLo : O → Std.U128
  liquidation_reward_cap_atoms : Std.U128 → Std.U8 → Result (core.result.Result Std.U64 E)
  closeout_capacity_sufficient_vnext : G → S → O → Std.U8 → Std.U64 → Bool → Std.U64 →
    Result (core.result.Result Bool E)

/-- A certificate read as `RealSpec.CloseoutCap.Cap`. -/
def CapModel.rdK (m : CapModel) (k : m.K) : Cap :=
  ⟨m.ready k, m.srcMargin k, m.srcSolvency k, m.maxAbsorb k⟩

/-- On every input: the reward cap is `rewardCap` of `atomsPayoutFloorWide` on 50,000,000 quote
    units at the upper price, its error read as its code; the capacity check is `sufficient` with
    the backing converted by `quoteE6FloorWide` at the lower collateral price, none when that
    conversion refuses. -/
structure CapRefines (m : CapModel) : Prop where
  reward_cap : ∀ p d, Interface.Refines m.code (m.liquidation_reward_cap_atoms p d)
    (fun v => v.val)
    (rewardCap ((atomsPayoutFloorWide 50000000 p.val d.val).mapError Interface.Pnl.mathCode))
  sufficient : ∀ g s o d req carried slot,
    Interface.Refines m.code (m.closeout_capacity_sufficient_vnext g s o d req carried slot) id
      (sufficient ((m.cert s).map m.rdK) (m.marginRev g) (m.solvencyRev s)
        (live carried slot.val (m.validUntil s))
        (quoteE6FloorWide (m.backing g).val (m.pLo o).val d.val).toOption (m.badDebt g) req.val)

/-- When `candidate_open_pool_fee a n c tf ps plo phi dec` returns `r`: the debit is 0 or the
    charge converted at the lower price bound and rounded up (`atomsDebitCeilWide`); the protocol
    and creator atoms are each 0 or their nonzero share of the trader fee converted at the upper
    price bound and rounded down (`atomsPayoutFloorWide`). -/
structure FeeRefines (m : Interface.PoolFee.Model) : Prop where
  pool_fee : ∀ a n c tf ps plo phi dec r, m.pool_fee a n c tf ps plo phi dec = ok (.Ok r) →
    ((m.debit r).val = 0 ∨
      atomsDebitCeilWide (m.feeQuote r).val plo.val dec.val = .ok (m.debit r).val) ∧
    ((m.protocol r).val = 0 ∨ n.val * tf.val / 1000000 * ps.val / 10000 ≠ 0 ∧
      atomsPayoutFloorWide (n.val * tf.val / 1000000 * ps.val / 10000) phi.val dec.val =
        .ok (m.protocol r).val) ∧
    ((m.creator r).val = 0 ∨ n.val * tf.val / 1000000 * (m.creatorShare a).val / 10000 ≠ 0 ∧
      atomsPayoutFloorWide (n.val * tf.val / 1000000 * (m.creatorShare a).val / 10000) phi.val
        dec.val = .ok (m.creator r).val)

end Interface.ConvertCallers
