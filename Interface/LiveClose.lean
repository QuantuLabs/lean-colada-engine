/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.LiveClose

/-!
# Interface of the live close planners of `accounting/close.rs`

Interface of the live close planners of `accounting/close.rs`, programs/engine at the program
source f1d121a7 (engine tree 7da52968): `plan_live_close` (close.rs:41), `plan_live_close_full`
(close.rs:6) and the functions they call there, `owner_delta_loss_and_gross_credit` (:259),
`live_close_liability` (:279), `remaining_positive_upper` (:298), `live_positive_atoms_required`
(:334) and `live_close_fee_quote_e6` (:374). The accounts (market margin, market solvency, owner
bucket, position), the live liability candidate and the plan are abstract, read through readers
into the records of `Spec/LiveClose.lean`. What each function returns is stated against
`Spec/LiveClose.lean`, an `EngineError` read as its code (`Custom(n)` as `n`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.LiveClose
open RealSpec.LiveClose
open RealSpec.LiveLiability (Cand)

/-- The extracted functions, on abstract accounts read through readers:
    - `margin`: the market margin as `Margin`; `closable`: its lifecycle is `Active`,
      `CloseOnly` or `SafetyOnly`;
    - `solvency`, `bucket`, `position`: the market solvency, the owner bucket and the position
      as `Solvency`, `Bucket`, `Position`;
    - `sameS`, `sameT`, `sameP`: the solvency account, the bucket, the position name the
      margin's market, incarnation, collateral descriptor and descriptor hash; `sameSP`: the
      position names the solvency account's;
    - `cand`: a live liability candidate as `Cand`; `plan`: a decision as `Close`. -/
structure Model where
  E : Type
  code : E → Nat
  Margin : Type
  Solv : Type
  Bucket : Type
  Pos : Type
  Cnd : Type
  Dec : Type
  margin : Margin → RealSpec.OpenAllocation.Margin
  closable : Margin → Bool
  solvency : Solv → Solvency
  bucket : Bucket → RealSpec.LiveClose.Bucket
  position : Pos → Position
  sameS : Margin → Solv → Bool
  sameT : Margin → Bucket → Bool
  sameP : Margin → Pos → Bool
  sameSP : Solv → Pos → Bool
  cand : Cnd → Cand
  plan : Dec → Close
  owner_delta_loss_and_gross_credit : Std.I128 → Result (core.result.Result (Std.U64 × Std.U64) E)
  live_close_liability : Solv → Pos → Std.U64 → Std.I128 → Option Cnd →
    Result (core.result.Result Cnd E)
  remaining_positive_upper : Solv → Cnd → Std.U64 → Std.I128 → Result (core.result.Result Std.U64 E)
  live_positive_atoms_required : Solv → Cnd → Std.U64 → Std.U64 → Std.I128 → Std.U128 → Std.U8 →
    Std.U64 → Result (core.result.Result Std.U64 E)
  live_close_fee_quote_e6 : Std.U64 → Std.U64 → Std.U16 → Result (core.result.Result Std.U64 E)
  plan_live_close : Margin → Solv → Bucket → Pos → Std.U64 → Std.I128 → Std.U64 → Std.I128 →
    Std.U128 → Std.U128 → Std.U8 → Std.U64 → Std.U64 → Option Cnd →
    Result (core.result.Result Dec E)
  plan_live_close_full : Margin → Solv → Bucket → Pos → Std.U64 → Std.I128 → Std.U64 →
    Std.I128 → Std.U128 → Std.U128 → Std.U8 → Std.U64 → Std.U64 →
    Result (core.result.Result Dec E)

/-- On every input, each function returns and reads as its specification of
    `Spec/LiveClose.lean`: `lossGross`, `liability`, `remainingUpper`, `positiveRequired`,
    `feeQuote`, `close` and `closeFull`. The arguments of `plan_live_close` are, in order: the
    market margin, the market solvency, the owner bucket, the position, the vault's raw atoms,
    the owner's signed delta, the closeout price bound, the cumulative funding index, the price
    band, the collateral decimals, the issue slot, the expected final nonce and, optionally, a
    live liability candidate. -/
structure Refines (m : Model) : Prop where
  loss_gross : ∀ d, Interface.Refines m.code (m.owner_delta_loss_and_gross_credit d)
    (fun v => (v.1.val, v.2.val)) (lossGross d.val)
  liability : ∀ s p price index o, Interface.Refines m.code
      (m.live_close_liability s p price index o)
    m.cand (liability (m.solvency s).solv (m.sameSP s p) (m.position p).pos price.val index.val
      (o.map m.cand))
  upper : ∀ s c price index, Interface.Refines m.code (m.remaining_positive_upper s c price index)
    (·.val) (remainingUpper (m.solvency s).funded.isSome (m.cand c) price.val index.val)
  required : ∀ s c gross price index pHi d backing, Interface.Refines m.code
    (m.live_positive_atoms_required s c gross price index pHi d backing) (·.val)
    (positiveRequired (m.solvency s).funded.isSome (m.cand c) gross.val price.val index.val pHi.val
      d.val backing.val)
  fee : ∀ gross minPnl bps, Interface.Refines m.code (m.live_close_fee_quote_e6 gross minPnl bps)
    (·.val) (feeQuote gross.val minPnl.val bps.val)
  close : ∀ g s t p vault delta price index pLo pHi d issue expected o, Interface.Refines m.code
    (m.plan_live_close g s t p vault delta price index pLo pHi d issue expected o) m.plan
    (RealSpec.LiveClose.close (m.margin g) (m.closable g) (m.solvency s) (m.bucket t) (m.position p)
      (m.sameS g s) (m.sameT g t) (m.sameP g p) (m.sameSP s p) vault.val delta.val price.val
      index.val pLo.val pHi.val d.val issue.val expected.val (o.map m.cand))
  close_full : ∀ g s t p vault delta price index pLo pHi d issue expected, Interface.Refines m.code
    (m.plan_live_close_full g s t p vault delta price index pLo pHi d issue expected) m.plan
    (closeFull (m.margin g) (m.closable g) (m.solvency s) (m.bucket t) (m.position p)
      (m.sameS g s) (m.sameT g t) (m.sameP g p) (m.sameSP s p) vault.val delta.val price.val
      index.val pLo.val pHi.val d.val issue.val expected.val)

end Interface.LiveClose
