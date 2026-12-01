/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.ExposureM
public import Spec.ExposureRiskM
public import Aeneas.Std.Slice

/-!
# Interface of the open-interest functions of `exposure.rs` and the readers of `state/feed_oi.rs`

Interface of the extracted open-interest functions of `exposure.rs` and of the funded readers
of `state/feed_oi.rs`, programs/engine at commit d8a4d29f: `effective_beta_limit`,
`read_beta_limit_raw`, `beta_limit_quote_e6`, `bounded_worst_case_closeout_notional_for_liquidity`,
`validate_cap_v2_live_post_notional`, `touch_feed_oi`, `feed_oi_increment_filled`,
`feed_oi_decrement_filled`, `funded_filled_quote_e6`, `funded_open_count`,
`feed_oi_adjust_funded` and `feed_oi_risk_total`. The feed account is abstract, read through its
open-interest fields (`oi`), its funded filled notional and funded open count (`filled`,
`count`), and two erasures: `frame`, the account with its open-interest fields erased, and
`rest`, the account with its funded bytes erased. What each function returns is stated against
`Spec/ExposureM.lean` and `Spec/ExposureRiskM.lean`, an `EngineError` read as its code
(`Custom(n)` as `n`, `InvalidAccountData` as `2^32 + 2`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Exposure
open RealSpec.ExposureM (ExpError FeedOi effectiveBetaLimit closeoutCap validateCap touch
  incrementFilled decrementFilled)
open RealSpec.ExposureRiskM (riskTotal betaLimit)

/-- The `EngineError` code of each error: `Custom` of `ColadaError::InvalidConfig` (10),
    `Overflow` (12), `Underflow` (13) and `ExecutionBoundsExceeded` (36). -/
def expCode : ExpError → Nat
  | .overflow => 12
  | .underflow => 13
  | .invalidConfig => 10
  | .executionBoundsExceeded => 36

/-- The little-endian value of the three bytes at `o` of a byte slice. -/
def bytes3 (s : Slice Std.U8) (o : Nat) : Nat :=
  s.val[o]!.val + 256 * s.val[o + 1]!.val + 65536 * s.val[o + 2]!.val

/-- The extracted functions; the feed account `FO`, read through its open-interest fields `oi`,
    its funded filled notional `filled` and funded open count `count`, and the erasures `frame`
    and `rest`. -/
structure Model where
  E : Type
  code : E → Nat
  FO : Type
  oi : FO → FeedOi
  filled : FO → Nat
  count : FO → Nat
  frame : FO → FO
  rest : FO → FO
  read_beta_limit_raw : Slice Std.U8 → Std.Usize → Result Std.U32
  effective_beta_limit : Std.U32 → Std.U32 → Result Std.U32
  beta_limit_quote_e6 : Slice Std.U8 → Std.Usize → Std.U32 → Result (Option Std.U64)
  bounded_worst_case_closeout_notional_for_liquidity : Std.U16 → Std.U64 →
    Result (core.result.Result Std.U64 E)
  validate_cap_v2_live_post_notional : Std.U16 → Std.U64 → Std.U16 → Std.U128 → Std.U64 →
    Result (core.result.Result Unit E)
  touch_feed_oi : FO → Std.U64 → Std.I64 → Result (core.result.Result Unit E × FO)
  feed_oi_increment_filled : FO → Std.U64 → Bool → Std.U64 → Std.I64 →
    Result (core.result.Result Unit E × FO)
  feed_oi_decrement_filled : FO → Std.U64 → Bool → Std.U64 → Std.I64 →
    Result (core.result.Result Unit E × FO)
  funded_filled_quote_e6 : FO → Result Std.U128
  funded_open_count : FO → Result Std.U64
  feed_oi_adjust_funded : FO → Std.U64 → Bool → Bool → Result (core.result.Result Unit E × FO)
  feed_oi_risk_total : FO → Bool → Result (core.result.Result Std.U128 E)

/-- On every input (the byte readers: when the three bytes are inside the slice), each function
    returns (no panic, no failed arithmetic check) and reads as the specification of the same
    name. The three counter writes return the open-interest fields of the specification and
    change no other field (`frame`); the funded readers answer `filled` and `count`; the funded
    adjustment adds or removes the amount (and one open count when asked) and changes nothing
    else (`rest`), or refuses with `Overflow` (an increase) or `Underflow` (a decrease) and
    returns the account unchanged. -/
structure Refines (m : Model) : Prop where
  read_beta_limit_raw : ∀ s o, o.val + 2 < s.val.length →
    ∃ r, m.read_beta_limit_raw s o = ok r ∧ r.val = bytes3 s o.val
  effective_beta_limit : ∀ raw start,
    ∃ w, m.effective_beta_limit raw start = ok w ∧ w.val = effectiveBetaLimit raw.val start.val
  beta_limit : ∀ s o start, o.val + 2 < s.val.length →
    ∃ r, m.beta_limit_quote_e6 s o start = ok r ∧
      r.map (·.val) = betaLimit (bytes3 s o.val) start.val
  closeout : ∀ bps liq,
    Interface.Refines m.code (m.bounded_worst_case_closeout_notional_for_liquidity bps liq)
      (·.val) ((closeoutCap bps.val liq.val).mapError expCode)
  validate_cap : ∀ bps free kappa policy post,
    Interface.Refines m.code (m.validate_cap_v2_live_post_notional bps free kappa policy post)
      (fun _ => ()) ((validateCap bps.val free.val kappa.val policy.val post.val).mapError expCode)
  touch : ∀ f slot ts, ∃ r k, m.touch_feed_oi f slot ts = ok (r, k) ∧
    Interface.readR m.code (fun _ => ()) r = (touch (m.oi f) slot.val ts.val).1.mapError expCode ∧
    m.oi k = (touch (m.oi f) slot.val ts.val).2 ∧ m.frame k = m.frame f
  increment : ∀ f a inc slot ts, ∃ r k, m.feed_oi_increment_filled f a inc slot ts = ok (r, k) ∧
    Interface.readR m.code (fun _ => ()) r =
      (incrementFilled (m.oi f) a.val inc slot.val ts.val).1.mapError expCode ∧
    m.oi k = (incrementFilled (m.oi f) a.val inc slot.val ts.val).2 ∧ m.frame k = m.frame f
  decrement : ∀ f a dec slot ts, ∃ r k, m.feed_oi_decrement_filled f a dec slot ts = ok (r, k) ∧
    Interface.readR m.code (fun _ => ()) r =
      (decrementFilled (m.oi f) a.val dec slot.val ts.val).1.mapError expCode ∧
    m.oi k = (decrementFilled (m.oi f) a.val dec slot.val ts.val).2 ∧ m.frame k = m.frame f
  funded_filled : ∀ f, ∃ r, m.funded_filled_quote_e6 f = ok r ∧ r.val = m.filled f
  funded_count : ∀ f, ∃ c, m.funded_open_count f = ok c ∧ c.val = m.count f
  adjust : ∀ f a inc upd,
    (∃ k, m.feed_oi_adjust_funded f a inc upd = ok (.Ok (), k) ∧ m.rest k = m.rest f ∧
      m.filled k = (if inc then m.filled f + a.val else m.filled f - a.val) ∧
      m.count k = (if upd then (if inc then m.count f + 1 else m.count f - 1) else m.count f)) ∨
    (∃ e, m.feed_oi_adjust_funded f a inc upd = ok (.Err e, f) ∧
      m.code e = (if inc then 12 else 13))
  risk_total : ∀ f funded,
    Interface.Refines m.code (m.feed_oi_risk_total f funded) (·.val)
      ((riskTotal (m.filled f) (m.oi f).total funded).mapError (fun _ => 2 ^ 32 + 2))

end Interface.Exposure
