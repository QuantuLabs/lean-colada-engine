/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Interface.Error
public import Interface.U256
public import Spec.CloseoutCap

/-!
# Interface of `liquidation_reward_cap_atoms` and `closeout_capacity_sufficient_vnext`

The extracted `liquidation_reward_cap_atoms` (accounting/liquidation.rs:481) and
`closeout_capacity_sufficient_vnext` (liquidation.rs:289), programs/engine at d8a4d29f, with the
signatures Aeneas gives them, and what each returns: `RealSpec.CloseoutCap.rewardCap` and
`RealSpec.CloseoutCap.sufficient`. The wide conversions they call (`atoms_payout_floor_wide`,
`quote_e6_floor_wide`) are kept opaque at extraction; the statements hold on every input on
which the conversion returns, and take its answer: a `U256` read as its value, a `MathError`
read as `Interface.Error.MathErr`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.CloseoutCap
open RealSpec.CloseoutCap

/-- A wide conversion's answer: its value, or the code its `MathError` becomes. -/
def wide {M : Type} (math : M → Interface.Error.MathErr) :
    core.result.Result (Array Std.U64 4#usize) M → Except Nat Nat
  | .Ok w => .ok (Interface.U256.value w)
  | .Err e => .error (Interface.Error.mathCode (math e))

/-- A wide conversion's answer read through `Result::ok`: its value, or none on an error. -/
def wideOk {M : Type} : core.result.Result (Array Std.U64 4#usize) M → Option Nat
  | .Ok w => some (Interface.U256.value w)
  | .Err _ => none

/-- 50,000,000 as a `U256`, least significant limb first. -/
def fifty : Array Std.U64 4#usize := Array.make 4#usize [50000000#u64, 0#u64, 0#u64, 0#u64]

/-- The extracted functions and the two opaque conversions, with an abstract `EngineError` `E`
    read through `code`, an abstract `MathError` `M` read through `math`, and abstract accounts
    read through their fields: the margin's revision and bad debt, the solvency account's
    certificate, revision and retained joint validity, and the certificate's fields. -/
structure Model where
  E : Type
  code : E → Nat
  M : Type
  math : M → Interface.Error.MathErr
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
  solvencyRev : S → Nat
  validUntil : S → Nat
  /-- `atoms_payout_floor_wide(quote, p_hi, decimals)`, opaque. -/
  payout : Array Std.U64 4#usize → Std.U128 → Std.U8 →
    Result (core.result.Result (Array Std.U64 4#usize) M)
  /-- `quote_e6_floor_wide(margin.backing_atoms, observation.collateral_p_lo_q64, decimals)`,
      opaque. -/
  quote : G → O → Std.U8 → Result (core.result.Result (Array Std.U64 4#usize) M)
  liquidation_reward_cap_atoms : Std.U128 → Std.U8 → Result (core.result.Result Std.U64 E)
  closeout_capacity_sufficient_vnext : G → S → O → Std.U8 → Std.U64 → Bool → Std.U64 →
    Result (core.result.Result Bool E)

/-- A certificate read as `RealSpec.CloseoutCap.Cap`. -/
def Model.rdK (m : Model) (k : m.K) : Cap :=
  ⟨m.ready k, m.srcMargin k, m.srcSolvency k, m.maxAbsorb k⟩

/-- What each function returns, on every input on which the conversion it calls returns: the
    reward cap is the conversion of 50,000,000 quote units at the upper price, narrowed to 64 bits
    (`u64::MAX` when it does not fit), or the conversion's error; the capacity check is refused
    with `CloseoutCapacityUnavailable` unless the solvency account holds a ready certificate
    accepted at the margin's revision and at the solvency revision just before the present one,
    with a live valuation, and then answers whether the smaller of the certificate's maximum and
    the converted backing (`u64::MAX` on a conversion error) less the bad debt covers the required
    quote. Neither panics. -/
structure Refines (m : Model) : Prop where
  reward_cap : ∀ p d r, m.payout fifty p d = ok r →
    Interface.Refines m.code (m.liquidation_reward_cap_atoms p d) (fun v => v.val)
      (rewardCap (wide m.math r))
  sufficient : ∀ g s o d req carried slot r, m.quote g o d = ok r →
    Interface.Refines m.code (m.closeout_capacity_sufficient_vnext g s o d req carried slot) id
      (sufficient ((m.cert s).map m.rdK) (m.marginRev g) (m.solvencyRev s)
        (live carried slot.val (m.validUntil s)) (wideOk r) (m.badDebt g) req.val)

end Interface.CloseoutCap
