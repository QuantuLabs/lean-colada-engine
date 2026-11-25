/-
  The table that maps each vector file (`<module>.<function>`) to the specification it is
  checked against and, for the `U256` and Q64 functions, to the limb mirror as well.

  `run` decodes the `in` object, calls the specification (and the mirror), and returns every
  result as an outcome (`{"ok": v}` / `{"err": "Variant"}`), labelled. `domain` is the stated
  precondition of the specification: a Rust `panic` row must fall outside it.
-/
import ColadaEngine.Diff.Codec
import ColadaEngine.Spec.U256
import ColadaEngine.Spec.Q64
import ColadaEngine.Limbs.U256
import ColadaEngine.Spec.Convert
import ColadaEngine.Spec.Partition
import ColadaEngine.Spec.Funding
import ColadaEngine.Spec.Secure
import ColadaEngine.Spec.Margin
import ColadaEngine.Spec.Solvency
import ColadaEngine.Spec.Discovery
import ColadaEngine.Spec.Compose
import ColadaEngine.Spec.Identity

namespace ColadaEngine.Diff

open Lean (Json)

structure Wire where
  name : String
  run : Json → Except String (List (String × Json))
  /-- The specification's precondition; `true` when the input is inside it. -/
  domain : Json → Except String Bool := fun _ => .ok true
  /-- How the specification treats inputs outside `domain`. -/
  domainNote : String := "no precondition"

/-- One labelled result. -/
def spec (j : Json) : Except String (List (String × Json)) := .ok [("spec", j)]

/-! ### Limb mirror codecs -/

def toLimbs (n : Nat) : Limbs.U256 :=
  ⟨UInt64.ofNat n, UInt64.ofNat (n / 2 ^ 64), UInt64.ofNat (n / 2 ^ 128), UInt64.ofNat (n / 2 ^ 192)⟩

def limbsJ (x : Limbs.U256) : Json := nat x.toNat

def mathU256 (r : Except MathError Nat) : Json := outcome mathErr nat r

/-! ### math -/

def priceBounds (j : Json) : Except String PriceBoundsQ64 := do
  .ok ⟨← natF j "p_lo", ← natF j "p_hi"⟩

def priceBoundsJ (p : PriceBoundsQ64) : Json :=
  Json.mkObj [("p_lo", nat p.pLo), ("p_hi", nat p.pHi)]

def stepMode (j : Json) : Except String Secure.StepMode := do
  match ← j.getStr? with
  | "Fresh" => .ok .fresh
  | "Open" => .ok .open
  | "Frozen" => .ok .frozen
  | s => .error s!"unknown mode {s}"

def referenceJ (r : Secure.Reference) : Json :=
  Json.mkObj [("lifted", .bool r.lifted), ("ref_q32", nat r.refQ32), ("slot", nat r.slot),
    ("unix", int r.unix)]

/-- `ref_q32 ≤ SECURE_P_MAX_Q32`: the precondition stated on `referenceStepAt`
    (Spec/Secure.lean) and the only input on which the Rust secure functions panic. -/
def refInDomain (refQ32 : Nat) : Bool := decide (refQ32 ≤ Secure.P_MAX_Q32)

def secureNote : String :=
  "total function; precondition ref_q32 <= P_MAX_Q32 (Spec/Secure.lean) excludes the panic rows"

/-- A `[u8; 32]` mint: an array of 32 decimal strings, each below 256. -/
def mintF (j : Json) (k : String) : Except String Identity.Mint := do
  let a ← field j k >>= arr
  let bytes ← a.mapM fun b => do
    let n ← asNat b
    if n < 256 then .ok (UInt8.ofNat n) else .error s!"byte out of range: {n}"
  if h : bytes.size = 32 then .ok ⟨bytes, h⟩ else .error "mint is not 32 bytes"

def mathWires : List Wire := [
  { name := "math.U256.from_u64"
    run := fun i => do
      let v ← natF i "value"
      .ok [("spec", okJ (nat (Spec.fromU64 v))), ("limbs", okJ (limbsJ (Limbs.U256.fromU64 (UInt64.ofNat v))))] },
  { name := "math.U256.from_u128"
    run := fun i => do
      let v ← natF i "value"
      .ok [("spec", okJ (nat (Spec.fromU128 v))), ("limbs", okJ (limbsJ (Limbs.U256.fromU128 v)))] },
  { name := "math.U256.from_limbs_le"
    run := fun i => do
      let a ← field i "value" >>= arr
      if h : a.size = 4 then
        let l0 ← asNat a[0]; let l1 ← asNat a[1]; let l2 ← asNat a[2]; let l3 ← asNat a[3]
        .ok [("spec", okJ (nat (Spec.fromLimbsLe l0 l1 l2 l3))),
          ("limbs", okJ (limbsJ (Limbs.U256.fromLimbsLe (.ofNat l0) (.ofNat l1) (.ofNat l2) (.ofNat l3))))]
      else .error "value is not 4 limbs" },
  { name := "math.U256.checked_add"
    run := fun i => do
      let a ← natF i "self"; let b ← natF i "rhs"
      .ok [("spec", mathU256 (Spec.checkedAdd a b)),
        ("limbs", outcome mathErr limbsJ (Limbs.U256.checkedAdd (toLimbs a) (toLimbs b)))] },
  { name := "math.U256.checked_mul_u64"
    run := fun i => do
      let a ← natF i "self"; let b ← natF i "rhs"
      .ok [("spec", mathU256 (Spec.checkedMulU64 a b)),
        ("limbs", outcome mathErr limbsJ (Limbs.U256.checkedMulU64 (toLimbs a) (.ofNat b)))] },
  { name := "math.U256.div_ceil_bounded"
    run := fun i => do
      let a ← natF i "self"; let b ← natF i "denominator"
      .ok [("spec", mathU256 (Spec.divCeilBounded a b)),
        ("limbs", outcome mathErr limbsJ (Limbs.U256.divCeilBounded (toLimbs a) (toLimbs b)))] },
  { name := "math.U256.try_u64"
    run := fun i => do
      let a ← natF i "self"
      .ok [("spec", mathU256 (Spec.tryU64 a)),
        ("limbs", outcome mathErr (fun v : UInt64 => nat v.toNat) (Limbs.U256.tryU64 (toLimbs a)))] },
  { name := "math.mul_q64_floor"
    run := fun i => do
      let l ← natF i "left"; let r ← natF i "right"
      .ok [("spec", mathU256 (Spec.mulQ64Floor l r)), ("limbs", mathU256 (Limbs.mulQ64Floor l r))] },
  { name := "math.mul_q64_ceil"
    run := fun i => do
      let l ← natF i "left"; let r ← natF i "right"
      .ok [("spec", mathU256 (Spec.mulQ64Ceil l r)), ("limbs", mathU256 (Limbs.mulQ64Ceil l r))] },
  { name := "math.checked_price_bounds"
    run := fun i => do
      spec (outcome mathErr priceBoundsJ (checkedPriceBounds (← natF i "p_lo") (← natF i "p_hi"))) },
  { name := "math.quote_e6_floor_wide"
    run := fun i => do
      spec (mathU256 (quoteE6FloorWide (← natF i "atoms") (← natF i "price_q64")
        (← natF i "collateral_decimals"))) },
  { name := "math.atoms_debit_ceil_wide"
    run := fun i => do
      spec (mathU256 (atomsDebitCeilWide (← natF i "quote_e6_wide") (← natF i "price_q64")
        (← natF i "collateral_decimals"))) },
  { name := "math.atoms_payout_floor_wide"
    run := fun i => do
      spec (mathU256 (atomsPayoutFloorWide (← natF i "quote_e6_wide") (← natF i "price_q64")
        (← natF i "collateral_decimals"))) },
  { name := "math.credited_quote_e6_wide"
    run := fun i => do
      spec (mathU256 (creditedQuoteE6Wide (← natF i "atoms") (← natF i "p_lo_q64")
        (← natF i "collateral_decimals"))) },
  { name := "math.cap_quote_wide"
    run := fun i => do
      spec (okJ (nat (capQuoteWide (← natF i "value") (← natF i "authenticated_cap")))) },
  { name := "math.open_pre_haircut_requirement"
    run := fun i => do
      let r := openPreHaircutRequirement (← natF i "initial_margin_quote_e6")
        (← field i "prices" >>= priceBounds) (← natF i "collateral_decimals") (← natF i "free_atoms")
      spec (outcome mathErr (fun o : OpenRequirement => Json.mkObj [
        ("required_pre_haircut_quote_e6_wide", nat o.requiredPreHaircutQuoteE6Wide),
        ("required_allocation_atoms", nat o.requiredAllocationAtoms)]) r) },
  { name := "math.final_debit_partition"
    run := fun i => do
      let r := finalDebitPartition (← natF i "loss_quote_e6") (← field i "prices" >>= priceBounds)
        (← natF i "collateral_decimals") (← natF i "eligible_atoms")
      spec (outcome mathErr (fun o : FinalDebitPartition => Json.mkObj [
        ("theoretical_debit_atoms_wide", nat o.theoreticalDebitAtomsWide),
        ("debited_atoms", nat o.debitedAtoms),
        ("covered_loss_quote_e6", nat o.coveredLossQuoteE6),
        ("uncovered_loss_quote_e6", nat o.uncoveredLossQuoteE6)]) r) },
  { name := "math.displayed_subatom_impairment_bound_quote_e6"
    run := fun i => do
      spec (mathU256 (displayedSubatomImpairmentBoundQuoteE6 (← field i "prices" >>= priceBounds)
        (← natF i "collateral_decimals"))) },
  { name := "math.funded_net_and_capped"
    run := fun i => do
      let r := Funding.fundedNet (← intF i "size") (← natF i "entry") (← natF i "exit")
        (← intF i "checkpoint") (← intF i "current") (← natF i "allocated_quote_e6")
        (← boolF i "credit_funding")
      spec (outcome mathErr (fun (p : Int × Int) => pair (int p.1) (int p.2)) r) },
  { name := "math.secure_reference_step"
    run := fun i => do
      let rj ← field i "r"
      let r : Secure.Reference :=
        ⟨← boolF rj "lifted", ← natF rj "ref_q32", ← natF rj "slot", ← intF rj "unix"⟩
      spec (okJ (referenceJ (Secure.referenceStep r (← natF i "p") (← natF i "slot")
        (← intF i "unix") (← field i "mode" >>= stepMode))))
    domain := fun i => do .ok (refInDomain (← field i "r" >>= fun r => natF r "ref_q32"))
    domainNote := secureNote },
  { name := "math.secure_fill"
    run := fun i => do
      spec (okJ (nat (Secure.fill (← natF i "x") (← natF i "p") (← natF i "ref_q32") (← boolF i "buy")))) },
  { name := "math.checked_secure_fill"
    run := fun i => do
      spec (mathU256 (Secure.checkedFill (← natF i "x") (← natF i "p") (← natF i "ref_q32")
        (← boolF i "buy"))) },
  { name := "math.secure_breaker_allows_open"
    run := fun i => do
      spec (okJ (.bool (Secure.breakerAllowsOpen (← natF i "p") (← natF i "ref_q32") (← boolF i "buy"))))
    domain := fun i => do .ok (refInDomain (← natF i "ref_q32"))
    domainNote := secureNote },
  { name := "math.compose_confidence_bps"
    run := fun i => do
      spec (mathU256 (Compose.composeConfidenceBps (← natF i "point") (← natF i "lower")
        (← natF i "upper"))) },
  { name := "math.compose_dispersion_bps"
    run := fun i => do
      spec (mathU256 (Compose.composeDispersionBps (← natF i "left") (← natF i "right"))) },
  { name := "math.AuthenticatedQuoteCap.from_authenticated_parent"
    run := fun i => do
      spec (okJ (nat (Identity.AuthenticatedQuoteCap.fromAuthenticatedParent (← natF i "value")).val)) },
  { name := "math.identity_price_bounds_by_address_equality"
    run := fun i => do
      spec (outcome mathErr priceBoundsJ (Identity.identityPriceBoundsByAddressEquality
        (← mintF i "collateral_mint") (← mintF i "quote_mint") (← natF i "authenticated_mint_decimals"))) }
]

/-! ### funding -/

def fundingWires : List Wire := [
  { name := "funding.clamp_funding_premium_q32"
    run := fun i => do spec (okJ (int (Funding.clampPremium (← intF i "premium_q32")))) },
  { name := "funding.div_i128_trunc_toward_zero"
    run := fun i => do
      spec (outcome fundingErr int (Funding.divTrunc (← intF i "numerator") (← intF i "denominator"))) },
  { name := "funding.funding_rate_q64_64_from_premium_q32"
    run := fun i => do spec (outcome fundingErr int (Funding.fundingRate (← intF i "premium_q32"))) },
  { name := "funding.funding_index_step_q64_64"
    run := fun i => do
      let r := Funding.indexStep (← intF i "cumulative_funding_index_q64_64")
        (← intF i "funding_index_pre_division_remainder") (← natF i "last_funding_accrual_slot")
        (← natF i "accrued_slots") (← intF i "funding_rate_q64_64_per_9000_slots")
      spec (outcome fundingErr (fun s : Funding.IndexStep => Json.mkObj [
        ("cumulative_funding_index_q64_64", int s.index),
        ("funding_rate_q64_64_per_9000_slots", int s.rate),
        ("funding_index_pre_division_remainder", int s.carry),
        ("last_funding_accrual_slot", nat s.lastSlot),
        ("changed", .bool s.changed)]) r) },
  { name := "funding.funding_pnl_for_signed_size_values"
    run := fun i => do
      let r := Funding.fundingPnl (← intF i "signed_size") (← intF i "entry_funding_index_q64_64")
        (← intF i "current_funding_index_q64_64") (← natF i "carried_remainder_quote_q64_64")
      spec (outcome fundingErr (fun (p : Int × Nat) => pair (int p.1) (nat p.2)) r) },
  { name := "funding.div_i128_floor"
    run := fun i => do
      spec (outcome fundingErr int (Funding.divFloor (← intF i "numerator") (← intF i "denominator"))) },
  { name := "funding.price_pnl_for_quote_notional"
    run := fun i => do
      spec (outcome fundingErr int (Funding.pricePnl (← intF i "position_size")
        (← natF i "close_abs_size") (← natF i "entry_price") (← natF i "execution_price"))) }
]

/-! ### margin, solvency -/

def marginWires : List Wire := [
  { name := "margin.initial_margin_requirement"
    run := fun i => do
      spec (outcome marginErr nat (initialMarginRequirement (← natF i "notional")
        (← natF i "initial_margin_bps"))) },
  { name := "margin.margin_requirement_ceil"
    run := fun i => do
      spec (outcome marginErr nat (marginRequirementCeil (← natF i "notional") (← natF i "margin_bps"))) },
  { name := "margin.validate_requested_initial_margin"
    run := fun i => do
      spec (outcome marginErr unitJ (validateRequestedInitialMargin (← natF i "requested")
        (← natF i "market"))) },
  { name := "margin.margin_pair_admissible"
    run := fun i => do
      spec (okJ (.bool (marginPairAdmissible (← natF i "initial_margin_bps")
        (← natF i "maintenance_margin_bps") (← intF i "max_staleness_secs")
        (← natF i "max_confidence_bps")))) },
  { name := "margin.is_margin_pair_admissible"
    run := fun i => do
      spec (okJ (.bool (isMarginPairAdmissible (← natF i "initial_margin_bps")
        (← natF i "maintenance_margin_bps") (← boolF i "oracle_enabled")
        (← intF i "max_staleness_secs") (← natF i "max_confidence_bps")
        (← natF i "template_version")))) },
  { name := "solvency.LedgerView.free_user_atoms_total"
    run := fun i => do
      let s ← field i "self"
      let l : LedgerView := ⟨← natF s "recognized_raw_atoms", ← natF s "seed_atoms",
        ← natF s "allocated_user_atoms_total", ← natF s "backing_atoms",
        ← natF s "atom_claims_payable_total", ← natF s "vault_raw_atoms"⟩
      spec (outcome solvencyErr nat l.freeUserAtomsTotal) }
]

/-! ### discovery -/

def natPair (p : Nat × Nat) : Json := pair (nat p.1) (nat p.2)

def leg (j : Json) : Except String (Support × Bool) := do
  let a ← arr j
  if h : a.size = 2 then .ok (← asSupport a[0], ← asBool a[1]) else .error "leg is not a pair"

def discoveryWires : List Wire := [
  { name := "discovery.live_point_cap"
    run := fun i => do spec (okJ (nat (livePointCap (← natF i "depth_usdc")))) },
  { name := "discovery.live_point_market_cap"
    run := fun i => do spec (okJ (nat (livePointMarketCap (← natF i "depth_usdc")))) },
  { name := "discovery.sampled_caps"
    run := fun i => do spec (okJ (natPair (sampledCaps (← natF i "floor_usdc")))) },
  { name := "discovery.secure_caps"
    run := fun i => do spec (okJ (natPair (secureCaps (← natF i "floor_usdc")))) },
  { name := "discovery.point_caps"
    run := fun i => do spec (okJ (natPair (pointCaps (← natF i "floor_usdc") (← boolF i "secure_lift")))) },
  { name := "discovery.sampled_floor_usdc"
    run := fun i => do
      spec (outcome discoveryErr nat (sampledFloorUsdc (← natF i "floor") (← natF i "lower_x64")
        (← natF i "quote_decimals"))) },
  { name := "discovery.span"
    run := fun i => do spec (outcome discoveryErr natPair (span (← intF i "start") (← intF i "end"))) },
  { name := "discovery.meet"
    run := fun i => do
      spec (okJ (support (meet (← field i "a" >>= asSupport) (← field i "b" >>= asSupport)))) },
  { name := "discovery.overlap"
    run := fun i => do
      let legs ← (← field i "legs" >>= arr).toList.mapM leg
      spec (outcome discoveryErr support (overlap legs)) },
  { name := "discovery.depth_multiple_bps"
    run := fun i => do spec (okJ (nat (depthMultipleBps (← natF i "rows")))) },
  { name := "discovery.depth_budget"
    run := fun i => do
      spec (outcome discoveryErr nat (depthBudget (← natF i "depth_usd_e6") (← natF i "multiple_bps"))) },
  { name := "discovery.floor_cap"
    run := fun i => do
      spec (outcome discoveryErr nat (floorCap (← natF i "floor") (← natF i "max_oracle_deviation_bps")
        (← natF i "cap_safety_factor"))) },
  { name := "discovery.closeout_notional_cap"
    run := fun i => do
      spec (outcome discoveryErr nat (closeoutNotionalCap (← natF i "max_trader_open_interest_bps")
        (← natF i "liquidity_basis"))) },
  { name := "discovery.validate_live_notional"
    run := fun i => do
      spec (outcome discoveryErr unitJ (validateLiveNotional (← natF i "max_trader_open_interest_bps")
        (← natF i "free_equity") (← natF i "kappa_vault_bps") (← natF i "max_notional_policy")
        (← natF i "post_abs_notional"))) }
]

def wires : List Wire := mathWires ++ fundingWires ++ marginWires ++ discoveryWires

end ColadaEngine.Diff
