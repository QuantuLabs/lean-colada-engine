/-
  Depth caps, the support (time window) arithmetic of price legs, and the live notional bound.
  Rust source: colada-engine/src/discovery.rs (whole file).

  Integer widths. Every parameter is a `Nat` (or an `Int` for a Rust `i64`) holding the value of
  the Rust parameter, so it lies in the range of its Rust type; the theorems state that range as
  a hypothesis wherever it matters. Every `checked_*`, `saturating_*`, `as` cast and `try_from`
  of the Rust is reproduced against the width the Rust uses at that point.
-/
import ColadaEngine.Spec.Margin

namespace ColadaEngine

/-- `u32::MAX`. -/
def Discovery.U32_MAX : Nat := 2 ^ 32 - 1
/-- One 64-bit limb. -/
def Discovery.LIMB : Nat := 2 ^ 64
/-- `2^128`, the modulus of a `u128`. -/
def Discovery.U128_MOD : Nat := 2 ^ 128

open Discovery (U32_MAX LIMB U128_MOD)

/-- `DiscoveryError` (discovery.rs:4), same variants and order as the Rust enum. -/
inductive DiscoveryError where
  | invalidInput
  | overflow
  | invalidConfig
  | boundsExceeded
  deriving DecidableEq, Repr

/-- `bad` (discovery.rs:11): the error every malformed input maps to. -/
def Discovery.bad : DiscoveryError := .invalidInput

open Discovery (bad)

/-- `u128::saturating_mul`. -/
def Discovery.saturatingMulU128 (a b : Nat) : Nat := min (a * b) U128_MAX

open Discovery (saturatingMulU128)

/-- `POINT_CAP_PARAMS` (discovery.rs:15), `[u16; 4]`; only entries 0 and 3 are read. -/
def POINT_CAP_PARAMS : Array Nat := #[3, 50, 3, 10]
/-- `DEPTH_MULTIPLE_BPS` (discovery.rs:16): the budget is the full depth when rows are pooled. -/
def DEPTH_MULTIPLE_BPS : Nat := 10000
/-- `SINGLE_ROW_MULTIPLE_BPS` (discovery.rs:17): a single row earns a quarter of its depth. -/
def SINGLE_ROW_MULTIPLE_BPS : Nat := 2500
/-- `DEPTH_BUDGET_CAP` (discovery.rs:18): no budget exceeds 50 000 quote units (six decimals). -/
def DEPTH_BUDGET_CAP : Nat := 50000000000

/-- `live_point_cap` (discovery.rs:20): a live point leg may carry three times its depth. -/
def livePointCap (depthUsdc : Nat) : Nat :=
  saturatingMulU128 depthUsdc POINT_CAP_PARAMS[0]!

/-- `live_point_market_cap` (discovery.rs:23): a live point market may carry ten times its depth. -/
def livePointMarketCap (depthUsdc : Nat) : Nat :=
  saturatingMulU128 depthUsdc POINT_CAP_PARAMS[3]!

/-- `sampled_caps` (discovery.rs:28): position and shared caps of a sampled leg, 10 % and 25 %
    of the depth floor (after saturating the `u128` product). -/
def sampledCaps (floorUsdc : Nat) : Nat × Nat :=
  (saturatingMulU128 floorUsdc 1000 / 10000, saturatingMulU128 floorUsdc 2500 / 10000)

/-- `secure_caps` (discovery.rs:35): position and shared caps of a secure leg, 25 and 35 times
    the depth floor (saturating). -/
def secureCaps (floorUsdc : Nat) : Nat × Nat :=
  (saturatingMulU128 floorUsdc 25, saturatingMulU128 floorUsdc 35)

/-- `point_caps` (discovery.rs:39): the secure caps when the leg is lifted, else the sampled caps. -/
def pointCaps (floorUsdc : Nat) (secureLift : Bool) : Nat × Nat :=
  if secureLift then secureCaps floorUsdc else sampledCaps floorUsdc

/-- Five little-endian 64-bit limbs, `[u64; 5]`. -/
abbrev Discovery.Limbs5 := Nat × Nat × Nat × Nat × Nat

/-- Lines 56-68 of `sampled_floor_usdc`: the schoolbook product of the two `u128` inputs into
    five limbs (both loops unrolled; `wide` starts at zero and `wide[4]` is never written). -/
def Discovery.mulWide (floor lowerX64 : Nat) : Discovery.Limbs5 :=
  let a0 := floor % LIMB
  let a1 := (floor >>> 64) % LIMB
  let b0 := lowerX64 % LIMB
  let b1 := (lowerX64 >>> 64) % LIMB
  -- i = 0
  let v := a0 * b0 + 0 + 0
  let w0 := v % LIMB
  let c := v >>> 64
  let v := a0 * b1 + 0 + c
  let w1 := v % LIMB
  let c := v >>> 64
  let w2 := c % LIMB
  -- i = 1
  let v := a1 * b0 + w1 + 0
  let w1 := v % LIMB
  let c := v >>> 64
  let v := a1 * b1 + w2 + c
  let w2 := v % LIMB
  let c := v >>> 64
  let w3 := c % LIMB
  (w0, w1, w2, w3, 0)

/-- Lines 69-74 of `sampled_floor_usdc`: multiply the five limbs by `1_000_000`, returning the
    limbs and the final carry. -/
def Discovery.scaleE6 (w : Discovery.Limbs5) : Discovery.Limbs5 × Nat :=
  let (w0, w1, w2, w3, w4) := w
  let v := w0 * 1000000 + 0
  let w0 := v % LIMB
  let c := v >>> 64
  let v := w1 * 1000000 + c
  let w1 := v % LIMB
  let c := v >>> 64
  let v := w2 * 1000000 + c
  let w2 := v % LIMB
  let c := v >>> 64
  let v := w3 * 1000000 + c
  let w3 := v % LIMB
  let c := v >>> 64
  let v := w4 * 1000000 + c
  let w4 := v % LIMB
  let c := v >>> 64
  ((w0, w1, w2, w3, w4), c)

/-- Lines 79-84 of `sampled_floor_usdc`: long division of the five limbs by `divisor`, from the
    top limb down (`rem << 64` is a `u128` shift, `as u64` keeps the low 64 bits). -/
def Discovery.divLimbs (w : Discovery.Limbs5) (divisor : Nat) : Discovery.Limbs5 :=
  let (w0, w1, w2, w3, w4) := w
  let v := ((0 <<< 64) % U128_MOD) ||| w4
  let w4 := (v / divisor) % LIMB
  let rem := v % divisor
  let v := ((rem <<< 64) % U128_MOD) ||| w3
  let w3 := (v / divisor) % LIMB
  let rem := v % divisor
  let v := ((rem <<< 64) % U128_MOD) ||| w2
  let w2 := (v / divisor) % LIMB
  let rem := v % divisor
  let v := ((rem <<< 64) % U128_MOD) ||| w1
  let w1 := (v / divisor) % LIMB
  let rem := v % divisor
  let v := ((rem <<< 64) % U128_MOD) ||| w0
  let w0 := (v / divisor) % LIMB
  (w0, w1, w2, w3, w4)

/-- `sampled_floor_usdc` (discovery.rs:48): converts a depth floor `F` in quote atoms with
    `quote_decimals` decimals, at the Q64.64 lower price `lower_x64`, into quote units with six
    decimals, rounded down: `⌊F · lower · 10^6 / (10^decimals · 2^64)⌋`. -/
def sampledFloorUsdc (floor lowerX64 quoteDecimals : Nat) : Except DiscoveryError Nat :=
  if quoteDecimals > 18 || lowerX64 == 0 then .error bad else
  let ((w0, w1, w2, w3, w4), carry) := Discovery.scaleE6 (Discovery.mulWide floor lowerX64)
  if carry != 0 || w4 != 0 then .error bad else
  let divisor := 10 ^ quoteDecimals
  let (_, q1, q2, q3, q4) := Discovery.divLimbs (w0, w1, w2, w3, w4) divisor
  if q3 != 0 || q4 != 0 then .error bad else
  .ok (q1 ||| ((q2 <<< 64) % U128_MOD))

/-- `Support` (discovery.rs:91): the time window `(start, end)` a leg is priced over, `none`
    when the leg has no known window. -/
abbrev Support := Option (Nat × Nat)

/-- `POINT` (discovery.rs:93): type tag of a current-point leg. -/
def POINT : Support := some (U32_MAX, U32_MAX)

/-- `span` (discovery.rs:94): a window from two `i64` endpoints, each narrowed to `u32`. -/
def span (start «end» : Int) : Except DiscoveryError (Nat × Nat) :=
  if start < 0 || start > U32_MAX then .error bad else
  if «end» < 0 || «end» > U32_MAX then .error bad else
  .ok (start.toNat, «end».toNat)

/-- `meet` (discovery.rs:100): the intersection of two windows; an unknown window is neutral. -/
def meet : Support → Support → Support
  | some (s0, e0), some (s1, e1) => some (max s0 s1, min e0 e1)
  | a, none => a
  | none, b => b

/-- discovery.rs:124, `common.is_none_or(|(start, end)| end.checked_sub(start).is_none_or(|span|
    span < 120))`: no common window, an inverted one, or one shorter than 120 s. -/
def Discovery.tooShort : Support → Bool
  | none => true
  | some (start, «end») => decide («end» < start) || decide («end» - start < 120)

/-- `overlap` (discovery.rs:109): the common window of priced legs. Point legs are ignored;
    when a sampled leg takes part with another leg, every leg must have a window and the common
    window must last at least 120 s. -/
def overlap (legs : List (Support × Bool)) : Except DiscoveryError Support :=
  let real := legs.filter (fun leg => leg.1 != POINT)
  let n := real.length
  if n == 0 && !legs.isEmpty then .ok POINT else
  let sampled := (decide (n > 1) || decide (n < legs.length)) && real.any (fun leg => leg.2)
  if real.any (fun leg => leg.1.isNone) then
    if sampled then .error bad else .ok none
  else
  let common := real.foldl (fun acc leg => meet acc leg.1) none
  if sampled && Discovery.tooShort common then .error bad else .ok common

/-- `depth_multiple_bps` (discovery.rs:132): a single contributing row gets the quarter multiple,
    any other count (including zero) the full multiple. -/
def depthMultipleBps (rows : Nat) : Nat :=
  if rows == 1 then SINGLE_ROW_MULTIPLE_BPS else DEPTH_MULTIPLE_BPS

/-- `depth_budget` (discovery.rs:141): `min(DEPTH_BUDGET_CAP, depth × multiple / 10_000)`,
    refusing (as `InvalidInput`) a product beyond `u128`. -/
def depthBudget (depthUsdE6 multipleBps : Nat) : Except DiscoveryError Nat :=
  if depthUsdE6 * multipleBps > U128_MAX then .error bad else
  .ok (min (depthUsdE6 * multipleBps / 10000) DEPTH_BUDGET_CAP)

/-- `floor_cap` (discovery.rs:146): the notional a floor supports at a maximum oracle deviation
    and a safety factor, `⌊⌊F · 10_000 / deviation⌋ / safety⌋`. -/
def floorCap (floor maxOracleDeviationBps capSafetyFactor : Nat) : Except DiscoveryError Nat :=
  if floor == 0 || maxOracleDeviationBps == 0 || capSafetyFactor == 0 then .error .invalidInput else
  if floor * 10000 > U128_MAX then .error .overflow else
  if maxOracleDeviationBps == 0 then .error .overflow else
  let bandScaled := floor * 10000 / maxOracleDeviationBps
  if capSafetyFactor == 0 then .error .overflow else
  .ok (bandScaled / capSafetyFactor)

/-- `MAX_POSITION_NOTIONAL` (discovery.rs:164): no position exceeds `2^44` quote atoms. -/
def MAX_POSITION_NOTIONAL : Nat := 2 ^ 44

/-- `closeout_notional_cap` (discovery.rs:167): the notional a trader may hold, a share in basis
    points of the liquidity basis; zero is a misconfigured market. -/
def closeoutNotionalCap (maxTraderOpenInterestBps liquidityBasis : Nat) :
    Except DiscoveryError Nat :=
  if liquidityBasis * maxTraderOpenInterestBps > U128_MAX then .error .overflow else
  let cap := liquidityBasis * maxTraderOpenInterestBps / 10000
  if cap == 0 then .error .invalidConfig else
  if cap > U64_MAX then .error .overflow else
  .ok cap

/-- `validate_live_notional` (discovery.rs:182): a position's notional after a trade must not exceed
    the smallest of the hard cap, the policy cap, the vault share and the closeout cap, and that
    smallest cap must be positive. -/
def validateLiveNotional (maxTraderOpenInterestBps freeEquity kappaVaultBps maxNotionalPolicy
    postAbsNotional : Nat) : Except DiscoveryError Unit :=
  if freeEquity * kappaVaultBps > U128_MAX then .error .overflow else
  let rVault := freeEquity * kappaVaultBps / 10000
  match closeoutNotionalCap maxTraderOpenInterestBps freeEquity with
  | .error e => .error e
  | .ok closeoutCap =>
    let rVaultLive := min rVault closeoutCap
    let postCap := min (min MAX_POSITION_NOTIONAL maxNotionalPolicy) rVaultLive
    if postCap == 0 || decide (postAbsNotional > postCap) then .error .boundsExceeded
    else .ok ()

/-! Vectors from colada-engine/tests/discovery.rs. -/

-- budget_vectors
example : depthBudget 499999999 (depthMultipleBps 2) = .ok 499999999 := by decide
example : depthBudget 1000000000 (depthMultipleBps 2) = .ok 1000000000 := by decide
example : depthBudget 1000000000 (depthMultipleBps 1) = .ok 250000000 := by decide
example : depthMultipleBps 4 = depthMultipleBps 2 := by decide
example : depthBudget U64_MAX (depthMultipleBps 2) = .ok DEPTH_BUDGET_CAP := by decide
example : depthBudget U128_MAX (depthMultipleBps 2) = .error .invalidInput := by decide

-- point_cap_vectors: (floor, secure, interim)
example : [(0, (0, 0), (0, 0)), (145046, (3626150, 5076610), (14504, 36261)),
    (1448615, (36215375, 50701525), (144861, 362153)),
    (10000000, (250000000, 350000000), (1000000, 2500000)),
    (20000000, (500000000, 700000000), (2000000, 5000000)),
    (28571428, (714285700, 999999980), (2857142, 7142857)),
    (28571429, (714285725, 1000000015), (2857142, 7142857)),
    (100000000, (2500000000, 3500000000), (10000000, 25000000)),
    (1000000000, (25000000000, 35000000000), (100000000, 250000000))].all
      (fun (f, s, i) => pointCaps f true == s && pointCaps f false == i) := by decide

-- support_vectors
example : overlap [(POINT, true), (some (1000, 1120), true)] = .ok (some (1000, 1120)) := by decide
example : overlap [(POINT, true), (none, false)] = .ok none := by decide
example : overlap [(POINT, true), (POINT, true)] = .ok POINT := by decide
example : overlap [(POINT, true)] = .ok POINT := by decide
example : overlap [(some (995, 1125), false), (POINT, true)] = .ok (some (995, 1125)) := by decide
example : overlap [(POINT, true), (some (1000, 1120), true)] = .ok (some (1000, 1120)) := by decide
example : overlap [(some (1000, 1120), true), (some (1000, 1110), false)] = .error .invalidInput := by
  decide
example : [none, some (1000, 1050), some (U32_MAX, 0)].all
    (fun lone => overlap [(POINT, true), (lone, true)] == .error .invalidInput) := by decide
example : (meet POINT (some (1000, 1120))).map (fun (s, e) => decide (e < s)) = some true := by
  decide
example : [(0, 0, 0), (9, 0, 2), (10, 1, 2), (10000000, 1000000, 2500000),
    (4000000000, 400000000, 1000000000)].all
      (fun (f, p, s) => sampledCaps f == (p, s)) := by decide

-- live_bounds_vectors
example : [(2000, 25000000000, 277021880, 277021880, true),
    (2000, 25000000000, 277021880, 277021881, false),
    (2000, 25000000000, U128_MAX, 2500000000, true),
    (2000, 25000000000, U128_MAX, 2500000001, false),
    (500, 25000000000, U128_MAX, 1250000001, false),
    (2000, 0, U128_MAX, 1, false)].all
      (fun (oi, eq, pol, n, ok) =>
        (validateLiveNotional oi eq 1000 pol n == .ok ()) == ok) := by decide

-- individual_live_bounds
example : [(10000, U64_MAX, 10000, U128_MAX, 2 ^ 44),
    (10000, U64_MAX, 10000, 1000000007, 1000000007),
    (5000, 25000000000, 1000, U128_MAX, 2500000000),
    (500, 25000000000, 5000, U128_MAX, 1250000000)].all
      (fun (oi, eq, k, pol, cap) =>
        validateLiveNotional oi eq k pol cap == .ok ()
          && validateLiveNotional oi eq k pol (cap + 1) != .ok ()) := by decide
example : [(0, 1, 1, 1), (1, 0, 1, 1), (10000, 10000, 0, 1), (10000, 10000, 1, 0)].all
    (fun (oi, eq, k, pol) => validateLiveNotional oi eq k pol 1 != .ok ()) := by decide

-- conversion_and_error_vectors
example : livePointCap 381210000 = 1143630000 := by decide
example : livePointMarketCap 381210000 = 3812100000 := by decide
example : (sampledFloorUsdc 1000000000 (100 * 2 ^ 64) 9).map livePointCap = .ok 300000000 := by
  decide
example : floorCap 1 0 1 = .error .invalidInput := by decide
example : floorCap U128_MAX 1 1 = .error .overflow := by decide
example : sampledFloorUsdc U128_MAX U128_MAX 6 = .error .invalidInput := by decide
example : span (-1) 0 = .error .invalidInput := by decide
example : span 0 U32_MAX = .ok (0, U32_MAX) := by decide
example : livePointCap U128_MAX = U128_MAX := by decide
example : floorCap 1 3 2 = .ok 1666 := by decide

end ColadaEngine
