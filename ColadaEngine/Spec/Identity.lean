/-
  The identity price, the authenticated quote cap, and the remaining declarations of `math.rs`
  that carry no computation: type aliases, `U256` constants, the derived equality.
  Rust source: colada-engine/src/math.rs:5-37, 264-270, 460-478, 526, 538 (commit 5a45cbd).
-/
import ColadaEngine.Spec.Convert
import ColadaEngine.Limbs.U256
import ColadaEngine.Spec.Secure

namespace ColadaEngine.Identity

/-! ## Type aliases (math.rs:5-9). Every one is a Rust integer type, so a `Nat` (or `Int`)
    together with the range the type imposes. -/

/-- `CollateralAtoms = u64` (math.rs:5): an amount of collateral in its smallest unit. -/
abbrev CollateralAtoms := Nat
/-- `QuoteE6 = u64` (math.rs:6): a quote amount with six decimals. -/
abbrev QuoteE6 := Nat
/-- `QuoteE6Wide = U256` (math.rs:7): a quote amount before narrowing, below `2^256`. -/
abbrev QuoteE6Wide := Nat
/-- `SignedQuoteE6 = i128` (math.rs:8): a signed quote amount (a PnL). -/
abbrev SignedQuoteE6 := Int
/-- `PriceQ64 = u128` (math.rs:9): a price in Q64.64. -/
abbrev PriceQ64 := Nat

/-- The value range of each alias: `u64`, `U256`, `i128`, `u128`. -/
def InU64 (x : Nat) : Prop := x < 2 ^ 64
def InU256 (x : Nat) : Prop := x < 2 ^ 256
def InI128 (x : Int) : Prop := -2 ^ 127 ≤ x ∧ x < 2 ^ 127
def InU128 (x : Nat) : Prop := x < 2 ^ 128

/-! ## `U256` constants (math.rs:35-37) -/

/-- `U256::ZERO` (math.rs:35): limbs `[0; 4]`, the number 0. -/
def U256_ZERO : Nat := 0
/-- `U256::ONE` (math.rs:36): limbs `[1, 0, 0, 0]`, the number 1. -/
def U256_ONE : Nat := 1
/-- `U256::MAX` (math.rs:37): limbs `[u64::MAX; 4]`, the number `2^256 - 1`. -/
def U256_MAX' : Nat := U256_MAX

/-- `U256::MAX` in the limb mirror (`Limbs.U256` defines `ZERO` and `ONE` only). -/
def limbsMax : Limbs.U256 := ⟨0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF, 0xFFFFFFFFFFFFFFFF,
  0xFFFFFFFFFFFFFFFF⟩

/-! ## Secure constant not used by any other specification -/

/-- `SECURE_IM_FLOOR_BPS` (math.rs:526): the initial-margin floor of a secure market, 50 %. -/
def SECURE_IM_FLOOR_BPS : Nat := 5000

/-- `#[derive(Default)]` of `SecureReferenceVNext` (math.rs:538): the never-set reference,
    not lifted, price 0, slot 0, unix time 0. -/
def secureReferenceDefault : Secure.Reference := ⟨false, 0, 0, 0⟩

/-! ## `AuthenticatedQuoteCap` (math.rs:264-270) -/

/-- `AuthenticatedQuoteCap(QuoteE6)` (math.rs:264): a `u64` quote amount that may cap a wide
    value. Its field is private: outside `math.rs` it is only built by
    `from_authenticated_parent`. -/
structure AuthenticatedQuoteCap where
  val : QuoteE6
  deriving DecidableEq, Repr

/-- `AuthenticatedQuoteCap::from_authenticated_parent` (math.rs:267): wraps the amount
    unchanged. -/
def AuthenticatedQuoteCap.fromAuthenticatedParent (value : QuoteE6) : AuthenticatedQuoteCap :=
  ⟨value⟩

/-- `cap_quote_wide` (math.rs:376) with its real argument type: the wide value capped by the
    authenticated amount (`capQuoteWide` of `Spec/Convert.lean` on the wrapped `u64`). -/
def capQuoteWideAuth (value : QuoteE6Wide) (cap : AuthenticatedQuoteCap) : QuoteE6 :=
  capQuoteWide value cap.val

/-! ## `identity_price_bounds_by_address_equality` (math.rs:460) -/

/-- A `[u8; 32]` mint address. -/
abbrev Mint := Vector UInt8 32

/-- `iter().all(|byte| *byte == 0)`: the default (all-zero) address (the bytes scanned in
    order as a list, so the kernel can evaluate it). -/
def isDefault (m : Mint) : Bool := m.toList.all (· == 0)

/-- `identity_price_bounds_by_address_equality` (math.rs:460): when the collateral mint IS
    the quote mint, the price band is exactly 1 quote per collateral token (`p_lo = p_hi =
    2^64` in Q64.64). Refused with `DefaultValueRejected` if either address is all zeros,
    then `IdentityAddressMismatch` if they differ, then `InvalidDecimals` unless the
    authenticated mint has 6 decimals. -/
def identityPriceBoundsByAddressEquality (collateralMint quoteMint : Mint)
    (authenticatedMintDecimals : Nat) : Except MathError PriceBoundsQ64 :=
  if isDefault collateralMint || isDefault quoteMint then .error .defaultValueRejected
  else if collateralMint ≠ quoteMint then .error .identityAddressMismatch
  else if authenticatedMintDecimals ≠ 6 then .error .invalidDecimals
  else .ok ⟨Q64, Q64⟩

end ColadaEngine.Identity
