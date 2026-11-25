/-
  Proofs about the identity price (math.rs:460), the authenticated quote cap (math.rs:264-270,
  376) and the `U256` constants and equality (math.rs:32-37).
-/
import ColadaEngine.Spec.Identity
import ColadaEngine.Proofs.Rounding
import ColadaEngine.Proofs.Partition
import ColadaEngine.Proofs.U256

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Identity

open ColadaEngine.Lemmas

/-! ## The Rust vectors (`diff/sample/math.identity_price_bounds_by_address_equality.jsonl`,
    `diff/sample/math.AuthenticatedQuoteCap.from_authenticated_parent.jsonl`) -/

example : identityPriceBoundsByAddressEquality #v[212, 125, 65, 191, 216, 177, 34, 154, 133, 230, 197, 122, 254, 43, 195, 24, 140, 13, 141, 244, 235, 40, 236, 219, 164, 131, 158, 93, 31, 27, 3, 35] #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6 = .error .defaultValueRejected := rfl
example : identityPriceBoundsByAddressEquality #v[166, 203, 252, 55, 23, 253, 108, 66, 210, 49, 23, 85, 29, 221, 200, 67, 39, 189, 232, 87, 25, 1, 173, 68, 36, 252, 249, 132, 61, 163, 36, 40] #v[166, 203, 252, 55, 23, 253, 108, 66, 210, 49, 23, 85, 29, 221, 200, 67, 39, 189, 232, 87, 25, 1, 173, 69, 36, 252, 249, 132, 61, 163, 36, 40] 6 = .error .identityAddressMismatch := rfl
example : identityPriceBoundsByAddressEquality #v[27, 99, 129, 6, 162, 25, 199, 88, 86, 94, 126, 232, 231, 146, 53, 77, 1, 9, 225, 140, 203, 148, 107, 105, 101, 65, 107, 159, 142, 127, 1, 105] #v[27, 99, 129, 6, 162, 25, 199, 88, 86, 94, 126, 232, 231, 146, 53, 77, 1, 9, 225, 140, 203, 148, 107, 105, 101, 65, 107, 159, 142, 127, 1, 105] 6 = .ok ⟨18446744073709551616, 18446744073709551616⟩ := rfl
example : identityPriceBoundsByAddressEquality #v[84, 146, 235, 28, 2, 114, 194, 9, 161, 64, 166, 125, 139, 192, 207, 176, 87, 39, 9, 213, 180, 221, 142, 71, 251, 222, 11, 217, 50, 58, 176, 197] #v[84, 146, 235, 28, 2, 114, 194, 9, 161, 64, 166, 125, 139, 192, 207, 176, 87, 39, 9, 213, 180, 221, 142, 71, 251, 222, 11, 217, 50, 58, 176, 197] 9 = .error .invalidDecimals := rfl
example : identityPriceBoundsByAddressEquality #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6 = .error .defaultValueRejected := rfl
example : identityPriceBoundsByAddressEquality #v[110, 106, 224, 97, 143, 184, 203, 68, 34, 78, 144, 63, 165, 76, 8, 178, 207, 40, 82, 202, 131, 150, 159, 2, 26, 206, 147, 184, 149, 54, 118, 234] #v[110, 106, 224, 97, 143, 184, 203, 68, 34, 78, 144, 63, 165, 76, 8, 178, 207, 40, 82, 202, 131, 150, 159, 2, 26, 206, 147, 184, 149, 54, 118, 234] 6 = .ok ⟨18446744073709551616, 18446744073709551616⟩ := rfl
example : identityPriceBoundsByAddressEquality #v[124, 30, 158, 1, 85, 155, 156, 137, 250, 19, 109, 171, 140, 27, 209, 58, 132, 5, 137, 250, 27, 219, 98, 12, 182, 91, 9, 169, 130, 57, 47, 227] #v[124, 30, 158, 1, 85, 155, 156, 137, 250, 19, 110, 171, 140, 27, 209, 58, 132, 5, 137, 250, 27, 219, 98, 12, 182, 91, 9, 169, 130, 57, 47, 227] 6 = .error .identityAddressMismatch := rfl
example : identityPriceBoundsByAddressEquality #v[87, 143, 220, 169, 210, 107, 91, 165, 32, 4, 120, 10, 166, 133, 50, 132, 185, 234, 61, 227, 120, 246, 27, 41, 101, 165, 204, 241, 254, 189, 40, 200] #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6 = .error .defaultValueRejected := rfl
example : identityPriceBoundsByAddressEquality #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 230, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 230, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6 = .error .identityAddressMismatch := rfl
example : identityPriceBoundsByAddressEquality #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6 = .error .defaultValueRejected := rfl
example : identityPriceBoundsByAddressEquality #v[186, 169, 46, 28, 146, 253, 98, 184, 79, 157, 140, 115, 227, 116, 150, 135, 102, 216, 157, 52, 90, 6, 104, 14, 126, 16, 200, 185, 158, 237, 138, 75] #v[190, 203, 212, 69, 37, 93, 127, 237, 60, 184, 81, 29, 45, 153, 156, 125, 131, 6, 134, 105, 249, 146, 71, 87, 255, 208, 61, 113, 71, 139, 54, 124] 6 = .error .identityAddressMismatch := rfl
example : identityPriceBoundsByAddressEquality #v[0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] #v[0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6 = .ok ⟨18446744073709551616, 18446744073709551616⟩ := rfl
example : identityPriceBoundsByAddressEquality #v[86, 130, 93, 237, 88, 120, 236, 151, 228, 233, 98, 70, 0, 162, 141, 48, 218, 45, 77, 253, 104, 108, 188, 197, 24, 6, 182, 237, 88, 2, 36, 112] #v[86, 130, 93, 237, 88, 120, 236, 151, 228, 233, 98, 70, 0, 162, 142, 48, 218, 45, 77, 253, 104, 108, 188, 197, 24, 6, 182, 237, 88, 2, 36, 112] 9 = .error .identityAddressMismatch := rfl
example : identityPriceBoundsByAddressEquality #v[44, 42, 224, 99, 223, 166, 41, 33, 1, 219, 36, 28, 146, 69, 39, 161, 170, 247, 234, 225, 46, 188, 35, 109, 121, 179, 248, 211, 166, 35, 191, 6] #v[44, 42, 224, 99, 223, 166, 41, 33, 1, 219, 36, 28, 146, 69, 39, 161, 170, 247, 234, 225, 46, 188, 35, 109, 121, 179, 248, 211, 166, 35, 191, 6] 6 = .ok ⟨18446744073709551616, 18446744073709551616⟩ := rfl
example : identityPriceBoundsByAddressEquality #v[191, 162, 187, 248, 133, 170, 163, 150, 57, 221, 8, 6, 120, 188, 53, 133, 150, 245, 226, 255, 180, 207, 158, 119, 203, 178, 101, 19, 25, 83, 85, 5] #v[1, 187, 126, 188, 211, 246, 5, 193, 192, 141, 230, 69, 99, 203, 58, 66, 166, 157, 158, 201, 246, 7, 47, 161, 76, 180, 43, 167, 120, 90, 84, 130] 6 = .error .identityAddressMismatch := rfl
example : identityPriceBoundsByAddressEquality #v[180, 61, 9, 237, 116, 230, 131, 96, 18, 128, 43, 123, 19, 77, 235, 32, 202, 221, 176, 201, 140, 243, 76, 148, 35, 61, 179, 156, 11, 131, 182, 1] #v[180, 61, 9, 237, 116, 230, 131, 96, 18, 128, 43, 123, 19, 77, 235, 32, 202, 221, 176, 201, 140, 243, 76, 148, 35, 61, 179, 156, 11, 131, 182, 1] 6 = .ok ⟨18446744073709551616, 18446744073709551616⟩ := rfl
example : identityPriceBoundsByAddressEquality #v[7, 79, 125, 153, 248, 143, 56, 64, 66, 88, 252, 69, 23, 17, 75, 95, 53, 141, 60, 144, 227, 154, 195, 64, 152, 197, 244, 57, 243, 54, 10, 8] #v[7, 79, 125, 153, 248, 143, 56, 64, 66, 88, 252, 70, 23, 17, 75, 95, 53, 141, 60, 144, 227, 154, 195, 64, 152, 197, 244, 57, 243, 54, 10, 8] 6 = .error .identityAddressMismatch := rfl
example : identityPriceBoundsByAddressEquality #v[47, 169, 4, 54, 172, 125, 3, 171, 78, 236, 91, 227, 94, 142, 239, 234, 165, 222, 227, 180, 7, 63, 51, 1, 175, 84, 60, 140, 191, 222, 115, 71] #v[47, 169, 4, 54, 172, 125, 3, 171, 78, 236, 91, 227, 94, 142, 239, 234, 165, 222, 227, 180, 7, 63, 51, 1, 175, 84, 60, 140, 191, 222, 115, 71] 6 = .ok ⟨18446744073709551616, 18446744073709551616⟩ := rfl
example : identityPriceBoundsByAddressEquality #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 231, 0] #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 207, 0] 6 = .error .identityAddressMismatch := rfl
example : identityPriceBoundsByAddressEquality #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] #v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] 6 = .error .defaultValueRejected := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 10373365714264981658).val = 10373365714264981658 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 1798370253346578032).val = 1798370253346578032 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 9998).val = 9998 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 35184372088831).val = 35184372088831 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 18446744073709551615).val = 18446744073709551615 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 9999999).val = 9999999 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 2051).val = 2051 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 18446744073709551614).val = 18446744073709551614 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 18446744073709551615).val = 18446744073709551615 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 9997).val = 9997 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 2).val = 2 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 14146944645554911422).val = 14146944645554911422 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 18446744073709551615).val = 18446744073709551615 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 18446744073709551615).val = 18446744073709551615 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 15641295384397913001).val = 15641295384397913001 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 856).val = 856 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 185387329098928844).val = 185387329098928844 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 1438151).val = 1438151 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 2).val = 2 := rfl
example : (AuthenticatedQuoteCap.fromAuthenticatedParent 17592186044417).val = 17592186044417 := rfl

/-! ## Identity price bounds -/

/-- The all-zero address. -/
def zeroMint : Mint := Vector.replicate 32 0

/-- The byte scan of the Rust rejects exactly the all-zero address. -/
theorem isDefault_iff (m : Mint) : isDefault m = true ↔ m = zeroMint := by
  unfold isDefault zeroMint
  rw [List.all_eq_true]
  constructor
  · intro h; ext i hi; simp only [Vector.getElem_replicate]
    exact beq_iff_eq.mp (h m[i] (by simp))
  · intro h; subst h; intro x hx; simp at hx; simp [hx]

/-- The checks of the Rust, read as conditions on the addresses. -/
theorem identity_eq (c q : Mint) (d : Nat) :
    identityPriceBoundsByAddressEquality c q d =
      if c = zeroMint ∨ q = zeroMint then .error .defaultValueRejected
      else if c ≠ q then .error .identityAddressMismatch
      else if d ≠ 6 then .error .invalidDecimals
      else .ok ⟨Q64, Q64⟩ := by
  unfold identityPriceBoundsByAddressEquality
  simp only [Bool.or_eq_true_iff, isDefault_iff]

/-- Accepted exactly when the collateral mint is a real (non-zero) address, is the same
    address as the quote mint, and the authenticated decimals are 6; the band is then exactly
    1 quote per token, `p_lo = p_hi = 2^64`. No other pair of mints ever gets a free 1:1
    price. -/
theorem identity_ok_iff {c q : Mint} {d : Nat} {b : PriceBoundsQ64} :
    identityPriceBoundsByAddressEquality c q d = .ok b ↔
      c ≠ zeroMint ∧ c = q ∧ d = 6 ∧ b = ⟨Q64, Q64⟩ := by
  rw [identity_eq]
  by_cases h1 : c = zeroMint <;> by_cases h2 : q = zeroMint <;> by_cases h3 : c = q <;>
    by_cases h4 : d = 6 <;> simp [h1, h2, h3, h4] <;> first | exact eq_comm | (subst h3; exact eq_comm) | (subst h3; simp_all)

/-- `DefaultValueRejected` exactly when one of the two addresses is all zeros (checked first,
    whatever the decimals). -/
theorem identity_default_iff {c q : Mint} {d : Nat} :
    identityPriceBoundsByAddressEquality c q d = .error .defaultValueRejected ↔
      c = zeroMint ∨ q = zeroMint := by
  rw [identity_eq]
  by_cases h1 : c = zeroMint <;> by_cases h2 : q = zeroMint <;> by_cases h3 : c = q <;>
    by_cases h4 : d = 6 <;> simp [h1, h2, h3, h4]

/-- `IdentityAddressMismatch` exactly when both addresses are real but different. -/
theorem identity_mismatch_iff {c q : Mint} {d : Nat} :
    identityPriceBoundsByAddressEquality c q d = .error .identityAddressMismatch ↔
      c ≠ zeroMint ∧ q ≠ zeroMint ∧ c ≠ q := by
  rw [identity_eq]
  by_cases h1 : c = zeroMint <;> by_cases h2 : q = zeroMint <;> by_cases h3 : c = q <;>
    by_cases h4 : d = 6 <;> simp [h1, h2, h3, h4]

/-- `InvalidDecimals` exactly when the mints are one real address but its authenticated
    decimals are not 6. -/
theorem identity_decimals_iff {c q : Mint} {d : Nat} :
    identityPriceBoundsByAddressEquality c q d = .error .invalidDecimals ↔
      c ≠ zeroMint ∧ c = q ∧ d ≠ 6 := by
  rw [identity_eq]
  by_cases h1 : c = zeroMint <;> by_cases h2 : q = zeroMint <;> by_cases h3 : c = q <;>
    by_cases h4 : d = 6 <;> simp [h1, h2, h3, h4] <;> (subst h3; simp_all)

/-- The identity band is a band `checked_price_bounds` itself accepts, with no width:
    `p_lo = p_hi`. -/
theorem identity_bounds_checked {c q : Mint} {d : Nat} {b : PriceBoundsQ64}
    (h : identityPriceBoundsByAddressEquality c q d = .ok b) :
    b.pLo = b.pHi ∧ checkedPriceBounds b.pLo b.pHi = .ok b := by
  obtain ⟨-, -, -, rfl⟩ := identity_ok_iff.mp h
  exact ⟨rfl, rfl⟩

/-- With the identity band, valuing collateral is the identity at both prices: every `u64`
    amount of atoms is worth exactly that many quote units, no rounding in either direction.
    The decimals are the 6 the function just checked (the mint is the quote mint). -/
theorem identity_quote_value {c q : Mint} {d : Nat} {b : PriceBoundsQ64} {a : Nat}
    (h : identityPriceBoundsByAddressEquality c q d = .ok b) (ha : a ≤ U64_MAX) :
    quoteE6FloorWide a b.pLo d = .ok a ∧ quoteE6FloorWide a b.pHi d = .ok a := by
  obtain ⟨-, -, rfl, rfl⟩ := identity_ok_iff.mp h
  exact ⟨quoteE6FloorWide_identity ha, quoteE6FloorWide_identity ha⟩

/-- With the identity band, debiting and paying out a quote amount move exactly that many
    atoms at both prices: neither the user nor the vault loses a rounding unit. Hypothesis:
    `q · 10^6 < 2^192`, which every `u64` quote satisfies (see `identity_u64_fits`). -/
theorem identity_atoms {c q' : Mint} {d : Nat} {b : PriceBoundsQ64} {q : Nat}
    (h : identityPriceBoundsByAddressEquality c q' d = .ok b) (hq : q * 1000000 < 2 ^ 192) :
    atomsDebitCeilWide q b.pLo d = .ok q ∧ atomsPayoutFloorWide q b.pLo d = .ok q ∧
      atomsDebitCeilWide q b.pHi d = .ok q ∧ atomsPayoutFloorWide q b.pHi d = .ok q := by
  obtain ⟨-, -, rfl, rfl⟩ := identity_ok_iff.mp h
  have := atoms_identity hq
  exact ⟨this.1, this.2, this.1, this.2⟩

/-- Every `u64` quote amount meets the hypothesis of `identity_atoms`. -/
theorem identity_u64_fits {q : Nat} (hq : q ≤ U64_MAX) : q * 1000000 < 2 ^ 192 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hq) (by unfold U64_MAX; decide)

/-- With the identity band, the margin credit of `a` atoms is exactly half of `a` (the 50 %
    collateral factor, rounded down), and nothing is lost to the price conversion. -/
theorem identity_credit {c q : Mint} {d : Nat} {b : PriceBoundsQ64} {a : Nat}
    (h : identityPriceBoundsByAddressEquality c q d = .ok b) (ha : a ≤ U64_MAX) :
    creditedQuoteE6Wide a b.pLo d = .ok (a / 2) := by
  obtain ⟨-, -, rfl, rfl⟩ := identity_ok_iff.mp h
  rw [creditedQuoteE6Wide_eval (s := 1000000) rfl (by unfold Q64; decide) ha
    (by unfold Q64 U128_MAX; decide)]
  rw [show Q64 * E6 = 1000000 * Q64 by unfold E6; exact Nat.mul_comm _ _,
    Nat.mul_div_cancel a (D_pos (d := 6) rfl)]
  unfold CF_BPS BPS
  congr 1
  omega

/-- With the identity band, the displayed sub-atom impairment bound is exactly one quote unit:
    one atom is worth one quote unit. -/
theorem identity_impairment {c q : Mint} {d : Nat} {b : PriceBoundsQ64}
    (h : identityPriceBoundsByAddressEquality c q d = .ok b) :
    displayedSubatomImpairmentBoundQuoteE6 b d = .ok 1 := by
  obtain ⟨-, -, rfl, rfl⟩ := identity_ok_iff.mp h
  rfl

/-! ## Authenticated quote cap -/

/-- Capping a wide quote value by an authenticated amount returns the smaller of the two: the
    result never exceeds the authenticated amount and never exceeds the value (no truncation
    of the low limb). Hypothesis: the cap is a `u64` (its Rust type). -/
theorem capQuoteWideAuth_eq_min {v c : Nat} (hc : c ≤ U64_MAX) :
    capQuoteWideAuth v (AuthenticatedQuoteCap.fromAuthenticatedParent c) = min v c :=
  capQuoteWide_eq_min hc

/-! ## `U256` constants and equality -/

/-- `U256::ZERO` and `U256::ONE` of the limb mirror are 0 and 1; the `MAX` limbs spell
    `2^256 − 1`. -/
theorem u256_constants :
    Limbs.U256.ZERO.toNat = U256_ZERO ∧ Limbs.U256.ONE.toNat = U256_ONE ∧
      limbsMax.toNat = U256_MAX' := by
  refine ⟨rfl, rfl, ?_⟩
  unfold limbsMax Limbs.U256.toNat U256_MAX' U256_MAX
  decide

/-- `U256::MAX` is the largest `U256`, and adding one to it is refused with `U256Overflow`. -/
theorem u256_max_top (x : Limbs.U256) :
    x.toNat ≤ limbsMax.toNat ∧ Spec.checkedAdd limbsMax.toNat 1 = .error .u256Overflow := by
  have h := (u256_constants).2.2
  unfold U256_MAX' U256_MAX at h
  have hx := ColadaEngine.Proofs.U256.toNat_lt x
  rw [h]
  refine ⟨by omega, ?_⟩
  unfold Spec.checkedAdd
  simp

/-- The derived `PartialEq` of `U256` (limb-wise equality) is equality of the numbers: two
    wide amounts compare equal exactly when they are the same amount. -/
theorem u256_eq_iff (x y : Limbs.U256) : x = y ↔ x.toNat = y.toNat := by
  constructor
  · intro h; rw [h]
  · intro h
    obtain ⟨a0, a1, a2, a3⟩ := x
    obtain ⟨b0, b1, b2, b3⟩ := y
    unfold Limbs.U256.toNat at h
    simp only at h
    have ha0 := a0.toNat_lt; have ha1 := a1.toNat_lt; have ha2 := a2.toNat_lt
    have hb0 := b0.toNat_lt; have hb1 := b1.toNat_lt; have hb2 := b2.toNat_lt
    have e0 : a0.toNat = b0.toNat := by omega
    have e1 : a1.toNat = b1.toNat := by omega
    have e2 : a2.toNat = b2.toNat := by omega
    have e3 : a3.toNat = b3.toNat := by omega
    rw [UInt64.toNat_inj.mp e0, UInt64.toNat_inj.mp e1, UInt64.toNat_inj.mp e2,
      UInt64.toNat_inj.mp e3]

end ColadaEngine.Identity
