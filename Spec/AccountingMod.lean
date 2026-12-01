/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.ConvertM
public import Spec.OpenAllocation

/-!
# Hand specification of the functions of `accounting/mod.rs`

Hand specification of the functions of `accounting/mod.rs` (programs/engine at the program
candidate d8a4d29f), on integers; nothing here is extracted: the maintenance check of a
liquidation `validate_maintenance_liquidation_vnext` (mod.rs:191), the binding check
`require_same_binding` (:334), the store of a live liability candidate
`LiveLiabilityCandidate::store` (:57), and the eight error constructors (:294–:331). A refusal is
the code of its error. `validate_vault_ledger` (:352) is specified in `Spec/OpenAllocation.lean`
(`marketFree`); its properties are stated at the end of this file.

A hand-written model: `Interface.AccountingMod` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.AccountingMod
open ColadaEngineM

/-! ### Error codes (`ColadaError`, error.rs) -/

/-- `Overflow`. -/
def OVERFLOW : Nat := 12
/-- `Underflow`. -/
def UNDERFLOW : Nat := 13
/-- `InvalidOraclePrice`. -/
def INVALID_PRICE : Nat := 29
/-- `InvalidCollateralProfile`. -/
def INVALID_PROFILE : Nat := 72
/-- `CollateralProfileMismatch`. -/
def PROFILE : Nat := 73
/-- `CollateralLedgerMismatch`. -/
def LEDGER : Nat := 74
/-- `OperationSequenceMismatch`. -/
def SEQUENCE : Nat := 75
/-- `CollateralAllocationMismatch`. -/
def ALLOCATION : Nat := 76
/-- `CollateralConservationViolation`. -/
def CONSERVATION : Nat := 77
/-- `PositionAboveMaintenance`. -/
def ABOVE_MAINTENANCE : Nat := 108
/-- `CoverageRefused`. -/
def COVERAGE : Nat := 126

/-! ### `validate_maintenance_liquidation_vnext` (mod.rs:191) -/

/-- `i128::MAX`. -/
def I128_MAX : Int := 2 ^ 127 - 1

/-- The collateral value of `atoms` at the low price `pLo`, in quote units with six decimals,
    rounded down, for a collateral of scale `s`: `⌊atoms · pLo · 10^6 / (s · 2^64)⌋`
    (`quote_e6_floor_wide`). -/
def collateralValue (atoms pLo s : Nat) : Nat := atoms * pLo * E6 / (s * Q64)

/-- The maintenance requirement of a notional at `bps` basis points, rounded up:
    `⌈notional · bps / 10000⌉` (`initial_margin_requirement`, called with the maintenance rate). -/
def requirement (notional bps : Nat) : Nat := (notional * bps + 9999) / 10000

/-- `validate_maintenance_liquidation_vnext`: the maintenance rule of a liquidation. The collateral
    value of the allocated atoms at the low price is computed first: refused with
    `InvalidCollateralProfile` outside 6 to 9 decimals, with `InvalidOraclePrice` for a zero low
    price, with `Overflow` when the value does not fit in `u64`. The equity is that value plus the
    owner delta (a signed quote amount): `Overflow` when it is above `i128::MAX`. The model takes
    `delta` as any integer and checks the upper bound only; for the Rust's `i128` delta the equity
    is never below `i128::MIN`, the value being non-negative (`maintenance_ok_equity_fits`). The
    requirement is the maintenance rate of the notional, rounded up: `Overflow` when it does not
    fit in `u64`. A position whose equity is above the requirement is refused with
    `PositionAboveMaintenance`; otherwise the answer is the equity and the requirement. -/
def maintenance (atoms : Nat) (delta : Int) (notional bps pLo decimals : Nat) :
    Except Nat (Int × Nat) :=
  match collateralScale decimals with
  | .error _ => .error INVALID_PROFILE
  | .ok s =>
    if pLo = 0 then .error INVALID_PRICE
    else if U64_MAX < collateralValue atoms pLo s then .error OVERFLOW
    else if I128_MAX < (collateralValue atoms pLo s : Int) + delta then .error OVERFLOW
    else if U64_MAX < requirement notional bps then .error OVERFLOW
    else if (requirement notional bps : Int) < (collateralValue atoms pLo s : Int) + delta then
      .error ABOVE_MAINTENANCE
    else .ok ((collateralValue atoms pLo s : Int) + delta, requirement notional bps)

/-! ### `require_same_binding` (mod.rs:334) -/

/-- `require_same_binding`: `CollateralProfileMismatch` unless the margin names the given market,
    market incarnation, collateral descriptor and descriptor hash (`same`). -/
def binding (same : Bool) : Except Nat Unit :=
  if same then .ok () else .error PROFILE

/-! ### Properties -/

/-- `requirement` is the notional times the rate over 10000, rounded up: the least `r` with
    `notional · bps ≤ r · 10000`. -/
theorem requirement_spec (notional bps : Nat) :
    notional * bps ≤ requirement notional bps * 10000 ∧
      (requirement notional bps = 0 ∨ (requirement notional bps - 1) * 10000 < notional * bps) := by
  unfold requirement
  omega

/-- `collateralValue` is the value rounded down: the largest `q` with
    `q · s · 2^64 ≤ atoms · pLo · 10^6`, for a positive scale. -/
theorem collateralValue_spec {atoms pLo s : Nat} (hs : 0 < s) :
    collateralValue atoms pLo s * (s * Q64) ≤ atoms * pLo * E6 ∧
      atoms * pLo * E6 < (collateralValue atoms pLo s + 1) * (s * Q64) := by
  unfold collateralValue
  have hd : 0 < s * Q64 := Nat.mul_pos hs (by unfold Q64; exact Nat.two_pow_pos 64)
  refine ⟨Nat.div_mul_le_self _ _, ?_⟩
  have h1 := Nat.div_add_mod (atoms * pLo * E6) (s * Q64)
  have h2 := Nat.mod_lt (atoms * pLo * E6) hd
  generalize atoms * pLo * E6 = n at h1 h2 ⊢
  generalize s * Q64 = dd at h1 h2 hd ⊢
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / dd) dd]
  omega

set_option linter.deprecated false in
/-- An admitted liquidation: the decimals have a scale `s`, the low price is not 0, the collateral
    value and the requirement fit in `u64`, the equity is at most `i128::MAX`, the equity is at most
    the requirement, and the answer is the equity and the requirement. For an `i128` delta, the
    Rust's input type, `maintenance_ok_equity_fits` adds that the equity is at least `i128::MIN`. -/
theorem maintenance_ok {atoms : Nat} {delta : Int} {notional bps pLo d : Nat} {e : Int} {r : Nat}
    (h : maintenance atoms delta notional bps pLo d = .ok (e, r)) :
    ∃ s, collateralScale d = .ok s ∧ pLo ≠ 0 ∧ collateralValue atoms pLo s ≤ U64_MAX ∧
      (collateralValue atoms pLo s : Int) + delta ≤ I128_MAX ∧
      requirement notional bps ≤ U64_MAX ∧
      (collateralValue atoms pLo s : Int) + delta ≤ (requirement notional bps : Int) ∧
      e = (collateralValue atoms pLo s : Int) + delta ∧ r = requirement notional bps := by
  unfold maintenance at h
  cases hs : collateralScale d with
  | error x => rw [hs] at h; cases h
  | ok s =>
    rw [hs] at h
    dsimp only at h
    by_cases h1 : pLo = 0
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1] at h
    by_cases h2 : U64_MAX < collateralValue atoms pLo s
    · rw [if_pos h2] at h; cases h
    rw [if_neg h2] at h
    by_cases h3 : I128_MAX < (collateralValue atoms pLo s : Int) + delta
    · rw [if_pos h3] at h; cases h
    rw [if_neg h3] at h
    by_cases h4 : U64_MAX < requirement notional bps
    · rw [if_pos h4] at h; cases h
    rw [if_neg h4] at h
    by_cases h5 : (requirement notional bps : Int) < (collateralValue atoms pLo s : Int) + delta
    · rw [if_pos h5] at h; cases h
    rw [if_neg h5] at h
    cases h
    exact ⟨s, rfl, h1, by omega, by omega, by omega, by omega, rfl, rfl⟩

/-- For an `i128` delta (at least `i128::MIN = -2^127`, the Rust's input type), the equity of an
    admitted liquidation fits in `i128`: at least `-2^127`, the collateral value being
    non-negative, and at most `i128::MAX` (`maintenance_ok`). -/
theorem maintenance_ok_equity_fits {atoms : Nat} {delta : Int} {notional bps pLo d : Nat}
    {e : Int} {r : Nat} (h : maintenance atoms delta notional bps pLo d = .ok (e, r))
    (hd : -2 ^ 127 ≤ delta) : -2 ^ 127 ≤ e ∧ e ≤ I128_MAX := by
  obtain ⟨s, -, -, -, h4, -, -, he, -⟩ := maintenance_ok h
  omega

set_option linter.deprecated false in
/-- The converse: under these conditions the liquidation is admitted with the equity and the
    requirement. -/
theorem maintenance_of {atoms : Nat} {delta : Int} {notional bps pLo d s : Nat}
    (hs : collateralScale d = .ok s) (h1 : pLo ≠ 0) (h2 : collateralValue atoms pLo s ≤ U64_MAX)
    (h3 : (collateralValue atoms pLo s : Int) + delta ≤ I128_MAX)
    (h4 : requirement notional bps ≤ U64_MAX)
    (h5 : (collateralValue atoms pLo s : Int) + delta ≤ (requirement notional bps : Int)) :
    maintenance atoms delta notional bps pLo d =
      .ok ((collateralValue atoms pLo s : Int) + delta, requirement notional bps) := by
  unfold maintenance
  rw [hs]
  dsimp only
  rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- Outside 6 to 9 decimals: `InvalidCollateralProfile`. -/
theorem maintenance_decimals {atoms : Nat} {delta : Int} {notional bps pLo d : Nat} {x : MathError}
    (hs : collateralScale d = .error x) :
    maintenance atoms delta notional bps pLo d = .error INVALID_PROFILE := by
  unfold maintenance
  rw [hs]

/-- A zero low price, with decimals that have a scale: `InvalidOraclePrice`. -/
theorem maintenance_zero_price {atoms : Nat} {delta : Int} {notional bps d s : Nat}
    (hs : collateralScale d = .ok s) :
    maintenance atoms delta notional bps 0 d = .error INVALID_PRICE := by
  unfold maintenance
  rw [hs]
  rfl

set_option linter.deprecated false in
/-- A collateral value above `u64::MAX`: `Overflow`. -/
theorem maintenance_value_overflow {atoms : Nat} {delta : Int} {notional bps pLo d s : Nat}
    (hs : collateralScale d = .ok s) (h1 : pLo ≠ 0) (h2 : U64_MAX < collateralValue atoms pLo s) :
    maintenance atoms delta notional bps pLo d = .error OVERFLOW := by
  unfold maintenance
  rw [hs]
  dsimp only
  rw [if_neg h1, if_pos h2]

set_option linter.deprecated false in
/-- An equity above `i128::MAX`: `Overflow`. -/
theorem maintenance_equity_overflow {atoms : Nat} {delta : Int} {notional bps pLo d s : Nat}
    (hs : collateralScale d = .ok s) (h1 : pLo ≠ 0) (h2 : collateralValue atoms pLo s ≤ U64_MAX)
    (h3 : I128_MAX < (collateralValue atoms pLo s : Int) + delta) :
    maintenance atoms delta notional bps pLo d = .error OVERFLOW := by
  unfold maintenance
  rw [hs]
  dsimp only
  rw [if_neg h1, if_neg (by omega), if_pos h3]

set_option linter.deprecated false in
/-- A requirement above `u64::MAX`: `Overflow`. -/
theorem maintenance_requirement_overflow {atoms : Nat} {delta : Int} {notional bps pLo d s : Nat}
    (hs : collateralScale d = .ok s) (h1 : pLo ≠ 0) (h2 : collateralValue atoms pLo s ≤ U64_MAX)
    (h3 : (collateralValue atoms pLo s : Int) + delta ≤ I128_MAX)
    (h4 : U64_MAX < requirement notional bps) :
    maintenance atoms delta notional bps pLo d = .error OVERFLOW := by
  unfold maintenance
  rw [hs]
  dsimp only
  rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_pos h4]

set_option linter.deprecated false in
/-- An equity above the requirement: `PositionAboveMaintenance`. -/
theorem maintenance_above {atoms : Nat} {delta : Int} {notional bps pLo d s : Nat}
    (hs : collateralScale d = .ok s) (h1 : pLo ≠ 0) (h2 : collateralValue atoms pLo s ≤ U64_MAX)
    (h3 : (collateralValue atoms pLo s : Int) + delta ≤ I128_MAX)
    (h4 : requirement notional bps ≤ U64_MAX)
    (h5 : (requirement notional bps : Int) < (collateralValue atoms pLo s : Int) + delta) :
    maintenance atoms delta notional bps pLo d = .error ABOVE_MAINTENANCE := by
  unfold maintenance
  rw [hs]
  dsimp only
  rw [if_neg h1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h5]

/-- The collateral value grows with the atoms and the low price. -/
theorem collateralValue_mono {a a' p p' s : Nat} (ha : a' ≤ a) (hp : p' ≤ p) :
    collateralValue a' p' s ≤ collateralValue a p s := by
  unfold collateralValue
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hp)

/-- The requirement grows with the notional and the rate. -/
theorem requirement_mono {n n' b b' : Nat} (hn : n ≤ n') (hb : b ≤ b') :
    requirement n b ≤ requirement n' b' := by
  unfold requirement
  apply Nat.div_le_div_right
  exact Nat.add_le_add_right (Nat.mul_le_mul hn hb) _

/-- An admitted liquidation stays admitted with fewer allocated atoms, a lower low price (not 0),
    a lower owner delta, or a larger notional or rate whose requirement still fits in `u64`; the
    equity is then at most, the requirement at least, the ones before. -/
theorem maintenance_mono {atoms atoms' : Nat} {delta delta' : Int}
    {notional notional' bps bps' pLo pLo' d : Nat} {e : Int} {r : Nat}
    (h : maintenance atoms delta notional bps pLo d = .ok (e, r))
    (ha : atoms' ≤ atoms) (hd : delta' ≤ delta) (hp : pLo' ≤ pLo) (hp0 : pLo' ≠ 0)
    (hn : notional ≤ notional') (hb : bps ≤ bps') (hr : requirement notional' bps' ≤ U64_MAX) :
    ∃ e' r', maintenance atoms' delta' notional' bps' pLo' d = .ok (e', r') ∧ e' ≤ e ∧ r ≤ r' := by
  obtain ⟨s, hs, -, h2, h3, -, h5, rfl, rfl⟩ := maintenance_ok h
  have hv := collateralValue_mono (s := s) ha hp
  have hq := requirement_mono hn hb
  exact ⟨_, _, maintenance_of hs hp0 (by omega) (by omega) hr (by omega), by omega, hq⟩

/-- `binding` accepts exactly when the four fields match. -/
theorem binding_ok_iff (same : Bool) : binding same = .ok () ↔ same = true := by
  unfold binding
  cases same <;> simp

/-! ### `validate_vault_ledger` (mod.rs:352): `RealSpec.OpenAllocation.marketFree` -/

section Ledger
open RealSpec.OpenAllocation (Margin nonfree marketFree)

set_option linter.deprecated false in
/-- The ledger check accepts exactly when the vault holds at least the recognized raw atoms and the
    atoms that are not free (seed, allocated user, backing and payable claim atoms) sum to at most
    `u64::MAX` and to at most the recognized raw atoms; it then answers the market's free atoms,
    the recognized raw atoms minus those that are not free. -/
theorem marketFree_ok_iff (g : Margin) (vault f : Nat) :
    marketFree g vault = .ok f ↔
      g.recognized ≤ vault ∧ nonfree g ≤ RealSpec.OpenAllocation.U64_MAX ∧
        nonfree g ≤ g.recognized ∧ f = g.recognized - nonfree g := by
  unfold marketFree
  by_cases h1 : vault < g.recognized
  · rw [if_pos h1]
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; omega
  rw [if_neg h1]
  by_cases h2 : RealSpec.OpenAllocation.U64_MAX < nonfree g
  · rw [if_pos h2]
    constructor
    · intro h; cases h
    · rintro ⟨-, h, -⟩; omega
  rw [if_neg h2]
  by_cases h3 : g.recognized < nonfree g
  · rw [if_pos h3]
    constructor
    · intro h; cases h
    · rintro ⟨-, -, h, -⟩; omega
  rw [if_neg h3]
  constructor
  · intro h
    cases h
    exact ⟨by omega, by omega, by omega, rfl⟩
  · rintro ⟨-, -, -, rfl⟩
    rfl

set_option linter.deprecated false in
/-- A vault holding fewer raw atoms than the market recognizes: `CollateralLedgerMismatch`. -/
theorem marketFree_vault {g : Margin} {vault : Nat} (h : vault < g.recognized) :
    marketFree g vault = .error LEDGER := by
  unfold marketFree
  rw [if_pos h]
  rfl

set_option linter.deprecated false in
/-- Atoms that are not free summing above `u64::MAX`: `Overflow`. -/
theorem marketFree_overflow {g : Margin} {vault : Nat} (h1 : g.recognized ≤ vault)
    (h2 : RealSpec.OpenAllocation.U64_MAX < nonfree g) :
    marketFree g vault = .error OVERFLOW := by
  unfold marketFree
  rw [if_neg (by omega), if_pos h2]
  rfl

set_option linter.deprecated false in
/-- More atoms that are not free than recognized raw atoms: `CollateralLedgerMismatch`. -/
theorem marketFree_mismatch {g : Margin} {vault : Nat} (h1 : g.recognized ≤ vault)
    (h2 : nonfree g ≤ RealSpec.OpenAllocation.U64_MAX) (h3 : g.recognized < nonfree g) :
    marketFree g vault = .error LEDGER := by
  unfold marketFree
  rw [if_neg (by omega), if_neg (by omega), if_pos h3]
  rfl

end Ledger

end RealSpec.AccountingMod
