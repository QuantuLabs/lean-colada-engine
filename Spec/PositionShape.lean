/-
  Specification of `validate_position_shape` (`accounting/solvency.rs:355`) at commit d8a4d29f:
  the check of an open position that a decrease, an increase, a terminal entry and the solvency
  contribution of a position make first. A refusal is the code of its error.
-/
module
@[expose] public section

namespace RealSpec.PositionShape

/-- `InvalidAccountData`. -/
def INVALID_DATA : Nat := 2 ^ 32 + 2
/-- `i64::MIN`. -/
def I64_MIN : Int := -2 ^ 63
/-- `i128::MIN`. -/
def I128_MIN : Int := -2 ^ 127
/-- `u64::MAX`. -/
def U64_MAX : Int := 2 ^ 64 - 1

/-- The fields of a position that `validate_position_shape` reads: whether its status is `Open`,
    its signed size, entry price, entry notional, pnl remainder, funding checkpoint, funding
    remainder, terminal gross credit and locked fee rate (bps). -/
structure Pos where
  isOpen : Bool
  size : Int
  entryPrice : Nat
  notional : Nat
  pnlRemainder : Int
  fundingCheckpoint : Int
  fundingRemainder : Int
  grossCredit : Nat
  feeBps : Nat

/-- The funding remainder test of the Rust: `u64::try_from` of the remainder succeeds, with a
    value below the absolute value of the size. -/
abbrev Pos.remainderFits (p : Pos) : Prop :=
  0 ≤ p.fundingRemainder ∧ p.fundingRemainder ≤ U64_MAX ∧ p.fundingRemainder < p.size.natAbs

/-- `validate_position_shape`: the ten tests of the Rust in their order; a position that fails
    one of them is refused with `InvalidAccountData`. -/
def shape (p : Pos) : Except Nat Unit :=
  if p.isOpen = false then .error INVALID_DATA
  else if p.size = 0 then .error INVALID_DATA
  else if p.size = I64_MIN then .error INVALID_DATA
  else if p.entryPrice = 0 then .error INVALID_DATA
  else if p.notional ≠ p.size.natAbs then .error INVALID_DATA
  else if p.pnlRemainder ≠ 0 then .error INVALID_DATA
  else if p.fundingCheckpoint = I128_MIN then .error INVALID_DATA
  else if ¬ p.remainderFits then .error INVALID_DATA
  else if p.grossCredit ≠ 0 then .error INVALID_DATA
  else if ¬ (100 ≤ p.feeBps ∧ p.feeBps ≤ 5000) then .error INVALID_DATA
  else .ok ()

/-- A position of the shape the check accepts: `Open`; a size that is neither 0 nor `i64::MIN`;
    an entry price; an entry notional equal to the absolute value of the size; no pnl remainder;
    a funding checkpoint other than `i128::MIN`; a funding remainder at least 0 and below the
    absolute value of the size; no terminal gross credit; and a locked fee rate from 100 to 5,000
    bps. -/
def Pos.wellShaped (p : Pos) : Prop :=
  p.isOpen = true ∧ p.size ≠ 0 ∧ p.size ≠ I64_MIN ∧ p.entryPrice ≠ 0 ∧
    p.notional = p.size.natAbs ∧ p.pnlRemainder = 0 ∧ p.fundingCheckpoint ≠ I128_MIN ∧
    0 ≤ p.fundingRemainder ∧ p.fundingRemainder < p.size.natAbs ∧ p.grossCredit = 0 ∧
    100 ≤ p.feeBps ∧ p.feeBps ≤ 5000

theorem ite_error_ok {q : Prop} [Decidable q] {x : Nat} {b : Except Nat Unit}
    (h : (if q then .error x else b) = .ok ()) : ¬ q ∧ b = .ok () := by
  by_cases hq : q
  · rw [if_pos hq] at h; cases h
  · rw [if_neg hq] at h; exact ⟨hq, h⟩

theorem ite_error_code {q : Prop} [Decidable q] {x c : Nat} {b : Except Nat Unit}
    (hb : b = .error c → c = x) (h : (if q then .error x else b) = .error c) : c = x := by
  by_cases hq : q
  · rw [if_pos hq] at h; cases h; rfl
  · rw [if_neg hq] at h; exact hb h

/-- A position that passes the check has the shape it checks. -/
theorem shape_ok {p : Pos} (h : shape p = .ok ()) : p.wellShaped := by
  unfold shape at h
  obtain ⟨c1, h⟩ := ite_error_ok h
  obtain ⟨c2, h⟩ := ite_error_ok h
  obtain ⟨c3, h⟩ := ite_error_ok h
  obtain ⟨c4, h⟩ := ite_error_ok h
  obtain ⟨c5, h⟩ := ite_error_ok h
  obtain ⟨c6, h⟩ := ite_error_ok h
  obtain ⟨c7, h⟩ := ite_error_ok h
  obtain ⟨c8, h⟩ := ite_error_ok h
  obtain ⟨c9, h⟩ := ite_error_ok h
  obtain ⟨c10, -⟩ := ite_error_ok h
  have r8 : p.remainderFits := Decidable.byContradiction c8
  have r10 : 100 ≤ p.feeBps ∧ p.feeBps ≤ 5000 := Decidable.byContradiction c10
  refine ⟨?_, c2, c3, c4, Decidable.byContradiction c5, Decidable.byContradiction c6, c7, r8.1,
    r8.2.2, Decidable.byContradiction c9, r10.1, r10.2⟩
  cases e : p.isOpen
  · exact absurd e c1
  · rfl

/-- A position of the shape, whose size is that of an `i64`, passes the check. -/
theorem shape_of {p : Pos} (hb : p.size.natAbs ≤ 2 ^ 63) (h : p.wellShaped) :
    shape p = .ok () := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hr : p.remainderFits := ⟨h8, by unfold U64_MAX; omega, h9⟩
  unfold shape
  rw [if_neg (by simp [h1]), if_neg h2, if_neg h3, if_neg h4,
    if_neg (fun c => c h5), if_neg (fun c => c h6), if_neg h7, if_neg (fun c => c hr),
    if_neg (fun c => c h10), if_neg (fun c => c ⟨h11, h12⟩)]

/-- Every refusal of the check is `InvalidAccountData`. -/
theorem shape_error {p : Pos} {c : Nat} (h : shape p = .error c) : c = INVALID_DATA := by
  unfold shape at h
  iterate 10 (refine ite_error_code (fun h => ?_) h)
  cases h

end RealSpec.PositionShape
