/-
  Hand specification of unextracted wrapper code: the two limit rules of the net exposure test in
  `open_finalize` (programs/colada-wrapper, `instructions/collateral_vnext.rs`, at the program
  candidate 65ad1449), read from the wrapper source. Nothing here is extracted and the wrapper is
  not translated. The wrapper reads the market's limit `raw` (bps of the backing, 16 bits, market
  bytes 456..458) and reads 0 as 1,000; when the limit read is 10,000 or more it skips the test;
  otherwise it refuses the open with `NetExposureLimitExceeded` (131) when
  `net_exposure_within_limit` answers false. The test runs when the open has no secure step
  (`secure_next` is none), and not otherwise; `buy` is `signed_delta_quote_e6 > 0`.
-/
module
public import Spec.NetM
@[expose] public section

namespace RealSpec.WrapperNetGate
open RealSpec.NetM (within lead within_false_iff within_of_lead_zero)

/-- The limit the wrapper uses: the market's value, 0 read as 1,000 bps. -/
def limitRead (raw : Nat) : Nat := if raw = 0 then 1000 else raw

/-- The wrapper's net gate: `none` lets the open go on, `some 131` refuses it
    (`NetExposureLimitExceeded`). With a secure step, or a limit read of 10,000 bps or more, there
    is no test; otherwise the open is refused exactly when `within` answers false at the limit
    read. -/
def gate (secure : Bool) (side : Option Nat) (gross : Nat) (buy : Bool) (point backing raw : Nat) :
    Option Nat :=
  if secure = false ∧ limitRead raw < 10000 ∧
      within side gross buy point backing (limitRead raw) = false then some 131
  else none

/-- A stored limit of 0 is the limit 1,000 bps. -/
theorem gate_zero (secure : Bool) (side : Option Nat) (gross : Nat) (buy : Bool)
    (point backing : Nat) :
    gate secure side gross buy point backing 0 = gate secure side gross buy point backing 1000 := by
  simp [gate, limitRead]

/-- A limit of 10,000 bps or more turns the test off: the gate lets every open go on. -/
theorem gate_skip {raw : Nat} (hr : 10000 ≤ raw) (secure : Bool) (side : Option Nat)
    (gross : Nat) (buy : Bool) (point backing : Nat) :
    gate secure side gross buy point backing raw = none := by
  have h0 : raw ≠ 0 := by omega
  have hl : limitRead raw = raw := if_neg h0
  simp only [gate, hl]
  rw [if_neg (by omega)]

/-- With a secure step there is no test. -/
theorem gate_secure (side : Option Nat) (gross : Nat) (buy : Bool) (point backing raw : Nat) :
    gate true side gross buy point backing raw = none := by
  simp [gate]

/-- Below 10,000 bps, without a secure step, an open with side aggregates of long base `long` is
    refused exactly when its lead valued at the point passes the limit read:
    `backing · limitRead raw · 2^64 < lead · point · 10000`. -/
theorem gate_refuses_iff {raw : Nat} (hr : limitRead raw < 10000) (long gross : Nat) (buy : Bool)
    (point backing : Nat) :
    gate false (some long) gross buy point backing raw = some 131 ↔
      backing * limitRead raw * 2 ^ 64 < lead buy long gross * point * 10000 := by
  rw [← within_false_iff]
  unfold gate
  by_cases hw : within (some long) gross buy point backing (limitRead raw) = false
  · rw [if_pos ⟨rfl, hr, hw⟩]; exact ⟨fun _ => hw, fun _ => rfl⟩
  · rw [if_neg (fun h => hw h.2.2)]; exact ⟨(fun h => nomatch h), fun h => absurd h hw⟩

/-- A stored limit of 0, without a secure step, refuses exactly the opens whose lead valued at the
    point passes 1,000 bps (10 %) of the backing. -/
theorem gate_zero_refuses_iff (long gross : Nat) (buy : Bool) (point backing : Nat) :
    gate false (some long) gross buy point backing 0 = some 131 ↔
      backing * 1000 * 2 ^ 64 < lead buy long gross * point * 10000 :=
  gate_refuses_iff (raw := 0) (by decide) long gross buy point backing

/-- An open whose side is not ahead after it (lead 0) goes on, whatever the stored limit. -/
theorem gate_behind {long gross : Nat} {buy : Bool} (hl : lead buy long gross = 0)
    (secure : Bool) (point backing raw : Nat) :
    gate secure (some long) gross buy point backing raw = none := by
  unfold gate
  rw [within_of_lead_zero hl]
  simp

/-- A candidate without side aggregates goes on, whatever the stored limit. -/
theorem gate_no_side (secure : Bool) (gross : Nat) (buy : Bool) (point backing raw : Nat) :
    gate secure none gross buy point backing raw = none := by
  simp [gate, within]

/-- The gate answers `none` or `some 131`. -/
theorem gate_cases (secure : Bool) (side : Option Nat) (gross : Nat) (buy : Bool)
    (point backing raw : Nat) :
    gate secure side gross buy point backing raw = none ∨
      gate secure side gross buy point backing raw = some 131 := by
  unfold gate
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

end RealSpec.WrapperNetGate
