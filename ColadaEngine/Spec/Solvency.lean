/-
  Recognized balance-sheet partitions and the atoms free for users.
  Rust source: colada-engine/src/solvency.rs (whole file).

  Every field is a `Nat` holding the value of a Rust `u64` field; the theorems state the `u64`
  range as a hypothesis wherever it matters.
-/
import ColadaEngine.Spec.Margin

namespace ColadaEngine

/-- `SolvencyError` (solvency.rs:5), same variants and order as the Rust enum. -/
inductive SolvencyError where
  /-- The vault or recognized balance cannot cover the supplied partitions. -/
  | invalidAccountData
  /-- Adding the nonfree partitions exceeded the integer range. -/
  | arithmeticOverflow
  deriving DecidableEq, Repr

/-- `LedgerView` (solvency.rs:14): balances in atoms; vault donations are not recognized funds. -/
structure LedgerView where
  recognizedRawAtoms : Nat
  seedAtoms : Nat
  allocatedUserAtomsTotal : Nat
  backingAtoms : Nat
  atomClaimsPayableTotal : Nat
  vaultRawAtoms : Nat
  deriving DecidableEq, Repr

/-- `u64::checked_add`. -/
def Solvency.checkedAddU64 (a b : Nat) : Option Nat :=
  if a + b > U64_MAX then none else some (a + b)

open Solvency (checkedAddU64)

/-- `LedgerView::free_user_atoms_total` (solvency.rs:25): the recognized atoms that belong to no
    partition (seed, allocated user margin, backing, claims payable), i.e. what is still free for
    users; refuses a vault holding less than the recognized balance, and a recognized balance
    smaller than its partitions. -/
def LedgerView.freeUserAtomsTotal (l : LedgerView) : Except SolvencyError Nat :=
  if l.vaultRawAtoms < l.recognizedRawAtoms then .error .invalidAccountData else
  match (checkedAddU64 l.seedAtoms l.allocatedUserAtomsTotal).bind
      (fun value => checkedAddU64 value l.backingAtoms) |>.bind
      (fun value => checkedAddU64 value l.atomClaimsPayableTotal) with
  | none => .error .arithmeticOverflow
  | some recognizedNonfreeAtoms =>
    if l.recognizedRawAtoms < recognizedNonfreeAtoms then .error .invalidAccountData
    else .ok (l.recognizedRawAtoms - recognizedNonfreeAtoms)

/-! Vectors from colada-engine/tests/solvency.rs. -/

/-- The ledger of `recognized_balance_vectors`. -/
def Solvency.vectorLedger : LedgerView :=
  { recognizedRawAtoms := 100, seedAtoms := 11, allocatedUserAtomsTotal := 19, backingAtoms := 13,
    atomClaimsPayableTotal := 17, vaultRawAtoms := 100 }

example : Solvency.vectorLedger.freeUserAtomsTotal = .ok 40 := by decide
example : { Solvency.vectorLedger with vaultRawAtoms := 99 }.freeUserAtomsTotal
    = .error .invalidAccountData := by decide
example : { Solvency.vectorLedger with recognizedRawAtoms := 59 }.freeUserAtomsTotal
    = .error .invalidAccountData := by decide
example : { Solvency.vectorLedger with seedAtoms := U64_MAX }.freeUserAtomsTotal
    = .error .arithmeticOverflow := by decide

/-- `partition_vectors`: (recognized, seed, allocated, backing, claims, vault, free). -/
example : [(3000, 0, 0, 2000, 0, 3000, 1000), (110261, 0, 7000, 102600, 661, 110261, 0),
    (269511, 0, 7000, 230000, 32511, 269511, 0), (800, 0, 0, 800, 0, 800, 0),
    (12, 0, 0, 12, 0, 12, 0), (80, 0, 0, 70, 10, 80, 0)].all
      (fun (r, s, a, b, c, v, f) =>
        LedgerView.freeUserAtomsTotal ⟨r, s, a, b, c, v⟩ == .ok f) := by decide

end ColadaEngine
