/-
  Proofs about the solvency specification (colada-engine/src/solvency.rs).
-/
import ColadaEngine.Spec.Solvency

namespace ColadaEngine

/-- Sum of the four recognized partitions that are not free for users. -/
def LedgerView.nonfree (l : LedgerView) : Nat :=
  l.seedAtoms + l.allocatedUserAtomsTotal + l.backingAtoms + l.atomClaimsPayableTotal

/-- Every field is a `u64` (the Rust field types). -/
def LedgerView.InRange (l : LedgerView) : Prop :=
  l.recognizedRawAtoms ≤ U64_MAX ∧ l.seedAtoms ≤ U64_MAX ∧ l.allocatedUserAtomsTotal ≤ U64_MAX ∧
    l.backingAtoms ≤ U64_MAX ∧ l.atomClaimsPayableTotal ≤ U64_MAX ∧ l.vaultRawAtoms ≤ U64_MAX

/-- Closed form of `free_user_atoms_total`: the vault check first, then `ArithmeticOverflow` when
    the four nonfree partitions do not add up within `u64` (whichever addition overflows first),
    then the subtraction. Holds for every input (the staged `checked_add`s overflow exactly when
    the total does, because the partial sums only grow). -/
theorem freeUserAtomsTotal_eq (l : LedgerView) :
    l.freeUserAtomsTotal =
      if l.vaultRawAtoms < l.recognizedRawAtoms then .error .invalidAccountData
      else if l.nonfree > U64_MAX then .error .arithmeticOverflow
      else if l.recognizedRawAtoms < l.nonfree then .error .invalidAccountData
      else .ok (l.recognizedRawAtoms - l.nonfree) := by
  obtain ⟨r, s, a, b, c, v⟩ := l
  simp only [LedgerView.freeUserAtomsTotal, LedgerView.nonfree, Solvency.checkedAddU64]
  by_cases hv : v < r
  · simp [hv]
  · simp only [hv, ite_false]
    by_cases h1 : s + a > U64_MAX
    · have : s + a + b + c > U64_MAX := by omega
      simp [h1, this]
    · by_cases h2 : s + a + b > U64_MAX
      · have : s + a + b + c > U64_MAX := by omega
        simp [h1, h2, this]
      · by_cases h3 : s + a + b + c > U64_MAX
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]; rfl

/-- What users may take out is exactly the recognized balance minus every nonfree partition, and
    it is returned only when the vault really holds the recognized balance: so the free atoms plus
    the seed, the allocated user margin, the backing and the claims payable add up to exactly the
    recognized atoms, which the vault covers. The free total never over-states what the vault can
    pay after every other claim on it. Holds for every input. -/
theorem freeUserAtomsTotal_ok_iff (l : LedgerView) (free : Nat) :
    l.freeUserAtomsTotal = .ok free ↔
      l.recognizedRawAtoms ≤ l.vaultRawAtoms ∧ l.nonfree ≤ l.recognizedRawAtoms ∧
        l.nonfree ≤ U64_MAX ∧ free + l.nonfree = l.recognizedRawAtoms := by
  rw [freeUserAtomsTotal_eq]
  by_cases h1 : l.vaultRawAtoms < l.recognizedRawAtoms
  · simp only [h1, ite_true, reduceCtorEq, false_iff]; omega
  · by_cases h2 : l.nonfree > U64_MAX
    · simp only [h1, h2, ite_true, ite_false, reduceCtorEq, false_iff]; omega
    · by_cases h3 : l.recognizedRawAtoms < l.nonfree
      · simp only [h1, h2, h3, ite_true, ite_false, reduceCtorEq, false_iff]; omega
      · simp only [h1, h2, h3, ite_false, Except.ok.injEq]; omega

/-- The free total is bounded by the vault after every other claim: `free + nonfree ≤ vault`.
    Holds for every input. -/
theorem freeUserAtomsTotal_le_vault (l : LedgerView) (free : Nat)
    (h : l.freeUserAtomsTotal = .ok free) : free + l.nonfree ≤ l.vaultRawAtoms := by
  have := (freeUserAtomsTotal_ok_iff l free).1 h
  omega

/-- The function fails exactly on the inconsistent ledgers: a vault holding less than the
    recognized balance, or partitions adding up to more than the recognized balance. Every
    consistent ledger succeeds.
    Hypothesis: `recognized_raw_atoms` is a `u64` (its Rust type), so a nonfree sum beyond `u64`
    always exceeds it. -/
theorem freeUserAtomsTotal_error_iff (l : LedgerView) (hr : l.recognizedRawAtoms ≤ U64_MAX) :
    (∃ e, l.freeUserAtomsTotal = .error e) ↔
      l.vaultRawAtoms < l.recognizedRawAtoms ∨ l.recognizedRawAtoms < l.nonfree := by
  rw [freeUserAtomsTotal_eq]
  by_cases h1 : l.vaultRawAtoms < l.recognizedRawAtoms
  · simp [h1]
  · by_cases h2 : l.nonfree > U64_MAX
    · simp only [h1, h2, ite_true, ite_false]; simp; omega
    · by_cases h3 : l.recognizedRawAtoms < l.nonfree
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

/-- Which error: `InvalidAccountData` when the vault is short, or when the partitions add up
    within `u64` but beyond the recognized balance; `ArithmeticOverflow` when the vault covers the
    recognized balance but the partitions do not add up within `u64`. Holds for every input. -/
theorem freeUserAtomsTotal_invalid_iff (l : LedgerView) :
    l.freeUserAtomsTotal = .error .invalidAccountData ↔
      l.vaultRawAtoms < l.recognizedRawAtoms ∨
        (l.nonfree ≤ U64_MAX ∧ l.recognizedRawAtoms < l.nonfree) := by
  rw [freeUserAtomsTotal_eq]
  by_cases h1 : l.vaultRawAtoms < l.recognizedRawAtoms
  · simp [h1]
  · by_cases h2 : l.nonfree > U64_MAX
    · simp only [h1, h2, ite_true, ite_false]; simp; omega
    · by_cases h3 : l.recognizedRawAtoms < l.nonfree
      · simp [h1, h2, h3]; omega
      · simp [h1, h2, h3]

/-- See `freeUserAtomsTotal_invalid_iff`. -/
theorem freeUserAtomsTotal_overflow_iff (l : LedgerView) :
    l.freeUserAtomsTotal = .error .arithmeticOverflow ↔
      l.recognizedRawAtoms ≤ l.vaultRawAtoms ∧ U64_MAX < l.nonfree := by
  rw [freeUserAtomsTotal_eq]
  by_cases h1 : l.vaultRawAtoms < l.recognizedRawAtoms
  · simp [h1]; omega
  · by_cases h2 : l.nonfree > U64_MAX
    · simp [h1, h2]; omega
    · by_cases h3 : l.recognizedRawAtoms < l.nonfree
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]

/-- A donation to the vault never creates free atoms: once the vault covers the recognized
    balance, any larger vault gives the same result. Holds for every input. -/
theorem freeUserAtomsTotal_donation (l : LedgerView) (vault' : Nat)
    (hv : l.recognizedRawAtoms ≤ l.vaultRawAtoms) (hv' : l.recognizedRawAtoms ≤ vault') :
    { l with vaultRawAtoms := vault' }.freeUserAtomsTotal = l.freeUserAtomsTotal := by
  rw [freeUserAtomsTotal_eq, freeUserAtomsTotal_eq]
  have a : ¬ vault' < l.recognizedRawAtoms := by omega
  have b : ¬ l.vaultRawAtoms < l.recognizedRawAtoms := by omega
  simp only [a, b, ite_false, LedgerView.nonfree]; rfl

/-- Growing any nonfree partition (seed, allocated margin, backing, claims) never increases what
    users may take out, and never turns a failing ledger into a succeeding one.
    Holds for every input. -/
theorem freeUserAtomsTotal_antitone (l l' : LedgerView) (free' : Nat)
    (hr : l'.recognizedRawAtoms = l.recognizedRawAtoms) (hv : l'.vaultRawAtoms = l.vaultRawAtoms)
    (hs : l.seedAtoms ≤ l'.seedAtoms) (ha : l.allocatedUserAtomsTotal ≤ l'.allocatedUserAtomsTotal)
    (hb : l.backingAtoms ≤ l'.backingAtoms)
    (hc : l.atomClaimsPayableTotal ≤ l'.atomClaimsPayableTotal)
    (h' : l'.freeUserAtomsTotal = .ok free') :
    ∃ free, l.freeUserAtomsTotal = .ok free ∧ free' ≤ free := by
  have h := (freeUserAtomsTotal_ok_iff l' free').1 h'
  have hn : l.nonfree ≤ l'.nonfree := by simp only [LedgerView.nonfree]; omega
  refine ⟨l.recognizedRawAtoms - l.nonfree, (freeUserAtomsTotal_ok_iff l _).2 ?_, ?_⟩ <;> omega

end ColadaEngine
