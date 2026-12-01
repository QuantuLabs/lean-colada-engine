/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.FundingM

/-!
# Properties of the funding specification (module copy)

Module copy of the reused proofs `ColadaEngine/Proofs/Funding.lean` about the funding
specification, for the Lean `module` proofs: the same theorems word for word, about the
declarations of `Spec/FundingM.lean`, in the namespace `ColadaEngineM.Funding`.

Proven on the specification only; `Headline.Funding` states them on the extracted functions.
-/

@[expose] public section

/-!
  Proofs about the funding specification (`ColadaEngine/Spec/Funding.lean`).
  Every theorem is about the executable definitions that the differential test of the earlier
  repository runs.
-/

namespace ColadaEngineM.Funding

/-- The value fits a Rust `i128`. -/
abbrev inI128 (x : Int) : Prop := I128_MIN ≤ x ∧ x ≤ I128_MAX

/-- Truncating division by a positive divisor: quotient and remainder rebuild the numerator, and
    the remainder is smaller than the divisor and has the numerator's sign (Rust `/` and `%`). -/
theorem tdiv_facts (a b : Int) (hb : 0 < b) :
    b * a.tdiv b + a.tmod b = a ∧ (0 ≤ a → 0 ≤ a.tmod b ∧ a.tmod b < b) ∧
      (a ≤ 0 → -b < a.tmod b ∧ a.tmod b ≤ 0) := by
  refine ⟨Int.mul_tdiv_add_tmod a b, fun h => ⟨Int.tmod_nonneg b h,
      Int.tmod_lt_of_pos a hb⟩, fun h => ?_⟩
  have e : a.tmod b = -((-a).tmod b) := by rw [Int.neg_tmod, Int.neg_neg]
  have h1 := Int.tmod_nonneg b (show 0 ≤ -a by omega)
  have h2 := Int.tmod_lt_of_pos (-a) hb
  omega

/-- A quotient/remainder pair by 9000 whose remainder has the numerator's sign and is below 9000
    in absolute value is the truncating one: the index/carry representation is unique. -/
theorem tdiv9000_unique (a q r : Int) (h : 9000 * q + r = a)
    (hs : (0 ≤ a ∧ 0 ≤ r ∧ r < 9000) ∨ (a ≤ 0 ∧ -9000 < r ∧ r ≤ 0)) :
    a.tdiv 9000 = q ∧ a.tmod 9000 = r := by
  have := tdiv_facts a 9000 (by decide)
  omega


/-- No spurious error in the index step (funding.rs:59): for a non-zero gap it fails exactly when
    `rate * slots`, `rate * slots + carry`, the new index or the new slot leaves its Rust type; the
    `delta * 9000` and remainder checks can never fail. Otherwise the index moves by the truncated
    quotient of the accrued numerator by 9000 and the exact remainder is carried. -/
theorem indexStep_closed (index carry : Int) (last k : Nat) (rate : Int) (hk : k ≠ 0) :
    indexStep index carry last k rate =
      if inI128 (rate * k) ∧ inI128 (rate * k + carry) ∧
          inI128 (index + (rate * k + carry).tdiv 9000) ∧ last + k ≤ U64_MAX then
        Except.ok ⟨index + (rate * k + carry).tdiv 9000, rate,
            (rate * k + carry).tmod 9000, last + k, true⟩
      else Except.error .overflow := by
  have f := tdiv_facts (rate * k + carry) 9000 (by decide)
  simp only [indexStep, hk, ite_false, ckI128, ckU64, divTrunc, UNIT_SLOTS, inI128]
  by_cases h1 : I128_MIN ≤ rate * ↑k ∧ rate * ↑k ≤ I128_MAX
  · by_cases h2 : I128_MIN ≤ rate * ↑k + carry ∧ rate * ↑k + carry ≤ I128_MAX
    · have h3 : ¬ ((9000:Int) = 0 ∨ (rate * ↑k + carry = I128_MIN ∧ (9000:Int) = -1)) := by omega
      have h4 : I128_MIN ≤ (rate * ↑k + carry).tdiv 9000 * 9000 ∧
          (rate * ↑k + carry).tdiv 9000 * 9000 ≤ I128_MAX := by
        simp only [I128_MIN, I128_MAX] at *; omega
      have h5 : I128_MIN ≤ (rate * ↑k + carry).tmod 9000 ∧
          (rate * ↑k + carry).tmod 9000 ≤ I128_MAX := by
        simp only [I128_MIN, I128_MAX] at *; omega
      have h6 : rate * ↑k + carry - (rate * ↑k + carry).tdiv 9000 * 9000 =
          (rate * ↑k + carry).tmod 9000 := by omega
      simp only [h1, h2, h3, h4, h6, h5, ite_true, ite_false, and_self, true_and, bind, Except.bind]
      by_cases h7 : I128_MIN ≤ index + (rate * ↑k + carry).tdiv 9000 ∧
          index + (rate * ↑k + carry).tdiv 9000 ≤ I128_MAX
      · by_cases h8 : last + k ≤ U64_MAX <;> simp [h7, h8]
      · simp [h7]
    · simp [h1, h2, bind, Except.bind]
  · simp [h1, bind, Except.bind]


/-- A zero-slot step changes nothing (settles `funding_index_zero_elapsed_identity` for every
    value). -/
theorem indexStep_zero (index carry : Int) (last : Nat) (rate : Int) :
    indexStep index carry last 0 rate = Except.ok ⟨index, rate, carry, last, false⟩ := by
  simp [indexStep]

/-- Funding is never created or lost by the index step: `index * 9000 + carry` grows by exactly
    `rate * slots`, and the carry stays strictly between -9000 and 9000 with the sign of the step
    numerator. Hypothesis `|carry| < 9000`: the carry is only ever written by this function
    (starting at 0), which this theorem shows keeps it in that range. -/
theorem indexStep_invariant (index carry : Int) (last k : Nat) (rate : Int) (s : IndexStep)
    (hc : -9000 < carry ∧ carry < 9000) (h : indexStep index carry last k rate = .ok s) :
    s.index * 9000 + s.carry = index * 9000 + carry + rate * k ∧
      -9000 < s.carry ∧ s.carry < 9000 ∧ s.rate = rate ∧ s.lastSlot = last + k ∧
      (0 ≤ rate * k + carry → 0 ≤ s.carry) ∧ (rate * k + carry ≤ 0 → s.carry ≤ 0) := by
  by_cases hk : k = 0
  · subst hk; rw [indexStep_zero] at h; cases h; simp; omega
  · rw [indexStep_closed _ _ _ _ _ hk] at h
    have f := tdiv_facts (rate * k + carry) 9000 (by decide)
    split at h
    · cases h; simp only [true_and, and_true]; omega
    · cases h

/-- The accrued numerator of a non-empty gap has the rate's sign. -/
theorem rate_mul_sign (rate : Int) (a : Nat) (ha : a ≠ 0) :
    (0 < rate → 0 < rate * a) ∧ (rate < 0 → rate * a < 0) ∧ (rate = 0 → rate * a = 0) := by
  have : (0 : Int) < a := by omega
  refine ⟨fun h => Int.mul_pos h this, fun h =>
      Int.mul_neg_of_neg_of_pos h this, fun h => by simp [h]⟩

/-- Cranking more often never changes funding: if one step over `a + b` slots succeeds, then a step
    over `a` slots followed by a step over `b` slots also succeeds and leaves the same index, carry,
    rate and slot (any rate, any carry, every width). Hypotheses: the index is an `i128` (its Rust
    type) and `|carry| < 9000` (kept by `indexStep_invariant`). Without the carry bound the
    statement is false (carry 20000, rate -5000, gaps 1 and 2 give index 1 vs 0). -/
theorem indexStep_split (index carry : Int) (last a b : Nat) (rate : Int) (s : IndexStep)
    (hi : inI128 index) (hc : -9000 < carry ∧ carry < 9000)
    (h : indexStep index carry last (a + b) rate = .ok s) :
    ∃ s1, indexStep index carry last a rate = .ok s1 ∧
      ∃ s2, indexStep s1.index s1.carry s1.lastSlot b rate = .ok s2 ∧
        s2.index = s.index ∧ s2.carry = s.carry ∧ s2.rate = s.rate ∧ s2.lastSlot = s.lastSlot := by
  by_cases ha : a = 0
  · subst ha; simp only [Nat.zero_add] at h
    exact ⟨_, indexStep_zero .., s, h, rfl, rfl, rfl, rfl⟩
  by_cases hb : b = 0
  · subst hb; simp only [Nat.add_zero] at h
    exact ⟨s, h, _, indexStep_zero .., rfl, rfl,
      (indexStep_invariant _ _ _ _ _ _ hc h).2.2.2.1.symm, rfl⟩
  have hab : a + b ≠ 0 := by omega
  rw [indexStep_closed _ _ _ _ _ hab] at h
  have hXY : rate * ((a + b : Nat) : Int) = rate * a + rate * b := by
    rw [Int.natCast_add, Int.mul_add]
  rw [hXY] at h
  have sa := rate_mul_sign rate a ha
  have sb := rate_mul_sign rate b hb
  have f := tdiv_facts (rate * a + rate * b + carry) 9000 (by decide)
  have f1 := tdiv_facts (rate * a + carry) 9000 (by decide)
  have f2 := tdiv_facts (rate * b + (rate * a + carry).tmod 9000) 9000 (by decide)
  split at h
  · rename_i hok
    cases h
    simp only [inI128, I128_MIN, I128_MAX] at hok hi
    have u := tdiv9000_unique (rate * a + rate * b + carry)
      ((rate * a + carry).tdiv 9000 + (rate * b + (rate * a + carry).tmod 9000).tdiv 9000)
      ((rate * b + (rate * a + carry).tmod 9000).tmod 9000) (by omega) (by omega)
    rw [indexStep_closed _ _ _ _ _ ha, ite_eq_left_of_eq_true _ _
        (eq_true (by simp only [inI128, I128_MIN, I128_MAX]; omega))]
    refine ⟨_, rfl, ?_⟩
    rw [indexStep_closed _ _ _ _ _ hb, ite_eq_left_of_eq_true _ _
        (eq_true (by simp only [inI128, I128_MIN, I128_MAX]; omega))]
    refine ⟨_, rfl, ?_⟩
    simp only [true_and, and_true]
    omega
  · cases h


/-- Accrual over a list of crank gaps, each step fed the previous step's index, carry and slot. -/
def indexChain (index carry : Int) (last : Nat) (rate : Int) : List Nat →
    Except FundingError IndexStep
  | [] => .ok ⟨index, rate, carry, last, false⟩
  | k :: ks => do
    let s ← indexStep index carry last k rate
    indexChain s.index s.carry s.lastSlot rate ks

/-- A successful step leaves an index that fits an `i128`. -/
theorem indexStep_index_fits (index carry : Int) (last k : Nat) (rate : Int) (s : IndexStep)
    (hi : inI128 index) (h : indexStep index carry last k rate = .ok s) : inI128 s.index := by
  by_cases hk : k = 0
  · subst hk; rw [indexStep_zero] at h; cases h; exact hi
  · rw [indexStep_closed _ _ _ _ _ hk] at h
    split at h
    · rename_i hok; cases h; exact hok.2.2.1
    · cases h

/-- Funding does not drift with the crank schedule: for any list of crank gaps whose total is
    accrued successfully in one step, the cranks succeed one by one and end on exactly the same
    index, carry, rate and slot. Same preconditions as `indexStep_split`. -/
theorem indexChain_eq_single (rate : Int) :
    ∀ (ks : List Nat) (index carry : Int) (last : Nat) (s : IndexStep),
      inI128 index → (-9000 < carry ∧ carry < 9000) →
      indexStep index carry last ks.sum rate = .ok s →
      ∃ s', indexChain index carry last rate ks = .ok s' ∧
        s'.index = s.index ∧ s'.carry = s.carry ∧ s'.rate = s.rate ∧ s'.lastSlot = s.lastSlot
  | [], index, carry, last, s, _, _, h => by
    simp only [List.sum_nil, indexStep_zero] at h; cases h
    exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  | k :: ks, index, carry, last, s, hi, hc, h => by
    rw [List.sum_cons] at h
    obtain ⟨s1, h1, s2, h2, e1, e2, e3, e4⟩ := indexStep_split _ _ _ _ _ _ _ hi hc h
    have inv1 := indexStep_invariant _ _ _ _ _ _ hc h1
    obtain ⟨s', h', f1, f2, f3, f4⟩ := indexChain_eq_single rate ks s1.index s1.carry s1.lastSlot s2
      (indexStep_index_fits _ _ _ _ _ _ hi h1) ⟨inv1.2.1, inv1.2.2.1⟩ h2
    refine ⟨s', ?_, f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4⟩
    simp only [indexChain, h1, bind, Except.bind]
    exact h'

/-- The Rust integer bounds as numbers. -/
theorem consts : I128_MIN = -2 ^ 127 ∧ I128_MAX = 2 ^ 127 - 1 ∧ I64_MIN = -2 ^ 63 ∧
    I64_MAX = 2 ^ 63 - 1 ∧ (U64_MAX : Int) = 2 ^ 64 - 1 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩; simp [U64_MAX]

/-- For a positive divisor, `div_i128_floor` adjusts the truncated quotient exactly when the
    remainder is negative. -/
theorem adj_pos (r d : Int) (hd : 0 < d) : (r ≠ 0 ∧ ((0 < r) ≠ (0 < d))) ↔ r < 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have : ¬ 0 < r := fun h => h2 (propext ⟨fun _ => hd, fun _ => h⟩)
    omega
  · intro h
    refine ⟨by omega, fun e => ?_⟩
    have : 0 < r := e ▸ hd
    omega

/-- `div_i128_floor` (funding.rs:141) for a positive divisor. -/
theorem divFloor_pos (n d : Int) (hd : 0 < d) :
    divFloor n d = if n.tmod d < 0 then ckI128 (n.tdiv d - 1) else .ok (n.tdiv d) := by
  unfold divFloor
  rw [if_neg (by omega)]
  simp only [adj_pos _ _ hd]

/-- `div_i128_floor` by 2^64 is floor division (never an error for an `i128` numerator). -/
theorem divFloor_q64 (n : Int) (hn : inI128 n) : divFloor n (2 ^ 64) = .ok (n / 2 ^ 64) := by
  have f := tdiv_facts n (2 ^ 64) (by decide)
  have c := consts
  rw [divFloor_pos _ _ (by decide)]
  split
  · unfold ckI128; rw [if_pos (by omega)]; congr 1; omega
  · congr 1; omega

/-- No spurious error in funding settlement (funding.rs:105): for a non-zero size it fails
    exactly when the index move, the size times the move, its negation or the carried numerator
    leaves `i128`, or the whole-atom result leaves `i64`; the realisation and remainder checks never
    fail. Otherwise it pays the floor of `(-size * move + carry) / 2^64` and carries the rest. -/
theorem fundingPnl_closed (size entry current : Int) (carry : Nat) (hs : size ≠ 0) :
    fundingPnl size entry current carry =
      if inI128 (current - entry) ∧ inI128 (size * (current - entry)) ∧
          inI128 (-(size * (current - entry))) ∧ inI128 (-(size * (current - entry)) + carry) ∧
          I64_MIN ≤ (-(size * (current - entry)) + carry) / 2 ^ 64 ∧
          (-(size * (current - entry)) + carry) / 2 ^ 64 ≤ I64_MAX then
        .ok ((-(size * (current - entry)) + carry) / 2 ^ 64,
             ((-(size * (current - entry)) + carry) % 2 ^ 64).toNat)
      else .error .overflow := by
  have c := consts
  unfold fundingPnl
  rw [if_neg hs]
  generalize hX : -(size * (current - entry)) + (carry : Int) = X
  simp only [ckI128, bind, Except.bind]
  by_cases h1 : inI128 (current - entry)
  · rw [if_pos h1]; simp only
    by_cases h2 : inI128 (size * (current - entry))
    · rw [if_pos h2]; simp only
      by_cases h3 : inI128 (-(size * (current - entry)))
      · rw [if_pos h3]; simp only
        by_cases h4 : inI128 (-(size * (current - entry)) + carry)
        · rw [if_pos h4]; simp only
          rw [hX] at h4 ⊢
          rw [divFloor_q64 X h4]; simp only
          by_cases h5 : I64_MIN ≤ X / 2 ^ 64 ∧ X / 2 ^ 64 ≤ I64_MAX
          · have q1 : ¬ (I64_MAX < X / 2 ^ 64 ∨ X / 2 ^ 64 < I64_MIN) := by omega
            have q2 : I128_MIN ≤ X / 2 ^ 64 * 2 ^ 64 ∧ X / 2 ^ 64 * 2 ^ 64 ≤ I128_MAX := by omega
            have q3 : I128_MIN ≤ X - X / 2 ^ 64 * 2 ^ 64 ∧ X - X / 2 ^ 64 * 2 ^ 64 ≤ I128_MAX := by
              omega
            have q4 : ¬ (X - X / 2 ^ 64 * 2 ^ 64 < 0 ∨
                (U64_MAX : Int) < X - X / 2 ^ 64 * 2 ^ 64) := by
              omega
            have hall : inI128 (current - entry) ∧ inI128 (size * (current - entry)) ∧
                inI128 (-(size * (current - entry))) ∧ inI128 X ∧
                I64_MIN ≤ X / 2 ^ 64 ∧ X / 2 ^ 64 ≤ I64_MAX := ⟨h1, h2, h3, h4, h5⟩
            rw [if_pos hall]
            simp only [q1, q2, q3, q4, ite_true, ite_false, and_self]
            congr 2; omega
          · have q1 : (I64_MAX < X / 2 ^ 64 ∨ X / 2 ^ 64 < I64_MIN) := by omega
            have hall : ¬ (inI128 (current - entry) ∧ inI128 (size * (current - entry)) ∧
                inI128 (-(size * (current - entry))) ∧ inI128 X ∧
                I64_MIN ≤ X / 2 ^ 64 ∧ X / 2 ^ 64 ≤ I64_MAX) :=
              fun h => h5 ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
            rw [if_neg hall, if_pos q1]
        · rw [if_neg h4]; rw [if_neg (fun h => h4 (by rw [hX]; exact h.2.2.2.1))]
      · rw [if_neg h3]; rw [if_neg (fun h => h3 h.2.2.1)]
    · rw [if_neg h2]; rw [if_neg (fun h => h2 h.2.1)]
  · rw [if_neg h1]; rw [if_neg (fun h => h1 h.1)]

/-- Settlement is exact: the atoms paid times 2^64 plus the new carry equal the exact funding plus
    the old carry, and the new carry is a `u64`, so the position is paid the exact amount rounded
    down and the dust stays with it. Hypothesis `carry ≤ u64::MAX`: its Rust type. -/
theorem fundingPnl_exact (size entry current : Int) (carry : Nat) (p : Int) (r : Nat)
    (hc : carry ≤ U64_MAX) (h : fundingPnl size entry current carry = .ok (p, r)) :
    p * 2 ^ 64 + r = size * entry - size * current + carry ∧ r ≤ U64_MAX := by
  have c := consts
  by_cases hs : size = 0
  · subst hs; simp [fundingPnl] at h; obtain ⟨rfl, rfl⟩ := h; simp; exact hc
  · rw [fundingPnl_closed _ _ _ _ hs] at h
    split at h
    · cases h
      have e : size * (current - entry) = size * current - size * entry := Int.mul_sub ..
      have e2 : (((-(size * (current - entry)) + carry) % 2 ^ 64).toNat : Int)
          = (-(size * (current - entry)) + carry) % 2 ^ 64 := Int.toNat_of_nonneg (by omega)
      constructor
      · rw [e2]; omega
      · have : ((((-(size * (current - entry)) + carry) % 2 ^ 64).toNat : Nat) : Int) ≤
            U64_MAX := by
          rw [e2]; omega
        omega
    · cases h

/-- Index values the settlement visits: the last one. -/
def lastIndex : Int → List Int → Int
  | e, [] => e
  | _, x :: xs => lastIndex x xs

/-- Settling a position's funding at each index value of `xs` in turn, starting from index `e`
    with carry `c`, each settlement fed the previous one's carry; returns the total paid and the
    final carry. -/
def settleChain (size : Int) : Int → Nat → List Int → Except FundingError (Int × Nat)
  | _, c, [] => .ok (0, c)
  | e, c, x :: xs => do
    let (p, r) ← fundingPnl size e x c
    let (q, r') ← settleChain size x r xs
    .ok (p + q, r')

/-- Settling along any sequence of index values never accumulates rounding: the total paid times
    2^64 plus the final carry equals the exact funding from the first to the last index plus the
    initial carry, with the final carry in `[0, 2^64)`. So the total is the single floor, the
    position can never gain or lose a whole atom by being settled more often. Hypothesis: the
    initial carry is a `u64` (its Rust type). -/
theorem settleChain_exact (size : Int) :
    ∀ (xs : List Int) (e : Int) (c : Nat) (P : Int) (R : Nat), c ≤ U64_MAX →
      settleChain size e c xs = .ok (P, R) →
      P * 2 ^ 64 + R = size * e - size * lastIndex e xs + c ∧ R ≤ U64_MAX
  | [], e, c, P, R, hc, h => by
    simp only [settleChain, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp [lastIndex]; exact hc
  | x :: xs, e, c, P, R, hc, h => by
    simp only [settleChain, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i pr hpr
      split at h
      · cases h
      · rename_i qr hqr
        simp only [Except.ok.injEq] at h
        obtain ⟨p, r⟩ := pr
        obtain ⟨q, r'⟩ := qr
        have h1 := fundingPnl_exact _ _ _ _ _ _ hc hpr
        have h2 := settleChain_exact size xs x r q r' h1.2 hqr
        cases h
        simp only [lastIndex]
        constructor
        · rw [Int.add_mul]; omega
        · exact h2.2

/-- Many settlements pay exactly what one settlement from the first to the last index pays, and
    leave exactly the same carry (whenever both succeed). -/
theorem settleChain_eq_single (size : Int) (xs : List Int) (e : Int) (c : Nat) (P p : Int)
    (R r : Nat) (hc : c ≤ U64_MAX)
    (hchain : settleChain size e c xs = .ok (P, R))
    (hsingle : fundingPnl size e (lastIndex e xs) c = .ok (p, r)) : P = p ∧ R = r := by
  have a := settleChain_exact size xs e c P R hc hchain
  have b := fundingPnl_exact size e (lastIndex e xs) c p r hc hsingle
  have c' := consts
  omega

/-- A long and a short of the same size over the same index move: their payments and carries sum
    exactly to their two old carries, so together they receive at most one atom more than they
    pay (and only if both carried dust in). -/
theorem fundingPnl_long_short (n entry current : Int) (cl cs : Nat) (pl ps : Int) (rl rs : Nat)
    (hcl : cl ≤ U64_MAX) (hcs : cs ≤ U64_MAX)
    (hl : fundingPnl n entry current cl = .ok (pl, rl))
    (hs : fundingPnl (-n) entry current cs = .ok (ps, rs)) :
    (pl + ps) * 2 ^ 64 + rl + rs = cl + cs ∧ -1 ≤ pl + ps ∧ pl + ps ≤ 1 := by
  have a := fundingPnl_exact _ _ _ _ _ _ hcl hl
  have b := fundingPnl_exact _ _ _ _ _ _ hcs hs
  have c := consts
  rw [Int.neg_mul, Int.neg_mul] at b
  rw [Int.add_mul]
  omega

/-- With empty carries, a long and a short of equal size together receive either exactly
    nothing (both amounts whole) or one atom less than they pay: rounding is against both, the
    protocol never pays funding it did not collect. -/
theorem fundingPnl_long_short_zero_carry (n entry current : Int) (pl ps : Int) (rl rs : Nat)
    (hl : fundingPnl n entry current 0 = .ok (pl, rl))
    (hs : fundingPnl (-n) entry current 0 = .ok (ps, rs)) :
    (pl + ps = 0 ∧ rl + rs = 0 ∨ pl + ps = -1 ∧ rl + rs = 2 ^ 64) := by
  have c := consts
  have a := fundingPnl_exact _ _ _ _ _ _ (by simp [U64_MAX]) hl
  have b := fundingPnl_exact _ _ _ _ _ _ (by simp [U64_MAX]) hs
  rw [Int.neg_mul, Int.neg_mul] at b
  omega

/-- The funding constants as numbers. -/
theorem rate_consts : DEADBAND_Q32 = 2147480 ∧ MAX_PREMIUM_Q32 = 128848800 ∧
    RATE_CAP = 18446744073709550 := by decide

/-- The rate in closed form: zero in the deadband, else premium times 2^29 capped at ±`RATE_CAP`. -/
def rateClosed (p : Int) : Int :=
  if p.natAbs < 2147480 then 0 else rustClamp (p * 2 ^ 29) (-RATE_CAP) RATE_CAP

/-- The funding rate (funding.rs:49) in closed form, for every `i64` premium: zero inside the
    0.05 % deadband, otherwise the premium times 2^29 capped at ±`RATE_CAP`. The 3 % premium clamp
    never changes the result: the rate cap already binds from a premium of 34,359,739 / 2^32
    (about 0.8 %). Hypothesis: the premium is an `i64` (its Rust type). -/
theorem fundingRate_closed (p : Int) (hp : I64_MIN ≤ p ∧ p ≤ I64_MAX) :
    fundingRate p = .ok (rateClosed p) := by
  have c := consts
  have rc := rate_consts
  have f := tdiv_facts (clampPremium p * 2 ^ 32) 8 (by decide)
  unfold fundingRate rateClosed
  simp only [Except.ok.injEq]
  have hq : (clampPremium p * 2 ^ 32).tdiv 8 = clampPremium p * 2 ^ 29 := by omega
  rw [hq]
  unfold clampPremium rustClamp
  simp only
  repeat' split
  all_goals omega

/-- The closed-form rate never exceeds the cap in absolute value. -/
theorem rateClosed_bounds (p : Int) : -RATE_CAP ≤ rateClosed p ∧ rateClosed p ≤ RATE_CAP := by
  have rc := rate_consts
  unfold rateClosed rustClamp; repeat' split
  all_goals omega

/-- The closed-form rate is zero inside the deadband. -/
theorem rateClosed_deadband (p : Int) (h : p.natAbs < 2147480) : rateClosed p = 0 := by
  simp [rateClosed, h]

/-- The closed-form rate never has the opposite sign of the premium. -/
theorem rateClosed_sign (p : Int) :
    (0 < rateClosed p → 0 < p) ∧ (rateClosed p < 0 → p < 0) := by
  have rc := rate_consts
  unfold rateClosed rustClamp; repeat' split
  all_goals omega

/-- The closed-form rate is non-decreasing in the premium. -/
theorem rateClosed_mono (p q : Int) (h : p ≤ q) : rateClosed p ≤ rateClosed q := by
  have rc := rate_consts
  unfold rateClosed rustClamp; repeat' split
  all_goals omega

/-- Where the closed-form rate saturates, and that it is linear in between. -/
theorem rateClosed_saturates (p : Int) :
    (34359739 ≤ p → rateClosed p = RATE_CAP) ∧ (p ≤ -34359739 → rateClosed p = -RATE_CAP) ∧
    (2147480 ≤ p.natAbs → p.natAbs ≤ 34359738 → rateClosed p = p * 2 ^ 29) := by
  have rc := rate_consts
  unfold rateClosed rustClamp; repeat' split
  all_goals omega

/-- With a capped rate, `rate * slots (+ carry)` never overflows `i128`, whatever the gap: a long
    crank gap can never make accrual fail through the product. -/
theorem capped_product_fits (rate carry : Int) (k : Nat) (hr : -RATE_CAP ≤ rate ∧ rate ≤ RATE_CAP)
    (hk : k ≤ U64_MAX) (hc : -9000 < carry ∧ carry < 9000) :
    inI128 (rate * k) ∧ inI128 (rate * k + carry) := by
  have c := consts
  have rc := rate_consts
  have k0 : (0 : Int) ≤ k := by omega
  have a := Int.mul_le_mul_of_nonneg_right hr.2 k0
  have b := Int.mul_le_mul_of_nonneg_right hr.1 k0
  have kk : (k : Int) ≤ 2 ^ 64 - 1 := by simp [U64_MAX] at hk; omega
  rw [Int.neg_mul] at b
  rw [rc.2.2] at a b
  constructor <;> constructor <;> omega

/-- With a rate produced by `fundingRate` (capped), the index step fails only when the new index
    leaves `i128` or the slot leaves `u64`. Hypotheses: `slots` is a `u64` and `|carry| < 9000`. -/
theorem indexStep_capped (index carry : Int) (last k : Nat) (rate : Int) (hk0 : k ≠ 0)
    (hr : -RATE_CAP ≤ rate ∧ rate ≤ RATE_CAP) (hk : k ≤ U64_MAX)
        (hc : -9000 < carry ∧ carry < 9000) :
    indexStep index carry last k rate =
      if inI128 (index + (rate * k + carry).tdiv 9000) ∧ last + k ≤ U64_MAX then
        .ok ⟨index + (rate * k + carry).tdiv 9000, rate,
            (rate * k + carry).tmod 9000, last + k, true⟩
      else .error .overflow := by
  have := capped_product_fits rate carry k hr hk hc
  rw [indexStep_closed _ _ _ _ _ hk0]
  by_cases h : inI128 (index + (rate * k + carry).tdiv 9000) ∧ last + k ≤ U64_MAX
  · rw [if_pos ⟨this.1, this.2, h.1, h.2⟩, if_pos h]
  · rw [if_neg (fun h' => h ⟨h'.2.2.1, h'.2.2.2⟩), if_neg h]

/-- `funded_signed_floor` (math.rs:482) is the floor of the signed quotient. -/
theorem signedFloor_eq (neg : Bool) (m e : Nat) (he : 0 < e) :
    fundedSignedFloor neg (m / e) (m % e != 0) = (if neg then -(m : Int) else (m : Int)) / e := by
  have hd : (e : Int) * ((m / e : Nat) : Int) + ((m % e : Nat) : Int) = m := by
    exact_mod_cast Nat.div_add_mod m e
  have hl := Nat.mod_lt m he
  cases neg
  · simp [fundedSignedFloor, Int.natCast_ediv]
  · simp only [fundedSignedFloor, ite_true]
    by_cases h0 : m % e = 0
    · have hb : (m % e != 0) = false := by simp [h0]
      rw [hb]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
      have := (Int.ediv_emod_unique (a := -(m : Int)) (b := e)
          (q := -((m / e : Nat) : Int)) (r := 0)
        (by omega)).mpr ⟨by rw [Int.mul_neg]; omega, by omega, by omega⟩
      exact this.1.symm
    · have hb : (m % e != 0) = true := by simp [h0]
      rw [hb]; simp only [ite_true]
      have := (Int.ediv_emod_unique (a := -(m : Int)) (b := e) (q := -(((m / e + 1 : Nat)) : Int))
        (r := (e : Int) - ((m % e : Nat) : Int)) (by omega)).mpr
        ⟨by rw [Int.mul_neg, Int.natCast_add, Int.mul_add]; simp only [Int.natCast_one,
            Int.mul_one]; omega,
         by omega, by omega⟩
      exact this.1.symm

/-- The split 64-bit product in `funded_net_and_capped` is the floor quotient of `n * delta` by
    2^64, and its remainder test is the remainder of `n * delta`. -/
theorem funded_funding_q (n delta : Nat) :
    n * (delta / 2 ^ 64) + n * (delta % 2 ^ 64) / 2 ^ 64 = n * delta / 2 ^ 64 ∧
    (n * (delta % 2 ^ 64) % 2 ^ 64 != 0) = (n * delta % 2 ^ 64 != 0) := by
  have h : n * delta = 2 ^ 64 * (n * (delta / 2 ^ 64)) + n * (delta % 2 ^ 64) := by
    conv => lhs; rw [← Nat.div_add_mod delta (2 ^ 64)]
    rw [Nat.mul_add, Nat.mul_left_comm]
  constructor
  · rw [h]; omega
  · rw [h]; congr 1; omega

/-- The signed magnitude the price leg floors. -/
theorem price_sign (size : Int) (entry exit : Nat) :
    (if (decide (size < 0) != decide (exit < entry)) = true then
        -((size.natAbs * (if entry ≤ exit then exit - entry else entry - exit) : Nat) : Int)
      else ((size.natAbs * (if entry ≤ exit then exit - entry else entry - exit) : Nat) : Int))
      = size * ((exit : Int) - entry) := by
  rw [Int.natCast_mul]
  rcases Int.le_total 0 size with hs | hs
  · rw [Int.natAbs_of_nonneg hs]
    by_cases he : entry ≤ exit
    · have : ((exit - entry : Nat) : Int) = (exit : Int) - entry := by omega
      simp only [he, ite_true, this]
      by_cases h0 : size = 0
      · subst h0; simp
      · have : ¬ size < 0 := by omega
        have : ¬ exit < entry := by omega
        simp [*]
    · have : ((entry - exit : Nat) : Int) = -((exit : Int) - entry) := by omega
      simp only [he, ite_false, this, Int.mul_neg]
      by_cases h0 : size = 0
      · subst h0; simp
      · have : ¬ size < 0 := by omega
        have : exit < entry := by omega
        simp [*]
  · rw [Int.ofNat_natAbs_of_nonpos hs]
    by_cases he : entry ≤ exit
    · have : ((exit - entry : Nat) : Int) = (exit : Int) - entry := by omega
      simp only [he, ite_true, this, Int.neg_mul]
      by_cases h0 : size = 0
      · subst h0; simp
      · have : size < 0 := by omega
        have : ¬ exit < entry := by omega
        simp [*]
    · have : ((entry - exit : Nat) : Int) = -((exit : Int) - entry) := by omega
      simp only [he, ite_false, this, Int.mul_neg, Int.neg_mul]
      by_cases h0 : size = 0
      · subst h0; simp
      · have : size < 0 := by omega
        have : exit < entry := by omega
        simp [*]

/-- The sign logic of the funding leg reproduces `-size * (current - checkpoint)`. -/
theorem funding_sign (size checkpoint current : Int) :
    (if (decide (0 < size) == decide (checkpoint ≤ current)) = true then
        -((size.natAbs * (current - checkpoint).natAbs : Nat) : Int)
      else ((size.natAbs * (current - checkpoint).natAbs : Nat) : Int))
      = -(size * (current - checkpoint)) := by
  rw [Int.natCast_mul]
  by_cases h0 : size = 0
  · subst h0; simp
  rcases Int.le_total 0 size with hs | hs
  · rw [Int.natAbs_of_nonneg hs]
    have : 0 < size := by omega
    by_cases hc : checkpoint ≤ current
    · rw [Int.natAbs_of_nonneg (by omega)]; simp [*]
    · rw [Int.ofNat_natAbs_of_nonpos (by omega)]; simp [*, Int.mul_neg]
  · rw [Int.ofNat_natAbs_of_nonpos hs]
    have : ¬ 0 < size := by omega
    by_cases hc : checkpoint ≤ current
    · rw [Int.natAbs_of_nonneg (by omega)]; simp [*, Int.neg_mul]
    · rw [Int.ofNat_natAbs_of_nonpos (by omega)]; simp [*, Int.neg_mul, Int.mul_neg]

/-- The price leg of `fundedNet` in closed form: floor of `size * (exit - entry) / entry`. -/
def fundedPriceLeg (size : Int) (entry exit : Nat) : Int := size * ((exit : Int) - entry) / entry
/-- The funding leg of `fundedNet` in closed form: floor of `-size * (current - checkpoint) / 2^64`.
    -/
def fundedFundingLeg (size checkpoint current : Int) : Int :=
    -(size * (current - checkpoint)) / 2 ^ 64

/-- `funded_net_and_capped` (math.rs:490) in closed form, for every value in the envelope: the
    price leg is `floor(size * (exit - entry) / entry)` and the funding leg is
    `floor(-size * (current - checkpoint) / 2^64)` (only its debit part when funding is not
    credited); the second result is the first clamped to `[-allocated, n]`. -/
theorem fundedNet_closed (size : Int) (entry exit : Nat)
    (checkpoint current : Int) (allocated : Nat)
    (credit : Bool) (hn : size ≠ 0) (hmax : size.natAbs ≤ 2 ^ 44) (he : 0 < entry) (hx : 0 < exit) :
    fundedNet size entry exit checkpoint current allocated credit =
      let raw := fundedPriceLeg size entry exit +
        (if credit then fundedFundingLeg size checkpoint current
         else min (fundedFundingLeg size checkpoint current) 0)
      .ok (raw, rustClamp raw (-(allocated : Int)) size.natAbs) := by
  unfold fundedNet
  rw [if_neg (by simp only [FUNDED_MAX_ENTRY]; omega)]
  have q := funded_funding_q size.natAbs (current - checkpoint).natAbs
  simp only [q.1, q.2]
  rw [signedFloor_eq _ _ _ he, signedFloor_eq _ _ _ (by decide), price_sign, funding_sign]
  rfl

/-- `Ord::clamp` bounds its result and leaves values already in range unchanged. -/
theorem rustClamp_props (x lo hi : Int) (h : lo ≤ hi) :
    lo ≤ rustClamp x lo hi ∧ rustClamp x lo hi ≤ hi ∧
        (lo ≤ x → x ≤ hi → rustClamp x lo hi = x) := by
  unfold rustClamp; repeat' split
  all_goals omega

/-- For every input, a funded position's capped net never takes more than its allocation and never
    pays more than its size; when the raw net is already within, it is not altered. -/
theorem fundedNet_caps (size : Int) (entry exit : Nat) (checkpoint current : Int) (allocated : Nat)
    (credit : Bool) (raw capped : Int)
    (h : fundedNet size entry exit checkpoint current allocated credit = .ok (raw, capped)) :
    -(allocated : Int) ≤ capped ∧ capped ≤ size.natAbs ∧
      (-(allocated : Int) ≤ raw → raw ≤ size.natAbs → capped = raw) := by
  unfold fundedNet at h
  by_cases henv : size.natAbs = 0 ∨ FUNDED_MAX_ENTRY < size.natAbs ∨ entry = 0 ∨ exit = 0
  · rw [if_pos henv] at h; cases h
  · rw [if_neg henv] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact rustClamp_props _ _ _ (by omega)

/-- The funded price leg rounds against the trader: never more than the exact price move, less
    by under one atom. -/
theorem fundedPriceLeg_floor (size : Int) (entry exit : Nat) (he : 0 < entry) :
    fundedPriceLeg size entry exit * entry ≤ size * ((exit : Int) - entry) ∧
      size * ((exit : Int) - entry) < (fundedPriceLeg size entry exit + 1) * entry := by
  unfold fundedPriceLeg
  have a := Int.ediv_mul_le (size * ((exit : Int) - entry)) (b := entry) (by omega)
  have b := Int.lt_mul_ediv_self_add (x := size * ((exit : Int) - entry)) (k := entry) (by omega)
  have e : (size * ((exit : Int) - entry) / entry + 1) * entry
      = entry * (size * ((exit : Int) - entry) / entry) + entry := by
    rw [Int.add_mul, Int.one_mul, Int.mul_comm]
  rw [e]
  omega

/-- The funded funding leg rounds against the position: a payer pays the exact amount rounded up,
    a receiver receives it rounded down. -/
theorem fundedFundingLeg_floor (size checkpoint current : Int) :
    fundedFundingLeg size checkpoint current * 2 ^ 64 ≤ -(size * (current - checkpoint)) ∧
      -(size * (current - checkpoint)) < fundedFundingLeg size checkpoint
          current * 2 ^ 64 + 2 ^ 64 := by
  unfold fundedFundingLeg; omega

/-- A payer and a receiver of the same size over the same index move: together they receive
    nothing or one atom less than they pay. -/
theorem fundedFundingLeg_payer_receiver (size checkpoint current : Int) :
    fundedFundingLeg size checkpoint current + fundedFundingLeg (-size) checkpoint current = 0 ∨
    fundedFundingLeg size checkpoint current +
        fundedFundingLeg (-size) checkpoint current = -1 := by
  unfold fundedFundingLeg; rw [Int.neg_mul, Int.neg_neg]; omega

/-- `div_i128_floor` by any positive divisor is floor division and never fails for an `i128`
    numerator. -/
theorem divFloor_pos_eq (n d : Int) (hd : 0 < d) (hn : inI128 n) : divFloor n d = .ok (n / d) := by
  have c := consts
  have f := tdiv_facts n d hd
  have e1 := Int.fdiv_eq_tdiv (a := n) (b := d)
  have e2 := Int.fdiv_eq_ediv (a := n) (b := d)
  have sg : d.sign = 1 := Int.sign_eq_one_of_pos hd
  have dv : d ∣ n ↔ n.tmod d = 0 := Int.dvd_iff_tmod_eq_zero
  rw [divFloor_pos _ _ hd]
  have q : n / d = n.tdiv d - (if n.tmod d < 0 then 1 else 0) := by
    have e2' : n.fdiv d = n / d := by rw [e2, if_pos (Or.inl (by omega))]; omega
    by_cases h1 : d ∣ n
    · rw [if_pos h1] at e1; have := dv.1 h1; rw [if_neg (by omega)]; omega
    · rw [if_neg h1] at e1
      have h0 : n.tmod d ≠ 0 := fun h => h1 (dv.2 h)
      by_cases h2 : 0 ≤ n
      · rw [if_pos h2, if_pos (show 0 ≤ d by omega)] at e1
        have := f.2.1 h2; rw [if_neg (by omega)]; omega
      · rw [if_neg h2, if_pos (show 0 ≤ d by omega), sg] at e1
        have := f.2.2 (by omega); rw [if_pos (by omega)]; omega
  split
  · rename_i hneg
    rw [if_pos hneg] at q
    have lo : n ≤ n / d := (Int.le_ediv_iff_mul_le hd).2 (by
      have := Int.mul_le_mul_of_nonpos_left (a := n) (b := d) (c := 1) (by omega) (by omega)
      rw [Int.mul_one] at this; exact this)
    have hi : n / d < 0 := Int.ediv_neg_of_neg_of_pos (by have := f.2.1; omega) hd
    have hc : I128_MIN ≤ n.tdiv d - 1 ∧ n.tdiv d - 1 ≤ I128_MAX := by omega
    unfold ckI128; rw [if_pos hc]; congr 1; omega
  · rename_i hneg
    rw [if_neg hneg] at q
    congr 1; omega

/-- `price_pnl_for_quote_notional` (funding.rs:156) in closed form for valid inputs: it fails
    only when `(exec - entry) * signed close` leaves `i128` (funding.rs:173); otherwise it returns
    the floor of that product by `entry`, saturated to `[i64::MIN, i64::MAX]` on both sides.
    Hypotheses: the inputs are non-zero (else `InvalidInput`, funding.rs:162) and the prices are
    `u64` (their Rust type). -/
theorem pricePnl_closed (positionSize : Int) (closeAbs entry exec : Nat) (hp : positionSize ≠ 0)
    (hc : 0 < closeAbs) (he : 0 < entry) (hx : 0 < exec) (hentry : entry ≤ U64_MAX)
    (hexec : exec ≤ U64_MAX) :
    pricePnl positionSize closeAbs entry exec =
      let num := ((exec : Int) - entry) * (if 0 < positionSize
          then (closeAbs : Int) else -(closeAbs : Int))
      if inI128 num then
        .ok (if num / entry < I64_MIN then I64_MIN else if I64_MAX < num / entry then I64_MAX
          else num / entry)
      else .error .overflow := by
  have c := consts
  unfold pricePnl
  rw [if_neg (by omega)]
  simp only [ckI128, bind, Except.bind]
  rw [if_pos (by simp only [U64_MAX] at hentry hexec; omega)]
  simp only
  generalize hnum : ((exec : Int) - entry) * (if 0 < positionSize then (closeAbs : Int)
      else -(closeAbs : Int)) = num
  by_cases hn : inI128 num
  · have h1 : I128_MIN ≤ num := hn.1
    have h2 : num ≤ I128_MAX := hn.2
    simp only [h1, h2, and_self, ite_true]
    rw [if_pos hn, divFloor_pos_eq _ _ (by omega) hn]
    simp only
    generalize num / entry = q
    by_cases a : q < I64_MIN
    · simp only [a, ite_true]; rw [if_neg (show ¬(I64_MIN < I64_MIN ∨ I64_MAX < I64_MIN) by omega)]
    · by_cases b : I64_MAX < q
      · simp only [a, b, ite_true, ite_false]
        rw [if_neg (show ¬(I64_MAX < I64_MIN ∨ I64_MAX < I64_MAX) by omega)]
      · simp only [a, b, ite_false, or_false]
  · have : ¬(I128_MIN ≤ num ∧ num ≤ I128_MAX) := hn
    simp only [this, ite_false]

/-- When the function is `.ok` (funding.rs:156): for valid inputs it returns a value exactly when
    `(exec - entry) * signed close` fits `i128`; the final `i64::try_from` (funding.rs:177) never
    fails, so no `Overflow` comes from the size of the result, in either direction. Hypotheses:
    non-zero inputs (else `InvalidInput`) and `u64` prices (their Rust type). -/
theorem pricePnl_ok (positionSize : Int) (closeAbs entry exec : Nat) (hp : positionSize ≠ 0)
    (hc : 0 < closeAbs) (he : 0 < entry) (hx : 0 < exec) (hentry : entry ≤ U64_MAX)
    (hexec : exec ≤ U64_MAX) :
    (∃ v, pricePnl positionSize closeAbs entry exec = .ok v) ↔
      inI128 (((exec : Int) - entry) * (if 0 < positionSize then (closeAbs : Int)
          else -(closeAbs : Int))) := by
  rw [pricePnl_closed _ _ _ _ hp hc he hx hentry hexec]
  simp only
  generalize ((exec : Int) - entry) * (if 0 < positionSize then (closeAbs : Int)
      else -(closeAbs : Int)) = num
  by_cases h : inI128 num
  · rw [if_pos h]; exact ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩
  · rw [if_neg h]; exact ⟨fun ⟨_, e⟩ => (nomatch e), fun h' => absurd h' h⟩

/-- A close of at most 2^63 units always yields a value: `|exec - entry| < 2^64` and
    `close ≤ 2^63` keep the product inside `i128`, so the function cannot fail at all.
    Hypotheses: non-zero inputs, `u64` prices; `closeAbs ≤ 2^63` holds whenever the closed size
    is at most the magnitude of the `i64` position (the function has no caller in the engine
    crate that enforces it; the condition is stated, not assumed of the Rust type `u64`). -/
theorem pricePnl_ok_of_close_le (positionSize : Int) (closeAbs entry exec : Nat)
    (hp : positionSize ≠ 0) (hc : 0 < closeAbs) (he : 0 < entry) (hx : 0 < exec)
    (hentry : entry ≤ U64_MAX) (hexec : exec ≤ U64_MAX) (hcl : closeAbs ≤ 2 ^ 63) :
    ∃ v, pricePnl positionSize closeAbs entry exec = .ok v := by
  rw [pricePnl_ok _ _ _ _ hp hc he hx hentry hexec]
  have c := consts
  simp only [U64_MAX] at hentry hexec
  generalize hd : (exec : Int) - entry = d
  generalize hs : (if 0 < positionSize then (closeAbs : Int) else -(closeAbs : Int)) = s
  have hdb : d.natAbs ≤ 2 ^ 64 - 1 := by omega
  have hsb : s.natAbs ≤ 2 ^ 63 := by split at hs <;> omega
  have hm : (d * s).natAbs ≤ (2 ^ 64 - 1) * 2 ^ 63 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hdb hsb
  constructor <;> omega

/-- The value is the exact floor of the price move times the signed close size over `entry`,
    clamped to `[i64::MIN, i64::MAX]`: whatever integer `q` satisfies
    `q * entry ≤ num < (q + 1) * entry`, the result is `q` saturated on both sides. Hypotheses:
    non-zero inputs and `u64` prices (their Rust type). -/
theorem pricePnl_clamp (positionSize : Int) (closeAbs entry exec : Nat) (v q : Int)
    (hp : positionSize ≠ 0) (hc : 0 < closeAbs) (he : 0 < entry) (hx : 0 < exec)
    (hentry : entry ≤ U64_MAX) (hexec : exec ≤ U64_MAX)
    (h : pricePnl positionSize closeAbs entry exec = .ok v) :
    let num := ((exec : Int) - entry) * (if 0 < positionSize
        then (closeAbs : Int) else -(closeAbs : Int))
    q * entry ≤ num → num < (q + 1) * entry →
      v = if q < I64_MIN then I64_MIN else if I64_MAX < q then I64_MAX else q := by
  rw [pricePnl_closed _ _ _ _ hp hc he hx hentry hexec] at h
  simp only at h ⊢
  generalize ((exec : Int) - entry) * (if 0 < positionSize then (closeAbs : Int)
      else -(closeAbs : Int)) = num at h ⊢
  intro h1 h2
  have hq : num / entry = q := by
    have e1 : q ≤ num / entry := (Int.le_ediv_iff_mul_le (by omega)).2 h1
    have e2 : num / entry < q + 1 := (Int.ediv_lt_iff_lt_mul (by omega)).2 h2
    omega
  split at h
  · cases h; rw [hq]
  · cases h

/-- A loss larger than `i64::MIN` quote atoms is booked as exactly `i64::MIN`: when the exact
    move `num` is below `i64::MIN * entry` (and fits `i128`, the only failure left), the function
    returns `.ok i64::MIN` instead of an error. Hypotheses: non-zero inputs, `u64` prices, and the
    `checked_mul` at funding.rs:173 succeeding. -/
theorem pricePnl_loss_saturates (positionSize : Int) (closeAbs entry exec : Nat)
    (hp : positionSize ≠ 0) (hc : 0 < closeAbs) (he : 0 < entry) (hx : 0 < exec)
    (hentry : entry ≤ U64_MAX) (hexec : exec ≤ U64_MAX)
    (hn : inI128 (((exec : Int) - entry) * (if 0 < positionSize then (closeAbs : Int)
        else -(closeAbs : Int))))
    (hl : ((exec : Int) - entry) * (if 0 < positionSize then (closeAbs : Int)
        else -(closeAbs : Int)) <
      I64_MIN * entry) :
    pricePnl positionSize closeAbs entry exec = .ok I64_MIN := by
  rw [pricePnl_closed _ _ _ _ hp hc he hx hentry hexec]
  simp only
  generalize ((exec : Int) - entry) * (if 0 < positionSize then (closeAbs : Int)
      else -(closeAbs : Int)) = num at hn hl ⊢
  have : num / entry < I64_MIN := (Int.ediv_lt_iff_lt_mul (by omega)).2 hl
  rw [if_pos hn, if_pos this]

/-- A gain of at least `i64::MAX + 1` quote atoms is booked as exactly `i64::MAX`. Hypotheses as
    in `pricePnl_loss_saturates`. -/
theorem pricePnl_gain_saturates (positionSize : Int) (closeAbs entry exec : Nat)
    (hp : positionSize ≠ 0) (hc : 0 < closeAbs) (he : 0 < entry) (hx : 0 < exec)
    (hentry : entry ≤ U64_MAX) (hexec : exec ≤ U64_MAX)
    (hn : inI128 (((exec : Int) - entry) * (if 0 < positionSize then (closeAbs : Int)
        else -(closeAbs : Int))))
    (hg : (I64_MAX + 1) * entry ≤
      ((exec : Int) - entry) * (if 0 < positionSize then (closeAbs : Int) else -(closeAbs : Int))) :
    pricePnl positionSize closeAbs entry exec = .ok I64_MAX := by
  rw [pricePnl_closed _ _ _ _ hp hc he hx hentry hexec]
  simp only
  generalize ((exec : Int) - entry) * (if 0 < positionSize then (closeAbs : Int)
      else -(closeAbs : Int)) = num at hn hg ⊢
  have c := consts
  have : I64_MAX + 1 ≤ num / entry := (Int.le_ediv_iff_mul_le (by omega)).2 hg
  rw [if_pos hn, if_neg (by omega), if_pos (by omega)]

/-- The closing result never credits more than the exact price move and, unless saturated, is
    short of it by less than one atom: `v * entry ≤ num` unless `v = i64::MIN` (a loss capped
    there), `num < (v + 1) * entry` unless `v = i64::MAX` (a gain capped there), and `v` is an
    `i64`. Hypotheses: non-zero inputs and `u64` prices (their Rust type). -/
theorem pricePnl_floor (positionSize : Int) (closeAbs entry exec : Nat) (v : Int)
    (hp : positionSize ≠ 0) (hc : 0 < closeAbs) (he : 0 < entry) (hx : 0 < exec)
    (hentry : entry ≤ U64_MAX) (hexec : exec ≤ U64_MAX)
    (h : pricePnl positionSize closeAbs entry exec = .ok v) :
    let num := ((exec : Int) - entry) * (if 0 < positionSize
        then (closeAbs : Int) else -(closeAbs : Int))
    (I64_MIN < v → v * entry ≤ num) ∧ (v < I64_MAX → num < (v + 1) * entry) ∧ I64_MIN ≤ v ∧
      v ≤ I64_MAX := by
  rw [pricePnl_closed _ _ _ _ hp hc he hx hentry hexec] at h
  simp only at h ⊢
  generalize ((exec : Int) - entry) * (if 0 < positionSize then (closeAbs : Int)
      else -(closeAbs : Int)) = num at h ⊢
  have c := consts
  have a := Int.ediv_mul_le num (b := entry) (by omega)
  have b := Int.lt_mul_ediv_self_add (x := num) (k := entry) (by omega)
  have b' : num < (num / entry + 1) * entry := by rw [Int.add_mul, Int.one_mul, Int.mul_comm]; omega
  split at h
  · cases h
    generalize hq : num / entry = q at a b'
    have e : (0 : Int) ≤ entry := by omega
    by_cases hl : q < I64_MIN
    · simp only [hl, ite_true]
      have := Int.mul_le_mul_of_nonneg_right (show q + 1 ≤ I64_MIN by omega) e
      have := Int.mul_le_mul_of_nonneg_right (show I64_MIN ≤ I64_MIN + 1 by omega) e
      refine ⟨by omega, fun _ => by omega, by omega, by omega⟩
    · by_cases hg : I64_MAX < q
      · simp only [hl, hg, ite_true, ite_false]
        have := Int.mul_le_mul_of_nonneg_right (show I64_MAX ≤ q by omega) e
        refine ⟨fun _ => by omega, fun _ => by omega, by omega, by omega⟩
      · simp only [hl, hg, ite_false]
        exact ⟨fun _ => a, fun _ => b', by omega, by omega⟩
  · cases h

/-- The funding rate for every `i64` premium (funding.rs:49): never above 0.1 % per 9000 slots in
    absolute value, zero inside the 0.05 % deadband, never of the opposite sign of the premium, and
    pinned at the cap from a premium of 34,359,739 / 2^32 (about 0.8 %). Settles
    `funding_rate_deadband_and_cap` for every `i64` (Kani ran `i32` plus the two extremes).
    Hypothesis: the premium is an `i64` (its Rust type). -/
theorem fundingRate_props (p : Int) (hp : I64_MIN ≤ p ∧ p ≤ I64_MAX) :
    ∃ r, fundingRate p = .ok r ∧ -RATE_CAP ≤ r ∧ r ≤ RATE_CAP ∧ (p.natAbs < 2147480 → r = 0) ∧
      (0 < r → 0 < p) ∧ (r < 0 → p < 0) ∧ (34359739 ≤ p → r = RATE_CAP) ∧
      (p ≤ -34359739 → r = -RATE_CAP) :=
  ⟨rateClosed p, fundingRate_closed p hp, (rateClosed_bounds p).1, (rateClosed_bounds p).2,
    rateClosed_deadband p, (rateClosed_sign p).1, (rateClosed_sign p).2,
    (rateClosed_saturates p).1, (rateClosed_saturates p).2.1⟩

/-- A larger premium never yields a smaller funding rate. Hypothesis: both premiums are `i64`. -/
theorem fundingRate_mono (p q r s : Int) (hp : I64_MIN ≤ p ∧ p ≤ I64_MAX)
    (hq : I64_MIN ≤ q ∧ q ≤ I64_MAX) (h : p ≤ q) (hr : fundingRate p = .ok r)
    (hs : fundingRate q = .ok s) : r ≤ s := by
  rw [fundingRate_closed p hp] at hr
  rw [fundingRate_closed q hq] at hs
  cases hr; cases hs
  exact rateClosed_mono p q h

end ColadaEngineM.Funding
