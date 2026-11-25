/-
  Rounding always goes against the user, for every value.

  Every theorem below is about the specifications in `ColadaEngine/Spec/Convert.lean`, the
  definitions the differential test runs against the Rust. Notation used in the comments:
  `X = atoms * price * 10^6` and `D = scale * 2^64`, so the exact quote value of `atoms` is
  `X / D`; for a quote amount `q`, the exact number of atoms is `q * D / (price * 10^6)`.
  Statements are cleared of denominators: they compare products of naturals.
-/
import ColadaEngine.Spec.Convert

namespace ColadaEngine

open Convert

/-! ## Reading the monadic specifications -/

namespace Lemmas

theorem bind_ok {ε α β} (m : Except ε α) (f : α → Except ε β) (v : β) :
    (m >>= f) = .ok v ↔ ∃ x, m = .ok x ∧ f x = .ok v := by
  cases m <;> simp [bind, Except.bind]

theorem except_bind_ok {ε α β} (m : Except ε α) (f : α → Except ε β) (v : β) :
    m.bind f = .ok v ↔ ∃ x, m = .ok x ∧ f x = .ok v := by
  cases m <;> simp [Except.bind]

theorem throw_ne_ok {ε α} (e : ε) (v : α) : (throw e : Except ε α) ≠ .ok v := by
  simp [throw, throwThe, MonadExceptOf.throw]

theorem checkU256_ok {x y : Nat} : checkU256 x = .ok y ↔ x ≤ U256_MAX ∧ x = y := by
  unfold checkU256; split <;> simp_all; omega

theorem shl64_ok {x y : Nat} : shl64 x = .ok y ↔ x < 2 ^ 192 ∧ x * Q64 = y := by
  unfold shl64; split <;> simp_all; omega

theorem divFloor_ok {n d y : Nat} : divFloor n d = .ok y ↔ d ≠ 0 ∧ n / d = y := by
  unfold divFloor; split <;> simp_all

theorem divCeil_ok {n d y : Nat} : divCeil n d = .ok y ↔ d ≠ 0 ∧ ceilDiv n d = y := by
  unfold divCeil; split <;> simp_all

theorem tryU64_ok {x y : Nat} : tryU64 x = .ok y ↔ x ≤ U64_MAX ∧ x = y := by
  unfold tryU64; split <;> simp_all; omega

theorem overflowToEnvelope_ok {r : Except MathError Nat} {y : Nat} :
    overflowToEnvelope r = .ok y ↔ r = .ok y := by
  unfold overflowToEnvelope; split <;> simp_all

theorem pure_ok {ε α} {x y : α} : (pure x : Except ε α) = .ok y ↔ x = y := by
  simp [pure, Except.pure]

/-- The `if price = 0 then throw` guard. -/
theorem guard_ok {β} {c : Prop} [Decidable c] {e : MathError} {k : Unit → Except MathError β}
    {v : β} (h : (if c then (throw e : Except MathError Unit) >>= k else k ()) = .ok v) :
    ¬c ∧ k () = .ok v := by
  split at h
  · rw [bind_ok] at h; obtain ⟨_, h, _⟩ := h; exact absurd h (throw_ne_ok _ _)
  · exact ⟨by assumption, h⟩

/-! ## Floor and ceiling -/

theorem floor_bounds (n d : Nat) (hd : 0 < d) : n / d * d ≤ n ∧ n < n / d * d + d := by
  have h1 := Nat.div_add_mod n d
  have h2 := Nat.mod_lt n hd
  rw [Nat.mul_comm] at h1
  omega

theorem ceil_bounds (n d : Nat) (hd : 0 < d) :
    n ≤ ceilDiv n d * d ∧ ceilDiv n d * d < n + d := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) hd
  rw [Nat.mul_comm] at h1
  omega

/-- `ceilDiv n d` is the least `a` with `n ≤ a * d`. -/
theorem ceil_le_iff (n d a : Nat) (hd : 0 < d) : ceilDiv n d ≤ a ↔ n ≤ a * d := by
  have ⟨h1, h2⟩ := ceil_bounds n d hd
  constructor
  · intro h; exact Nat.le_trans h1 (Nat.mul_le_mul_right d h)
  · intro h
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    rw [Nat.succ_mul]; omega

/-- `n / d` is the greatest `a` with `a * d ≤ n`. -/
theorem le_floor_iff (n d a : Nat) (hd : 0 < d) : a ≤ n / d ↔ a * d ≤ n :=
  Nat.le_div_iff_mul_le hd

theorem lt_succ_mul {a b d : Nat} (h : a * d < (b + 1) * d) : a ≤ b :=
  Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h)

/-! ## Scale -/

theorem scale_cases {d s : Nat} (h : collateralScale d = .ok s) :
    s = 1000000 ∨ s = 10000000 ∨ s = 100000000 ∨ s = 1000000000 := by
  unfold collateralScale at h
  split at h <;> simp_all

theorem scale_pos {d s : Nat} (h : collateralScale d = .ok s) : 0 < s ∧ s ≤ 1000000000 := by
  rcases scale_cases h with rfl | rfl | rfl | rfl <;> decide

theorem D_pos {d s : Nat} (h : collateralScale d = .ok s) : 0 < s * Q64 :=
  Nat.mul_pos (scale_pos h).1 (by unfold Q64; decide)

theorem P_pos {p : Nat} (h : 0 < p) : 0 < p * E6 := Nat.mul_pos h (by unfold E6; decide)

/-! ## Forward evaluation -/

theorem ok_bind {ε α β} (x : α) (f : α → Except ε β) : (Except.ok x >>= f) = f x := rfl

theorem ok_bind' {ε α β} (x : α) (f : α → Except ε β) : (Except.ok x).bind f = f x := rfl

theorem envelope_ok (y : Nat) : overflowToEnvelope (.ok y) = .ok y := rfl

theorem scale_unique {d s s' : Nat} (h : collateralScale d = .ok s)
    (h' : collateralScale d = .ok s') : s = s' := by
  rw [h] at h'; cases h'; rfl

theorem ite_neg' {α} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b := by
  split
  · contradiction
  · rfl

theorem ite_pos' {α} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a := by
  split
  · rfl
  · contradiction

theorem checkU256_of_le {x : Nat} (h : x ≤ U256_MAX) : checkU256 x = .ok x := by
  unfold checkU256; split
  · rfl
  · contradiction

theorem shl64_of_lt {x : Nat} (h : x < 2 ^ 192) : shl64 x = .ok (x * Q64) := by
  unfold shl64; split
  · rfl
  · contradiction

theorem divFloor_of_pos {n d : Nat} (h : 0 < d) : divFloor n d = .ok (n / d) := by
  unfold divFloor; exact ite_neg' (Nat.ne_of_gt h)

theorem divCeil_of_pos {n d : Nat} (h : 0 < d) : divCeil n d = .ok (ceilDiv n d) := by
  unfold divCeil; exact ite_neg' (Nat.ne_of_gt h)

theorem tryU64_of_le {x : Nat} (h : x ≤ U64_MAX) : tryU64 x = .ok x := by
  unfold tryU64; split
  · rfl
  · contradiction

/-! ## Type ranges -/

theorem u64_u128_e6_lt : U64_MAX * U128_MAX * E6 < 2 ^ 192 * Q64 := by
  unfold U64_MAX U128_MAX E6 Q64; decide

theorem u128_e6_lt : U128_MAX * E6 ≤ U256_MAX := by
  unfold U128_MAX E6 U256_MAX; decide

theorem u256_lt : 2 ^ 192 * Q64 = U256_MAX + 1 := by
  unfold Q64 U256_MAX; decide

/-- The product of a `u64` amount, a `u128` price and `10^6` fits a `U256` with room to spare. -/
theorem atoms_price_bound {a p : Nat} (ha : a ≤ U64_MAX) (hp : p ≤ U128_MAX) :
    a * (p * E6) < 2 ^ 192 * Q64 := by
  have h1 : a * (p * E6) ≤ U64_MAX * (U128_MAX * E6) :=
    Nat.mul_le_mul ha (Nat.mul_le_mul_right E6 hp)
  have := u64_u128_e6_lt
  rw [Nat.mul_assoc] at this
  omega

end Lemmas

open Lemmas

/-! ## What a successful result is -/

/-- A successful `quote_e6_floor_wide` returns `floor(atoms * price * 10^6 / (scale * 2^64))`. -/
theorem quoteE6FloorWide_ok {a p d v : Nat} (h : quoteE6FloorWide a p d = .ok v) :
    ∃ s, collateralScale d = .ok s ∧ 0 < p ∧ v = a * (p * E6) / (s * Q64) := by
  unfold quoteE6FloorWide at h
  rw [bind_ok] at h
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, ?_⟩
  obtain ⟨hp, h⟩ := guard_ok h
  simp only [bind_ok, checkU256_ok, shl64_ok, divFloor_ok] at h
  obtain ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, rfl⟩ := h
  exact ⟨by omega, by rw [Nat.mul_assoc]⟩

/-- A successful `atom_ratio_wide` returns `(quote * scale * 2^64, price * 10^6)`. -/
theorem atomRatioWide_ok {q p d n den : Nat} (h : atomRatioWide q p d = .ok (n, den)) :
    ∃ s, collateralScale d = .ok s ∧ 0 < p ∧ n = q * (s * Q64) ∧ den = p * E6 := by
  unfold atomRatioWide at h
  rw [bind_ok] at h
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, ?_⟩
  obtain ⟨hp, h⟩ := guard_ok h
  simp only [bind_ok, except_bind_ok, overflowToEnvelope_ok, checkU256_ok, shl64_ok, pure_ok] at h
  obtain ⟨_, ⟨_, ⟨_, rfl⟩, _, rfl⟩, _, ⟨_, rfl⟩, h⟩ := h
  cases h
  exact ⟨by omega, by rw [Nat.mul_assoc], rfl⟩

/-- A successful `atoms_debit_ceil_wide` returns `ceil(quote * scale * 2^64 / (price * 10^6))`. -/
theorem atomsDebitCeilWide_ok {q p d c : Nat} (h : atomsDebitCeilWide q p d = .ok c) :
    ∃ s, collateralScale d = .ok s ∧ 0 < p ∧ c = ceilDiv (q * (s * Q64)) (p * E6) := by
  unfold atomsDebitCeilWide at h
  rw [bind_ok] at h
  obtain ⟨⟨n, den⟩, hr, h⟩ := h
  obtain ⟨s, hs, hp, rfl, rfl⟩ := atomRatioWide_ok hr
  rw [divCeil_ok] at h
  exact ⟨s, hs, hp, h.2.symm⟩

/-- A successful `atoms_payout_floor_wide` returns `floor(quote * scale * 2^64 / (price * 10^6))`. -/
theorem atomsPayoutFloorWide_ok {q p d b : Nat} (h : atomsPayoutFloorWide q p d = .ok b) :
    ∃ s, collateralScale d = .ok s ∧ 0 < p ∧ b = q * (s * Q64) / (p * E6) := by
  unfold atomsPayoutFloorWide at h
  rw [bind_ok] at h
  obtain ⟨⟨n, den⟩, hr, h⟩ := h
  obtain ⟨s, hs, hp, rfl, rfl⟩ := atomRatioWide_ok hr
  rw [divFloor_ok] at h
  exact ⟨s, hs, hp, h.2.symm⟩

/-- A successful `credited_quote_e6_wide` returns `floor(floor(value) * 5000 / 10000)`. -/
theorem creditedQuoteE6Wide_ok {a p d c : Nat} (h : creditedQuoteE6Wide a p d = .ok c) :
    ∃ v, quoteE6FloorWide a p d = .ok v ∧ c = v * CF_BPS / BPS := by
  unfold creditedQuoteE6Wide at h
  simp only [bind_ok, checkU256_ok, divFloor_ok] at h
  obtain ⟨v, hv, _, ⟨_, rfl⟩, _, rfl⟩ := h
  exact ⟨v, hv, rfl⟩


/-! ## Every valid input succeeds -/

/-- For every `u64` amount and every nonzero `u128` price, `quote_e6_floor_wide` succeeds:
    no valuation of a real balance can fail on overflow. -/
theorem quoteE6FloorWide_eval {a p d s : Nat} (hs : collateralScale d = .ok s) (hp : 0 < p)
    (ha : a ≤ U64_MAX) (hp' : p ≤ U128_MAX) :
    quoteE6FloorWide a p d = .ok (a * (p * E6) / (s * Q64)) := by
  have hb := atoms_price_bound ha hp'
  have hu := u256_lt
  have h1 : a * p ≤ a * (p * E6) := Nat.mul_le_mul_left a (Nat.le_mul_of_pos_right p (by unfold E6; decide))
  have h2 : a * p * E6 ≤ U256_MAX := by rw [Nat.mul_assoc]; omega
  have h3 : s < 2 ^ 192 := by have := (scale_pos hs).2; omega
  unfold quoteE6FloorWide
  rw [hs, ok_bind, ite_neg' (Nat.ne_of_gt hp), checkU256_of_le (by omega), ok_bind,
    checkU256_of_le h2, ok_bind, shl64_of_lt h3, ok_bind, divFloor_of_pos (D_pos hs),
    Nat.mul_assoc]

/-- `atom_ratio_wide` succeeds exactly when `quote * scale < 2^192` (for a nonzero `u128`
    price and valid decimals). -/
theorem atomRatioWide_eval {q p d s : Nat} (hs : collateralScale d = .ok s) (hp : 0 < p)
    (hp' : p ≤ U128_MAX) (hq : q * s < 2 ^ 192) :
    atomRatioWide q p d = .ok (q * (s * Q64), p * E6) := by
  have hu := u256_lt
  have h1 : q * s ≤ U256_MAX := by
    have : 2 ^ 192 ≤ 2 ^ 192 * Q64 := Nat.le_mul_of_pos_right _ (by unfold Q64; decide)
    omega
  unfold atomRatioWide
  rw [hs, ok_bind, ite_neg' (Nat.ne_of_gt hp), checkU256_of_le h1, ok_bind', shl64_of_lt hq,
    envelope_ok, ok_bind, checkU256_of_le (Nat.le_trans (Nat.mul_le_mul_right E6 hp') u128_e6_lt),
    ok_bind, Nat.mul_assoc]
  rfl

/-- A quote amount whose atom numerator `quote * scale * 2^64` does not fit 256 bits is
    refused with `OutOfEnvelope`, never wrapped. -/
theorem atomRatioWide_outOfEnvelope {q p d s : Nat} (hs : collateralScale d = .ok s)
    (hp : 0 < p) (hq : 2 ^ 192 ≤ q * s) :
    atomRatioWide q p d = .error .outOfEnvelope := by
  unfold atomRatioWide
  rw [hs, ok_bind, ite_neg' (Nat.ne_of_gt hp)]
  by_cases h1 : q * s ≤ U256_MAX
  · rw [checkU256_of_le h1, ok_bind']
    unfold shl64
    rw [ite_neg' (Nat.not_lt.mpr hq)]
    rfl
  · unfold checkU256
    rw [ite_neg' h1]
    rfl

theorem atomsDebitCeilWide_eval {q p d s : Nat} (hs : collateralScale d = .ok s) (hp : 0 < p)
    (hp' : p ≤ U128_MAX) (hq : q * s < 2 ^ 192) :
    atomsDebitCeilWide q p d = .ok (ceilDiv (q * (s * Q64)) (p * E6)) := by
  unfold atomsDebitCeilWide
  rw [atomRatioWide_eval hs hp hp' hq, ok_bind]
  exact divCeil_of_pos (P_pos hp)

theorem atomsPayoutFloorWide_eval {q p d s : Nat} (hs : collateralScale d = .ok s) (hp : 0 < p)
    (hp' : p ≤ U128_MAX) (hq : q * s < 2 ^ 192) :
    atomsPayoutFloorWide q p d = .ok (q * (s * Q64) / (p * E6)) := by
  unfold atomsPayoutFloorWide
  rw [atomRatioWide_eval hs hp hp' hq, ok_bind]
  exact divFloor_of_pos (P_pos hp)

theorem atomsDebitCeilWide_outOfEnvelope {q p d s : Nat} (hs : collateralScale d = .ok s)
    (hp : 0 < p) (hq : 2 ^ 192 ≤ q * s) :
    atomsDebitCeilWide q p d = .error .outOfEnvelope := by
  unfold atomsDebitCeilWide
  rw [atomRatioWide_outOfEnvelope hs hp hq]
  rfl

theorem atomsPayoutFloorWide_outOfEnvelope {q p d s : Nat} (hs : collateralScale d = .ok s)
    (hp : 0 < p) (hq : 2 ^ 192 ≤ q * s) :
    atomsPayoutFloorWide q p d = .error .outOfEnvelope := by
  unfold atomsPayoutFloorWide
  rw [atomRatioWide_outOfEnvelope hs hp hq]
  rfl

/-- For every `u64` amount and every nonzero `u128` low price, the margin credit succeeds. -/
theorem creditedQuoteE6Wide_eval {a p d s : Nat} (hs : collateralScale d = .ok s) (hp : 0 < p)
    (ha : a ≤ U64_MAX) (hp' : p ≤ U128_MAX) :
    creditedQuoteE6Wide a p d = .ok (a * (p * E6) / (s * Q64) * CF_BPS / BPS) := by
  have hb := atoms_price_bound ha hp'
  have hu := u256_lt
  have hv : a * (p * E6) / (s * Q64) < 2 ^ 192 := by
    have ⟨h1, _⟩ := floor_bounds (a * (p * E6)) (s * Q64) (D_pos hs)
    have h2 : a * (p * E6) / (s * Q64) * Q64 ≤ a * (p * E6) / (s * Q64) * (s * Q64) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left Q64 (scale_pos hs).1)
    exact Nat.lt_of_mul_lt_mul_right (a := Q64) (by omega)
  have hc : a * (p * E6) / (s * Q64) * CF_BPS ≤ U256_MAX := by
    have : 2 ^ 192 * CF_BPS ≤ U256_MAX := by unfold CF_BPS U256_MAX; decide
    have := Nat.mul_le_mul_right CF_BPS (Nat.le_of_lt hv)
    omega
  unfold creditedQuoteE6Wide
  rw [quoteE6FloorWide_eval hs hp ha hp', ok_bind, checkU256_of_le hc, ok_bind]
  exact divFloor_of_pos (by unfold BPS; decide)

/-! ## Rounding goes against the user -/

/-- Valuing collateral never over-credits: the quote value returned for `atoms` is at most
    their exact value, and less than one quote unit (10^-6) below it. -/
theorem quoteE6FloorWide_rounds_down {a p d v s : Nat} (h : quoteE6FloorWide a p d = .ok v)
    (hs : collateralScale d = .ok s) :
    v * (s * Q64) ≤ a * (p * E6) ∧ a * (p * E6) < (v + 1) * (s * Q64) := by
  obtain ⟨s', hs', _, rfl⟩ := quoteE6FloorWide_ok h
  cases scale_unique hs hs'
  have := floor_bounds (a * (p * E6)) (s * Q64) (D_pos hs)
  rw [Nat.succ_mul]; omega

/-- A payout never pays more atoms than the quote owed is worth, and misses the exact amount
    by less than one atom: the user can never be overpaid by rounding. -/
theorem atomsPayoutFloorWide_rounds_down {q p d b s : Nat} (h : atomsPayoutFloorWide q p d = .ok b)
    (hs : collateralScale d = .ok s) :
    b * (p * E6) ≤ q * (s * Q64) ∧ q * (s * Q64) < (b + 1) * (p * E6) := by
  obtain ⟨s', hs', hp, rfl⟩ := atomsPayoutFloorWide_ok h
  cases scale_unique hs hs'
  have := floor_bounds (q * (s * Q64)) (p * E6) (P_pos hp)
  rw [Nat.succ_mul]; omega

/-- A debit always takes atoms worth at least the quote charged, and exceeds the exact amount
    by less than one atom: the protocol can never under-collect by rounding. -/
theorem atomsDebitCeilWide_rounds_up {q p d c s : Nat} (h : atomsDebitCeilWide q p d = .ok c)
    (hs : collateralScale d = .ok s) :
    q * (s * Q64) ≤ c * (p * E6) ∧ c * (p * E6) < q * (s * Q64) + p * E6 := by
  obtain ⟨s', hs', hp, rfl⟩ := atomsDebitCeilWide_ok h
  cases scale_unique hs hs'
  exact ceil_bounds (q * (s * Q64)) (p * E6) (P_pos hp)

/-- A payout is the largest number of atoms whose value does not exceed the quote owed. -/
theorem atomsPayoutFloorWide_greatest {q p d b s a : Nat} (h : atomsPayoutFloorWide q p d = .ok b)
    (hs : collateralScale d = .ok s) (ha : a * (p * E6) ≤ q * (s * Q64)) : a ≤ b := by
  have ⟨_, h2⟩ := atomsPayoutFloorWide_rounds_down h hs
  exact lt_succ_mul (Nat.lt_of_le_of_lt ha h2)

/-- A debit is the smallest number of atoms whose value covers the quote charged. -/
theorem atomsDebitCeilWide_least {q p d c s a : Nat} (h : atomsDebitCeilWide q p d = .ok c)
    (hs : collateralScale d = .ok s) (ha : q * (s * Q64) ≤ a * (p * E6)) : c ≤ a := by
  obtain ⟨s', hs', hp, rfl⟩ := atomsDebitCeilWide_ok h
  cases scale_unique hs hs'
  exact (ceil_le_iff _ _ _ (P_pos hp)).mpr ha

/-- The margin credit is never more than half the exact value of the atoms (the 50 %
    collateral factor), and falls short of that half by less than one quote unit. -/
theorem creditedQuoteE6Wide_rounds_down {a p d c s : Nat} (h : creditedQuoteE6Wide a p d = .ok c)
    (hs : collateralScale d = .ok s) :
    2 * c * (s * Q64) ≤ a * (p * E6) ∧ a * (p * E6) < (2 * c + 2) * (s * Q64) := by
  obtain ⟨v, hv, rfl⟩ := creditedQuoteE6Wide_ok h
  have ⟨h1, h2⟩ := quoteE6FloorWide_rounds_down hv hs
  have e1 : 2 * (v * CF_BPS / BPS) ≤ v := by unfold CF_BPS BPS; omega
  have e2 : v + 1 ≤ 2 * (v * CF_BPS / BPS) + 2 := by unfold CF_BPS BPS; omega
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ e1) h1,
    Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ e2)⟩

/-- The credit is at least `m` exactly when half the exact value of the atoms is at least `m`. -/
theorem creditedQuoteE6Wide_ge_iff {a p d c s m : Nat} (h : creditedQuoteE6Wide a p d = .ok c)
    (hs : collateralScale d = .ok s) : m ≤ c ↔ 2 * m * (s * Q64) ≤ a * (p * E6) := by
  obtain ⟨v, hv, rfl⟩ := creditedQuoteE6Wide_ok h
  obtain ⟨s', hs', _, rfl⟩ := quoteE6FloorWide_ok hv
  cases scale_unique hs hs'
  rw [← le_floor_iff _ _ _ (D_pos hs)]
  unfold CF_BPS BPS; omega

/-! ## Round trips never create value -/

/-- Atoms → quote → atoms: converting a balance to quote and paying the quote back never
    returns more atoms than were valued, and loses less than one atom plus the atoms worth
    one quote unit. -/
theorem round_trip_atoms {a p d v b s : Nat} (hv : quoteE6FloorWide a p d = .ok v)
    (hb : atomsPayoutFloorWide v p d = .ok b) (hs : collateralScale d = .ok s) :
    b ≤ a ∧ a * (p * E6) < (b + 1) * (p * E6) + s * Q64 := by
  have ⟨h1, h2⟩ := quoteE6FloorWide_rounds_down hv hs
  have ⟨h3, h4⟩ := atomsPayoutFloorWide_rounds_down hb hs
  obtain ⟨_, _, hp, _⟩ := atomsPayoutFloorWide_ok hb
  rw [Nat.succ_mul] at h2
  exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_trans h3 h1) (P_pos hp), by omega⟩

/-- Quote → atoms → quote: paying a quote amount in atoms and valuing those atoms never gives
    back more than the quote, and loses less than one quote unit plus the value of one atom. -/
theorem round_trip_quote {q p d b v s : Nat} (hb : atomsPayoutFloorWide q p d = .ok b)
    (hv : quoteE6FloorWide b p d = .ok v) (hs : collateralScale d = .ok s) :
    v ≤ q ∧ q * (s * Q64) < (v + 1) * (s * Q64) + p * E6 := by
  have ⟨h1, h2⟩ := atomsPayoutFloorWide_rounds_down hb hs
  have ⟨h3, h4⟩ := quoteE6FloorWide_rounds_down hv hs
  rw [Nat.succ_mul] at h2
  exact ⟨Nat.le_of_mul_le_mul_right (Nat.le_trans h3 h1) (D_pos hs), by omega⟩

/-- Quote → debited atoms → quote: the atoms debited for a charge are always worth at least
    the charge, and over-collect by less than the value of one atom. -/
theorem round_trip_debit_quote {q p d c v s : Nat} (hc : atomsDebitCeilWide q p d = .ok c)
    (hv : quoteE6FloorWide c p d = .ok v) (hs : collateralScale d = .ok s) :
    q ≤ v ∧ v * (s * Q64) < q * (s * Q64) + p * E6 := by
  have ⟨h1, h2⟩ := atomsDebitCeilWide_rounds_up hc hs
  have ⟨h3, h4⟩ := quoteE6FloorWide_rounds_down hv hs
  exact ⟨lt_succ_mul (Nat.lt_of_le_of_lt h1 h4), by omega⟩

/-- Atoms → quote → debited atoms: charging the user the value of their own balance never
    takes more atoms than the balance. -/
theorem round_trip_atoms_debit {a p d v c s : Nat} (hv : quoteE6FloorWide a p d = .ok v)
    (hc : atomsDebitCeilWide v p d = .ok c) (hs : collateralScale d = .ok s) : c ≤ a :=
  atomsDebitCeilWide_least hc hs (quoteE6FloorWide_rounds_down hv hs).1

/-- The atoms round-trip bound is nearly tight: at a price of about 0.001 quote per token
    (six decimals), 999 atoms are valued at 0 and pay back 0 atoms, a loss of 999 atoms where
    the bound allows at most 1000 (one atom plus the 1000 atoms worth one quote unit). -/
theorem round_trip_atoms_witness :
    quoteE6FloorWide 999 (2 ^ 64 / 1000) 6 = .ok 0 ∧
    atomsPayoutFloorWide 0 (2 ^ 64 / 1000) 6 = .ok 0 := ⟨rfl, rfl⟩

/-- The quote round-trip bound is nearly tight: at 999.5 quote per token (six decimals), 1998
    quote units buy 1 atom, worth 999 units, a loss of 999 units where the bound allows at
    most 1000 (one unit plus the 999.5 units one atom is worth). -/
theorem round_trip_quote_witness :
    atomsPayoutFloorWide 1998 (2 ^ 64 * 1999 / 2) 6 = .ok 1 ∧
    quoteE6FloorWide 1 (2 ^ 64 * 1999 / 2) 6 = .ok 999 := ⟨rfl, rfl⟩

/-! ## Monotonicity -/

/-- More atoms are never valued lower. -/
theorem quoteE6FloorWide_mono_atoms {a a' p d v v' : Nat} (haa : a ≤ a')
    (h : quoteE6FloorWide a p d = .ok v) (h' : quoteE6FloorWide a' p d = .ok v') : v ≤ v' := by
  obtain ⟨s, hs, _, rfl⟩ := quoteE6FloorWide_ok h
  obtain ⟨s', hs', _, rfl⟩ := quoteE6FloorWide_ok h'
  cases scale_unique hs hs'
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ haa)

/-- A higher price never values the same atoms lower. -/
theorem quoteE6FloorWide_mono_price {a p p' d v v' : Nat} (hpp : p ≤ p')
    (h : quoteE6FloorWide a p d = .ok v) (h' : quoteE6FloorWide a p' d = .ok v') : v ≤ v' := by
  obtain ⟨s, hs, _, rfl⟩ := quoteE6FloorWide_ok h
  obtain ⟨s', hs', _, rfl⟩ := quoteE6FloorWide_ok h'
  cases scale_unique hs hs'
  exact Nat.div_le_div_right (Nat.mul_le_mul_left a (Nat.mul_le_mul_right E6 hpp))

/-- Adding collateral never lowers the margin credit. -/
theorem creditedQuoteE6Wide_mono_atoms {a a' p d c c' : Nat} (haa : a ≤ a')
    (h : creditedQuoteE6Wide a p d = .ok c) (h' : creditedQuoteE6Wide a' p d = .ok c') :
    c ≤ c' := by
  obtain ⟨v, hv, rfl⟩ := creditedQuoteE6Wide_ok h
  obtain ⟨v', hv', rfl⟩ := creditedQuoteE6Wide_ok h'
  have := quoteE6FloorWide_mono_atoms haa hv hv'
  unfold CF_BPS BPS; omega

/-- A higher low price never lowers the margin credit. -/
theorem creditedQuoteE6Wide_mono_price {a p p' d c c' : Nat} (hpp : p ≤ p')
    (h : creditedQuoteE6Wide a p d = .ok c) (h' : creditedQuoteE6Wide a p' d = .ok c') :
    c ≤ c' := by
  obtain ⟨v, hv, rfl⟩ := creditedQuoteE6Wide_ok h
  obtain ⟨v', hv', rfl⟩ := creditedQuoteE6Wide_ok h'
  have := quoteE6FloorWide_mono_price hpp hv hv'
  unfold CF_BPS BPS; omega


/-! ## Sweep properties of the conversions -/

/-- The credit is exactly half the floored value, rounded down. -/
theorem creditedQuoteE6Wide_half {a p d c : Nat} (h : creditedQuoteE6Wide a p d = .ok c) :
    ∃ v, quoteE6FloorWide a p d = .ok v ∧ c = v / 2 := by
  obtain ⟨v, hv, rfl⟩ := creditedQuoteE6Wide_ok h
  exact ⟨v, hv, by unfold CF_BPS BPS; omega⟩

/-- Debit and payout of the same quote differ by at most one atom, and are equal exactly when
    the quote is a whole number of atoms. -/
theorem debit_sub_payout {q p d c b s : Nat} (hc : atomsDebitCeilWide q p d = .ok c)
    (hb : atomsPayoutFloorWide q p d = .ok b) (hs : collateralScale d = .ok s) :
    (c = b ∨ c = b + 1) ∧ (c = b ↔ c * (p * E6) = q * (s * Q64)) := by
  have ⟨h1, h2⟩ := atomsDebitCeilWide_rounds_up hc hs
  have ⟨h3, h4⟩ := atomsPayoutFloorWide_rounds_down hb hs
  obtain ⟨_, _, hp, _⟩ := atomsPayoutFloorWide_ok hb
  have hP := P_pos hp
  have hbc : b ≤ c := Nat.le_of_mul_le_mul_right (Nat.le_trans h3 h1) hP
  have hcb : c ≤ b + 1 := lt_succ_mul (d := p * E6) (by rw [Nat.succ_mul (b + 1)]; omega)
  refine ⟨by omega, ⟨fun e => ?_, fun e => ?_⟩⟩
  · subst e; exact Nat.le_antisymm (by omega) h1
  · rw [← e] at h4; exact Nat.le_antisymm (lt_succ_mul h4) hbc

/-- A larger quote never pays out or debits fewer atoms. -/
theorem atoms_mono_quote {q q' p d c c' b b' : Nat} (hqq : q ≤ q')
    (hc : atomsDebitCeilWide q p d = .ok c) (hc' : atomsDebitCeilWide q' p d = .ok c')
    (hb : atomsPayoutFloorWide q p d = .ok b) (hb' : atomsPayoutFloorWide q' p d = .ok b') :
    c ≤ c' ∧ b ≤ b' := by
  obtain ⟨s, hs, hp, rfl⟩ := atomsDebitCeilWide_ok hc
  obtain ⟨s1, hs1, _, rfl⟩ := atomsDebitCeilWide_ok hc'
  obtain ⟨s2, hs2, _, rfl⟩ := atomsPayoutFloorWide_ok hb
  obtain ⟨s3, hs3, _, rfl⟩ := atomsPayoutFloorWide_ok hb'
  cases scale_unique hs hs1; cases scale_unique hs hs2; cases scale_unique hs hs3
  refine ⟨(ceil_le_iff _ _ _ (P_pos hp)).mpr ?_, Nat.div_le_div_right (Nat.mul_le_mul_right _ hqq)⟩
  exact Nat.le_trans (Nat.mul_le_mul_right _ hqq) (ceil_bounds _ _ (P_pos hp)).1

/-- A higher price never pays out or debits more atoms for the same quote. -/
theorem atoms_antitone_price {q p p' d c c' b b' : Nat} (hpp : p ≤ p')
    (hc : atomsDebitCeilWide q p d = .ok c) (hc' : atomsDebitCeilWide q p' d = .ok c')
    (hb : atomsPayoutFloorWide q p d = .ok b) (hb' : atomsPayoutFloorWide q p' d = .ok b') :
    c' ≤ c ∧ b' ≤ b := by
  have ⟨s, hs, hp, _⟩ := atomsDebitCeilWide_ok hc
  have hpe : p * E6 ≤ p' * E6 := Nat.mul_le_mul_right E6 hpp
  have ⟨h1, _⟩ := atomsDebitCeilWide_rounds_up hc hs
  have ⟨h3, _⟩ := atomsPayoutFloorWide_rounds_down hb' hs
  refine ⟨atomsDebitCeilWide_least hc' hs
      (Nat.le_trans h1 (Nat.mul_le_mul_left c hpe)),
    atomsPayoutFloorWide_greatest hb hs (Nat.le_trans (Nat.mul_le_mul_left b' hpe) h3)⟩

theorem scale_mono {d d' s s' : Nat} (hd : d ≤ d') (hs : collateralScale d = .ok s)
    (hs' : collateralScale d' = .ok s') : s ≤ s' := by
  unfold collateralScale at hs hs'
  split at hs <;> split at hs' <;> simp_all <;> omega

/-- The same atoms are worth less (or equal) when the token has more decimals. -/
theorem quoteE6FloorWide_antitone_decimals {a p d d' v v' : Nat} (hd : d ≤ d')
    (h : quoteE6FloorWide a p d = .ok v) (h' : quoteE6FloorWide a p d' = .ok v') : v' ≤ v := by
  obtain ⟨s, hs, _, rfl⟩ := quoteE6FloorWide_ok h
  obtain ⟨s', hs', _, rfl⟩ := quoteE6FloorWide_ok h'
  exact Nat.div_le_div_left (Nat.mul_le_mul_right Q64 (scale_mono hd hs hs')) (D_pos hs)

/-- The same quote needs more (or equal) atoms when the token has more decimals. -/
theorem atoms_mono_decimals {q p d d' c c' b b' : Nat} (hd : d ≤ d')
    (hc : atomsDebitCeilWide q p d = .ok c) (hc' : atomsDebitCeilWide q p d' = .ok c')
    (hb : atomsPayoutFloorWide q p d = .ok b) (hb' : atomsPayoutFloorWide q p d' = .ok b') :
    c ≤ c' ∧ b ≤ b' := by
  have ⟨s, hs, hp, _⟩ := atomsDebitCeilWide_ok hc
  have ⟨s', hs', _, _⟩ := atomsDebitCeilWide_ok hc'
  have hD : q * (s * Q64) ≤ q * (s' * Q64) :=
    Nat.mul_le_mul_left q (Nat.mul_le_mul_right Q64 (scale_mono hd hs hs'))
  have ⟨h1, _⟩ := atomsDebitCeilWide_rounds_up hc' hs'
  have ⟨h3, _⟩ := atomsPayoutFloorWide_rounds_down hb hs
  exact ⟨atomsDebitCeilWide_least hc hs (Nat.le_trans hD h1),
    atomsPayoutFloorWide_greatest hb' hs' (Nat.le_trans h3 hD)⟩

/-! ## Opening: the requirement is exact -/

/-- A successful `open_pre_haircut_requirement` asks for a pre-haircut value of exactly twice
    the initial margin and for `ceil(2 * im * scale * 2^64 / (p_lo * 10^6))` atoms, which fit
    a `u64` and do not exceed the free atoms. -/
theorem openPreHaircutRequirement_ok {im d free : Nat} {pr : PriceBoundsQ64}
    {r : OpenRequirement} (h : openPreHaircutRequirement im pr d free = .ok r) :
    ∃ s, collateralScale d = .ok s ∧ 0 < pr.pLo ∧
      r.requiredPreHaircutQuoteE6Wide = 2 * im ∧
      r.requiredAllocationAtoms = ceilDiv (2 * im * (s * Q64)) (pr.pLo * E6) ∧
      r.requiredAllocationAtoms ≤ U64_MAX ∧ r.requiredAllocationAtoms ≤ free := by
  unfold openPreHaircutRequirement at h
  simp only [bind_ok, checkU256_ok, divCeil_ok] at h
  obtain ⟨s, hs, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, w, hw, h⟩ := h
  have h2 : ceilDiv (im * BPS) CF_BPS = 2 * im := by unfold ceilDiv BPS CF_BPS; omega
  rw [h2] at hw
  obtain ⟨s', hs', hp, rfl⟩ := atomsDebitCeilWide_ok hw
  cases scale_unique hs hs'
  obtain ⟨x, hx, h⟩ := h
  rw [tryU64_ok] at hx
  obtain ⟨hx1, rfl⟩ := hx
  obtain ⟨hf, h⟩ := guard_ok h
  rw [pure_ok] at h
  subst h
  refine ⟨s, hs, hp, h2, rfl, hx1, ?_⟩
  show ceilDiv _ _ ≤ free
  omega

theorem two_im_scale_lt {im s : Nat} (him : im ≤ U64_MAX) (hs : s ≤ 1000000000) :
    2 * im * s < 2 ^ 192 := by
  have h1 : 2 * im * s ≤ 2 * U64_MAX * 1000000000 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 2 him) hs
  have h2 : 2 * U64_MAX * 1000000000 < 2 ^ 192 := by unfold U64_MAX; decide
  omega

/-- The full behaviour of `open_pre_haircut_requirement` on valid inputs (`u64` margin, a
    nonzero `u128` low price): it returns `InvalidNarrowing` when the atoms needed exceed
    `u64`, `InsufficientFreeAtoms` when they exceed the free atoms, and the requirement
    otherwise. -/
theorem openPreHaircutRequirement_eval {im d free s : Nat} {pr : PriceBoundsQ64}
    (hs : collateralScale d = .ok s) (hp : 0 < pr.pLo) (hp' : pr.pLo ≤ U128_MAX)
    (him : im ≤ U64_MAX) :
    openPreHaircutRequirement im pr d free =
      (if ceilDiv (2 * im * (s * Q64)) (pr.pLo * E6) > U64_MAX then .error .invalidNarrowing
       else if ceilDiv (2 * im * (s * Q64)) (pr.pLo * E6) > free then
         .error .insufficientFreeAtoms
       else .ok ⟨2 * im, ceilDiv (2 * im * (s * Q64)) (pr.pLo * E6)⟩) := by
  have hb : im * BPS ≤ U256_MAX := by
    have : U64_MAX * BPS ≤ U256_MAX := by unfold U64_MAX BPS U256_MAX; decide
    exact Nat.le_trans (Nat.mul_le_mul_right BPS him) this
  have h2 : ceilDiv (im * BPS) CF_BPS = 2 * im := by unfold ceilDiv BPS CF_BPS; omega
  unfold openPreHaircutRequirement
  rw [hs, ok_bind, checkU256_of_le hb, ok_bind, divCeil_of_pos (by unfold CF_BPS; decide),
    ok_bind, h2, atomsDebitCeilWide_eval hs hp hp' (two_im_scale_lt him (scale_pos hs).2),
    ok_bind]
  by_cases hn : ceilDiv (2 * im * (s * Q64)) (pr.pLo * E6) ≤ U64_MAX
  · rw [tryU64_of_le hn, ok_bind, ite_neg' (Nat.not_lt.mpr hn)]
    by_cases hf : ceilDiv (2 * im * (s * Q64)) (pr.pLo * E6) > free
    · rw [ite_pos' hf, ite_pos' hf]; rfl
    · rw [ite_neg' hf, ite_neg' hf]; rfl
  · have : tryU64 (ceilDiv (2 * im * (s * Q64)) (pr.pLo * E6)) = .error .invalidNarrowing := by
      unfold tryU64; rw [ite_neg' hn]
    rw [this, ite_pos' (Nat.lt_of_not_le hn)]
    rfl

/-- The allocation reserved for an open is EXACTLY the smallest one whose margin credit
    (value at `p_lo`, rounded down, then halved and rounded down) covers the initial margin:
    an open is never accepted with less backing, and never locks more atoms than needed.
    `p_lo ≤ u128::MAX` is the Rust type of the price. -/
theorem openPreHaircutRequirement_exact {im d free : Nat} {pr : PriceBoundsQ64}
    {r : OpenRequirement} (h : openPreHaircutRequirement im pr d free = .ok r)
    (hp' : pr.pLo ≤ U128_MAX) :
    r.requiredPreHaircutQuoteE6Wide = 2 * im ∧
    (∃ c, creditedQuoteE6Wide r.requiredAllocationAtoms pr.pLo d = .ok c ∧ im ≤ c) ∧
    (∀ a c, creditedQuoteE6Wide a pr.pLo d = .ok c → im ≤ c → r.requiredAllocationAtoms ≤ a) := by
  obtain ⟨s, hs, hp, h1, h2, h3, _⟩ := openPreHaircutRequirement_ok h
  refine ⟨h1, ⟨_, creditedQuoteE6Wide_eval hs hp h3 hp', ?_⟩, ?_⟩
  · rw [creditedQuoteE6Wide_ge_iff (creditedQuoteE6Wide_eval hs hp h3 hp') hs, h2]
    exact (ceil_bounds _ _ (P_pos hp)).1
  · intro a c hc hic
    rw [h2]
    exact (ceil_le_iff _ _ _ (P_pos hp)).mpr ((creditedQuoteE6Wide_ge_iff hc hs).mp hic)

/-- An open is accepted exactly when the free atoms, valued at `p_lo` with the haircut, cover
    the initial margin: a refusal (`InsufficientFreeAtoms` or `InvalidNarrowing`) never turns
    away a user who has enough, and acceptance never admits one who has not. Hypotheses are
    the Rust types (`u64` margin and free atoms, `u128` price), valid decimals, and `p_lo > 0`
    (every `PriceBoundsQ64` comes from `checked_price_bounds` or the identity bounds). -/
theorem openPreHaircutRequirement_accepts_iff {im d free s : Nat} {pr : PriceBoundsQ64}
    (hs : collateralScale d = .ok s) (hp : 0 < pr.pLo) (hp' : pr.pLo ≤ U128_MAX)
    (him : im ≤ U64_MAX) (hfree : free ≤ U64_MAX) :
    (∃ r, openPreHaircutRequirement im pr d free = .ok r) ↔
      ∃ c, creditedQuoteE6Wide free pr.pLo d = .ok c ∧ im ≤ c := by
  have hc := creditedQuoteE6Wide_eval hs hp hfree hp'
  rw [openPreHaircutRequirement_eval hs hp hp' him]
  constructor
  · intro ⟨r, hr⟩
    refine ⟨_, hc, ?_⟩
    rw [creditedQuoteE6Wide_ge_iff hc hs, ← ceil_le_iff _ _ _ (P_pos hp)]
    by_cases h1 : ceilDiv (2 * im * (s * Q64)) (pr.pLo * E6) > U64_MAX
    · rw [ite_pos' h1] at hr; cases hr
    · rw [ite_neg' h1] at hr
      by_cases h2 : ceilDiv (2 * im * (s * Q64)) (pr.pLo * E6) > free
      · rw [ite_pos' h2] at hr; cases hr
      · omega
  · intro ⟨c, hc', hic⟩
    cases hc.symm.trans hc'
    have := (ceil_le_iff _ _ _ (P_pos hp)).mpr ((creditedQuoteE6Wide_ge_iff hc hs).mp hic)
    rw [ite_neg' (by omega), ite_neg' (by omega)]
    exact ⟨_, rfl⟩

/-! ## Identity price -/

theorem ceilDiv_mul_self (q k : Nat) (hk : 0 < k) : ceilDiv (q * k) k = q := by
  have ⟨h1, h2⟩ := ceil_bounds (q * k) k hk
  apply Nat.le_antisymm
  · rw [← Nat.succ_mul] at h2; exact lt_succ_mul (by rw [Nat.succ_mul] at h2 ⊢; omega)
  · exact Nat.le_of_mul_le_mul_right h1 hk

/-- At the identity price (`2^64`, six decimals, the USDC-as-collateral case) every `u64`
    amount is valued at exactly itself. -/
theorem quoteE6FloorWide_identity {a : Nat} (ha : a ≤ U64_MAX) :
    quoteE6FloorWide a Q64 6 = .ok a := by
  rw [quoteE6FloorWide_eval (s := 1000000) rfl (by unfold Q64; decide) ha
    (by unfold Q64 U128_MAX; decide)]
  congr 1
  rw [show Q64 * E6 = 1000000 * Q64 by unfold E6; exact Nat.mul_comm _ _]
  exact Nat.mul_div_cancel a (D_pos (d := 6) rfl)

/-- At the identity price, debiting and paying out convert every quote amount below
    `2^192 / 10^6` (in particular every `u64`) to exactly the same number of atoms: no
    rounding loss in either direction. -/
theorem atoms_identity {q : Nat} (hq : q * 1000000 < 2 ^ 192) :
    atomsDebitCeilWide q Q64 6 = .ok q ∧ atomsPayoutFloorWide q Q64 6 = .ok q := by
  have hp : 0 < Q64 := by unfold Q64; decide
  have hp' : Q64 ≤ U128_MAX := by unfold Q64 U128_MAX; decide
  have e : q * (1000000 * Q64) = q * (Q64 * E6) := by
    rw [show Q64 * E6 = 1000000 * Q64 by unfold E6; exact Nat.mul_comm _ _]
  rw [atomsDebitCeilWide_eval (s := 1000000) rfl hp hp' hq,
    atomsPayoutFloorWide_eval (s := 1000000) rfl hp hp' hq, e,
    ceilDiv_mul_self _ _ (P_pos hp), Nat.mul_div_cancel _ (P_pos hp)]
  exact ⟨rfl, rfl⟩

/-! ## Validation order -/

/-- Invalid decimals are reported before anything else. -/
theorem conversions_invalid_decimals {d : Nat} {x p : Nat} (hd : ¬ (6 ≤ d ∧ d ≤ 9)) :
    quoteE6FloorWide x p d = .error .invalidDecimals ∧
    atomsDebitCeilWide x p d = .error .invalidDecimals ∧
    atomsPayoutFloorWide x p d = .error .invalidDecimals := by
  have hs : collateralScale d = .error .invalidDecimals := by
    unfold collateralScale
    split <;> first | rfl | omega
  refine ⟨?_, ?_, ?_⟩
  · unfold quoteE6FloorWide; rw [hs]; rfl
  · unfold atomsDebitCeilWide atomRatioWide; rw [hs]; rfl
  · unfold atomsPayoutFloorWide atomRatioWide; rw [hs]; rfl

/-- With valid decimals, a zero price is reported next, before any arithmetic. -/
theorem conversions_zero_price {d s x : Nat} (hs : collateralScale d = .ok s) :
    quoteE6FloorWide x 0 d = .error .zeroPrice ∧
    atomsDebitCeilWide x 0 d = .error .zeroPrice ∧
    atomsPayoutFloorWide x 0 d = .error .zeroPrice := by
  refine ⟨?_, ?_, ?_⟩
  · unfold quoteE6FloorWide; rw [hs]; rfl
  · unfold atomsDebitCeilWide atomRatioWide; rw [hs]; rfl
  · unfold atomsPayoutFloorWide atomRatioWide; rw [hs]; rfl

/-- `checked_price_bounds` accepts exactly the nonzero, non-inverted bands. -/
theorem checkedPriceBounds_ok_iff {lo hi : Nat} {b : PriceBoundsQ64} :
    checkedPriceBounds lo hi = .ok b ↔ 0 < lo ∧ lo ≤ hi ∧ b = ⟨lo, hi⟩ := by
  unfold checkedPriceBounds
  split
  · constructor
    · intro h; cases h
    · intro ⟨_, _, _⟩; omega
  · split
    · constructor
      · intro h; cases h
      · intro ⟨_, _, _⟩; omega
    · constructor
      · intro h; cases h; exact ⟨by omega, by omega, rfl⟩
      · intro ⟨_, _, h⟩; rw [h]

/-- `cap_quote_wide` with a `u64` cap is the minimum of the value and the cap: reading only
    the low limb below the cap never truncates a value. -/
theorem capQuoteWide_eq_min {v cap : Nat} (hcap : cap ≤ U64_MAX) :
    capQuoteWide v cap = min v cap := by
  unfold capQuoteWide
  split
  · omega
  · have : v < 2 ^ 64 := by unfold U64_MAX at hcap; omega
    rw [Nat.mod_eq_of_lt this]; omega

end ColadaEngine
