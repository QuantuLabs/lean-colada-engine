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

end ColadaEngine
