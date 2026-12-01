/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.ConvertWideM

/-!
# Closed forms of the wide conversions of `Spec/ConvertM.lean`

Closed forms of the wide conversions of `Spec/ConvertM.lean` (`quote_e6_floor_wide`,
`atom_ratio_wide`, `atoms_debit_ceil_wide`, `atoms_payout_floor_wide`, `credited_quote_e6_wide`,
`cap_quote_wide`) on the argument ranges of the Rust (`u64` atoms and quotes, `u128` prices, wide
quotes below `2^256`), at the program candidate d8a4d29f: each value is the exact quotient,
rounded down for a quote value and a payout, rounded up for a debit; each refusal is named with
its condition. Proven on the specifications, without extracted code.

Rust source: `convert.rs` under `programs/engine/src` at commit d8a4d29f, as `Spec.ConvertWideM`
gives it.

Proven on the specification only; `Headline.AccountingMod` and `Headline.ConvertWide` state them on
the extracted functions.
-/

@[expose] public section

namespace RealSpec.ConvertWide
open ColadaEngineM ColadaEngineM.Convert

/-! ### Closed forms on the argument ranges of the Rust -/

/-- The scale is positive and below `2^30`. -/
theorem scale_bounds {d s : Nat} (h : collateralScale d = .ok s) : 0 < s ∧ s < 2 ^ 30 := by
  unfold collateralScale at h
  split at h <;> cases h <;> decide

/-- The scale is refused exactly outside 6 to 9 decimals. -/
theorem scale_cases (d : Nat) :
    (collateralScale d = .error .invalidDecimals ∧ (d < 6 ∨ 9 < d)) ∨
      (∃ s, collateralScale d = .ok s ∧ 6 ≤ d ∧ d ≤ 9) := by
  by_cases h6 : d = 6
  · subst h6; exact .inr ⟨_, rfl, by omega, by omega⟩
  by_cases h7 : d = 7
  · subst h7; exact .inr ⟨_, rfl, by omega, by omega⟩
  by_cases h8 : d = 8
  · subst h8; exact .inr ⟨_, rfl, by omega, by omega⟩
  by_cases h9 : d = 9
  · subst h9; exact .inr ⟨_, rfl, by omega, by omega⟩
  refine .inl ⟨?_, by omega⟩
  unfold collateralScale
  split <;> simp_all

/-- A debit is the exact amount rounded up: `v` is the least number of atoms whose value at
    `price` covers `quote` (`v · price · 10^6 ≥ quote · scale · 2^64`, and one atom less does not).
    -/
theorem ceilDiv_spec {n d : Nat} (hd : 0 < d) :
    n ≤ ceilDiv n d * d ∧ ceilDiv n d * d < n + d := by
  unfold ceilDiv
  constructor
  · have := Nat.div_add_mod (n + d - 1) d
    have := Nat.mod_lt (n + d - 1) hd
    rw [Nat.mul_comm]; omega
  · have := Nat.div_add_mod (n + d - 1) d
    rw [Nat.mul_comm]; omega

/-- A payout or a quote value is the exact amount rounded down. -/
theorem floor_spec {n d : Nat} (hd : 0 < d) : n / d * d ≤ n ∧ n < (n / d + 1) * d := by
  constructor
  · exact Nat.div_mul_le_self n d
  · have := Nat.div_add_mod n d
    have := Nat.mod_lt n hd
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / d) d]; omega

/-- `cap_quote_wide` with a `u64` cap is the smaller of the value and the cap. -/
theorem capQuoteWide_min {v cap : Nat} (hc : cap ≤ U64_MAX) : capQuoteWide v cap = min v cap := by
  unfold capQuoteWide
  unfold U64_MAX at hc
  split
  · omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem u64_mul_u128 {a b : Nat} (ha : a ≤ U64_MAX) (hb : b ≤ U128_MAX) : a * b < 2 ^ 192 := by
  have h := Nat.mul_le_mul ha hb
  have e : U64_MAX * U128_MAX < 2 ^ 192 := by unfold U64_MAX U128_MAX; omega
  omega

theorem lt192_e6 {x : Nat} (h : x < 2 ^ 192) : x * E6 ≤ U256_MAX := by
  have h1 : x * E6 ≤ (2 ^ 192 - 1) * E6 := Nat.mul_le_mul_right _ (by omega)
  have e : (2 ^ 192 - 1) * E6 ≤ U256_MAX := by unfold E6 U256_MAX; omega
  omega

theorem le256_of_lt192 {x : Nat} (h : x < 2 ^ 192) : x ≤ U256_MAX := by
  unfold U256_MAX; omega

theorem u128_e6 {p : Nat} (hp : p ≤ U128_MAX) : p * E6 ≤ U256_MAX := by
  have h1 : p * E6 ≤ U128_MAX * E6 := Nat.mul_le_mul_right _ hp
  have e : U128_MAX * E6 ≤ U256_MAX := by unfold U128_MAX E6 U256_MAX; omega
  omega

theorem e6_pos : 0 < E6 := by unfold E6; omega
theorem q64_pos : 0 < Q64 := by unfold Q64; omega

/-! ### One step of each check -/

theorem checkU256_ok {x : Nat} (h : x ≤ U256_MAX) : checkU256 x = .ok x := by
  unfold checkU256; exact ite_eq_left h
theorem divFloor_ok {n d : Nat} (h : d ≠ 0) : divFloor n d = .ok (n / d) := by
  unfold divFloor; exact ite_eq_right h

theorem checkU256_err {x : Nat} (h : ¬ x ≤ U256_MAX) : checkU256 x = .error .u256Overflow := by
  unfold checkU256; exact ite_eq_right h
theorem shl64_ok {x : Nat} (h : x < 2 ^ 192) : shl64 x = .ok (x * Q64) := by
  unfold shl64; exact ite_eq_left h
theorem shl64_err {x : Nat} (h : ¬ x < 2 ^ 192) : shl64 x = .error .u256Overflow := by
  unfold shl64; exact ite_eq_right h
theorem divCeil_ok {n d : Nat} (h : d ≠ 0) : divCeil n d = .ok (ceilDiv n d) := by
  unfold divCeil; exact ite_eq_right h
theorem tryU64_ok {x : Nat} (h : x ≤ U64_MAX) : tryU64 x = .ok x := by
  unfold tryU64; exact ite_eq_left h
theorem tryU64_err {x : Nat} (h : ¬ x ≤ U64_MAX) : tryU64 x = .error .invalidNarrowing := by
  unfold tryU64; exact ite_eq_right h

/-! ### The monad steps -/

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f : Except ε β) = f a := rfl
theorem err_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f : Except ε β) = .error e := rfl
theorem ok_bind' {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a : Except ε α).bind f = f a := rfl
theorem err_bind' {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e : Except ε α).bind f = .error e := rfl
theorem throw_eq {ε α : Type} (e : ε) : (throw e : Except ε α) = .error e := rfl
theorem pure_eq {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl
theorem env_ok (x : Nat) : overflowToEnvelope (.ok x) = .ok x := rfl
theorem env_over : overflowToEnvelope (.error .u256Overflow) = .error .outOfEnvelope := rfl

/-! ### `quote_e6_floor_wide` (convert.rs:106) -/

/-- Refused with the decimals error when the decimals are refused. -/
theorem quoteE6FloorWide_dec {atoms price d : Nat} {e : MathError}
    (hs : collateralScale d = .error e) : quoteE6FloorWide atoms price d = .error e := by
  rw [quoteE6FloorWide, hs, err_bind]

/-- Refused with `ZeroPrice` for a zero price. -/
theorem quoteE6FloorWide_zero {atoms d s : Nat} (hs : collateralScale d = .ok s) :
    quoteE6FloorWide atoms 0 d = .error .zeroPrice := by
  simp only [quoteE6FloorWide, hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    ite_true]

/-- For `u64` atoms and a nonzero `u128` price: the quote value of the atoms rounded down,
    `⌊atoms · price · 10^6 / (scale · 2^64)⌋`, never refused. -/
theorem quoteE6FloorWide_ok {atoms price d s : Nat} (ha : atoms ≤ U64_MAX)
    (hp : price ≤ U128_MAX) (hs : collateralScale d = .ok s) (hz : price ≠ 0) :
    quoteE6FloorWide atoms price d = .ok (atoms * price * E6 / (s * Q64)) := by
  obtain ⟨h0, h1⟩ := scale_bounds hs
  have m0 : atoms * price < 2 ^ 192 := u64_mul_u128 ha hp
  have e1 : checkU256 (atoms * price) = .ok (atoms * price) := checkU256_ok (le256_of_lt192 m0)
  have e2 : checkU256 (atoms * price * E6) = .ok (atoms * price * E6) :=
    checkU256_ok (lt192_e6 m0)
  have s192 : s < 2 ^ 192 := Nat.lt_trans h1 (Nat.pow_lt_pow_right (by decide) (by decide))
  have e3 : shl64 s = .ok (s * Q64) := shl64_ok s192
  have d0 : s * Q64 ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt h0) (Nat.ne_of_gt q64_pos)
  have e4 : divFloor (atoms * price * E6) (s * Q64) = .ok (atoms * price * E6 / (s * Q64)) :=
    divFloor_ok d0
  rw [quoteE6FloorWide, hs, ok_bind]
  dsimp only
  rw [ite_eq_right hz, e1, ok_bind, e2, ok_bind, e3, ok_bind, e4]

/-! ### `atom_ratio_wide` (convert.rs:122) -/

theorem atomRatioWide_dec {q p d : Nat} {e : MathError} (hs : collateralScale d = .error e) :
    atomRatioWide q p d = .error e := by
  rw [atomRatioWide, hs, err_bind]

theorem atomRatioWide_zero {q d s : Nat} (hs : collateralScale d = .ok s) :
    atomRatioWide q 0 d = .error .zeroPrice := by
  simp only [atomRatioWide, hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw,
    ite_true]

/-- Below the envelope (`quote · scale < 2^192`): the pair `(quote · scale · 2^64, price · 10^6)`.
    -/
theorem atomRatioWide_ok {q p d s : Nat} (hp : p ≤ U128_MAX) (hs : collateralScale d = .ok s)
    (hz : p ≠ 0) (hq : q * s < 2 ^ 192) :
    atomRatioWide q p d = .ok (q * s * Q64, p * E6) := by
  have e1 : checkU256 (q * s) = .ok (q * s) := checkU256_ok (le256_of_lt192 hq)
  have e2 : shl64 (q * s) = .ok (q * s * Q64) := shl64_ok hq
  have e3 : checkU256 (p * E6) = .ok (p * E6) := checkU256_ok (u128_e6 hp)
  rw [atomRatioWide, hs, ok_bind]
  dsimp only
  rw [ite_eq_right hz, e1, ok_bind', e2, env_ok, ok_bind, e3, ok_bind, pure_eq]

/-- From `quote · scale ≥ 2^192` on: refused with `OutOfEnvelope`. -/
theorem atomRatioWide_env {q p d s : Nat} (hs : collateralScale d = .ok s) (hz : p ≠ 0)
    (hq : ¬ q * s < 2 ^ 192) : atomRatioWide q p d = .error .outOfEnvelope := by
  have hb : (checkU256 (q * s)).bind shl64 = .error .u256Overflow := by
    by_cases h : q * s ≤ U256_MAX
    · rw [checkU256_ok h, ok_bind', shl64_err hq]
    · rw [checkU256_err h, err_bind']
  rw [atomRatioWide, hs, ok_bind]
  dsimp only
  rw [ite_eq_right hz, hb, env_over, err_bind]

/-! ### `atoms_debit_ceil_wide` (convert.rs:142), `atoms_payout_floor_wide` (convert.rs:151) -/

theorem atomsDebitCeilWide_err {q p d : Nat} {e : MathError} (h : atomRatioWide q p d = .error e) :
    atomsDebitCeilWide q p d = .error e := by
  rw [atomsDebitCeilWide, h, err_bind]

/-- The debit in atoms of a quote amount, rounded up: `⌈quote · scale · 2^64 / (price · 10^6)⌉`. -/
theorem atomsDebitCeilWide_ok {q p d s : Nat} (hp : p ≤ U128_MAX)
    (hs : collateralScale d = .ok s) (hz : p ≠ 0) (hq : q * s < 2 ^ 192) :
    atomsDebitCeilWide q p d = .ok (ceilDiv (q * s * Q64) (p * E6)) := by
  have e : divCeil (q * s * Q64) (p * E6) = .ok (ceilDiv (q * s * Q64) (p * E6)) :=
    divCeil_ok (Nat.mul_ne_zero hz (Nat.ne_of_gt e6_pos))
  rw [atomsDebitCeilWide, atomRatioWide_ok hp hs hz hq, ok_bind]
  exact e

theorem atomsPayoutFloorWide_err {q p d : Nat} {e : MathError}
    (h : atomRatioWide q p d = .error e) : atomsPayoutFloorWide q p d = .error e := by
  rw [atomsPayoutFloorWide, h, err_bind]

/-- The payout in atoms of a quote amount, rounded down: `⌊quote · scale · 2^64 / (price · 10^6)⌋`.
    -/
theorem atomsPayoutFloorWide_ok {q p d s : Nat} (hp : p ≤ U128_MAX)
    (hs : collateralScale d = .ok s) (hz : p ≠ 0) (hq : q * s < 2 ^ 192) :
    atomsPayoutFloorWide q p d = .ok (q * s * Q64 / (p * E6)) := by
  have e : divFloor (q * s * Q64) (p * E6) = .ok (q * s * Q64 / (p * E6)) :=
    divFloor_ok (Nat.mul_ne_zero hz (Nat.ne_of_gt e6_pos))
  rw [atomsPayoutFloorWide, atomRatioWide_ok hp hs hz hq, ok_bind]
  exact e

/-! ### `credited_quote_e6_wide` (convert.rs:160) -/

theorem creditedQuoteE6Wide_err {atoms p d : Nat} {e : MathError}
    (h : quoteE6FloorWide atoms p d = .error e) : creditedQuoteE6Wide atoms p d = .error e := by
  rw [creditedQuoteE6Wide, h, err_bind]

/-- For `u64` atoms and a nonzero `u128` low price: the quote value rounded down, then credited at
    `5000 / 10000`, rounded down; never refused. -/
theorem creditedQuoteE6Wide_ok {atoms p d s : Nat} (ha : atoms ≤ U64_MAX) (hp : p ≤ U128_MAX)
    (hs : collateralScale d = .ok s) (hz : p ≠ 0) :
    creditedQuoteE6Wide atoms p d = .ok (atoms * p * E6 / (s * Q64) * CF_BPS / BPS) := by
  have m0 := u64_mul_u128 ha hp
  have h1 : atoms * p * E6 / (s * Q64) ≤ atoms * p * E6 := Nat.div_le_self _ _
  have h2 : atoms * p * E6 ≤ (2 ^ 192 - 1) * E6 := Nat.mul_le_mul_right _ (by omega)
  have h3 : (2 ^ 192 - 1) * E6 * CF_BPS ≤ U256_MAX := by unfold E6 CF_BPS U256_MAX; omega
  have hr : atoms * p * E6 / (s * Q64) * CF_BPS ≤ U256_MAX :=
    Nat.le_trans (Nat.mul_le_mul_right CF_BPS (Nat.le_trans h1 h2)) h3
  have e1 := checkU256_ok hr
  have e2 : divFloor (atoms * p * E6 / (s * Q64) * CF_BPS) BPS =
      .ok (atoms * p * E6 / (s * Q64) * CF_BPS / BPS) := divFloor_ok (by unfold BPS; omega)
  rw [creditedQuoteE6Wide, quoteE6FloorWide_ok ha hp hs hz, ok_bind, e1, ok_bind, e2]

/-! ### `open_pre_haircut_requirement` (convert.rs:183) -/

/-- The quote requirement before the haircut: `⌈im · 10000 / 5000⌉`. -/
def openRequired (im : Nat) : Nat := ceilDiv (im * BPS) CF_BPS

/-- The atoms that cover it at the low price, rounded up. -/
def openAtoms (im s pLo : Nat) : Nat := ceilDiv (openRequired im * s * Q64) (pLo * E6)

theorem openRequired_le (im : Nat) : openRequired im ≤ im * BPS := by
  unfold openRequired ceilDiv CF_BPS
  omega

theorem openPre_dec {im free d : Nat} {prices : PriceBoundsQ64} {e : MathError}
    (hs : collateralScale d = .error e) : openPreHaircutRequirement im prices d free =
        .error e := by
  rw [openPreHaircutRequirement, hs, err_bind]

/-- For a `u64` margin and a nonzero `u128` low price: the atoms are refused with
    `InvalidNarrowing` above `u64`, then with `InsufficientFreeAtoms` above the free atoms;
    otherwise the requirement and its atoms. -/
theorem openPre_eq {im free d s : Nat} {prices : PriceBoundsQ64} (hi : im ≤ U64_MAX)
    (hp : prices.pLo ≤ U128_MAX) (hz : prices.pLo ≠ 0) (hs : collateralScale d = .ok s) :
    openPreHaircutRequirement im prices d free =
      if U64_MAX < openAtoms im s prices.pLo then .error .invalidNarrowing
      else if free < openAtoms im s prices.pLo then .error .insufficientFreeAtoms
      else .ok ⟨openRequired im, openAtoms im s prices.pLo⟩ := by
  obtain ⟨-, h1⟩ := scale_bounds hs
  have hR := openRequired_le im
  have hb : im * BPS ≤ U64_MAX * BPS := Nat.mul_le_mul_right _ hi
  have hq : openRequired im * s < 2 ^ 192 := by
    have h2 : openRequired im * s ≤ U64_MAX * BPS * 2 ^ 30 :=
      Nat.mul_le_mul (Nat.le_trans hR hb) (Nat.le_of_lt h1)
    have h3 : U64_MAX * BPS * 2 ^ 30 < 2 ^ 192 := by unfold U64_MAX BPS; omega
    omega
  have e1 : checkU256 (im * BPS) = .ok (im * BPS) :=
    checkU256_ok (Nat.le_trans hb (by unfold U64_MAX BPS U256_MAX; omega))
  have e2 : divCeil (im * BPS) CF_BPS = .ok (openRequired im) := divCeil_ok
      (by unfold CF_BPS; omega)
  have e3 := atomsDebitCeilWide_ok hp hs hz hq
  rw [openPreHaircutRequirement, hs, ok_bind, e1, ok_bind, e2, ok_bind, e3, ok_bind]
  by_cases hw : U64_MAX < openAtoms im s prices.pLo
  · rw [tryU64_err (by unfold openAtoms at hw; omega), err_bind, ite_eq_left hw]
  · rw [tryU64_ok (by unfold openAtoms at hw; omega), ok_bind, ite_eq_right hw]
    dsimp only
    by_cases hf : free < openAtoms im s prices.pLo
    · rw [ite_eq_left (show ceilDiv (openRequired im * s * Q64) (prices.pLo * E6) > free from hf),
        throw_eq, err_bind, ite_eq_left hf]
    · rw [ite_eq_right (show ¬ ceilDiv (openRequired im * s * Q64)
          (prices.pLo * E6) > free from hf),
        pure_eq, ite_eq_right hf]
      rfl

/-! ### `final_debit_partition` (convert.rs:208) -/

theorem loss_scale {loss s d : Nat} (hl : loss ≤ U64_MAX) (hs : collateralScale d = .ok s) :
    loss * s < 2 ^ 192 := by
  have h1 := (scale_bounds hs).2
  have h2 : loss * s ≤ U64_MAX * 2 ^ 30 := Nat.mul_le_mul hl (Nat.le_of_lt h1)
  have h3 : U64_MAX * 2 ^ 30 < 2 ^ 192 := by unfold U64_MAX; omega
  omega

theorem finalDebit_dec {loss eligible d : Nat} {prices : PriceBoundsQ64} {e : MathError}
    (hs : collateralScale d = .error e) : finalDebitPartition loss prices d eligible =
        .error e := by
  rw [finalDebitPartition, hs, err_bind]

/-- When the debit rounded up fits in the eligible atoms: it is debited and the loss is covered in
    full. -/
theorem finalDebit_full {loss eligible d s : Nat} {prices : PriceBoundsQ64} (hl : loss ≤ U64_MAX)
    (he : eligible ≤ U64_MAX) (hp : prices.pLo ≤ U128_MAX) (hz : prices.pLo ≠ 0)
    (hs : collateralScale d = .ok s)
    (h : ceilDiv (loss * s * Q64) (prices.pLo * E6) ≤ eligible) :
    finalDebitPartition loss prices d eligible =
      .ok ⟨ceilDiv (loss * s * Q64) (prices.pLo * E6), ceilDiv (loss * s * Q64) (prices.pLo * E6),
        loss, 0⟩ := by
  have e1 := atomsDebitCeilWide_ok hp hs hz (loss_scale hl hs)
  have hd : decide (ceilDiv (loss * s * Q64) (prices.pLo * E6) ≤ eligible) = true :=
    decide_eq_true h
  rw [finalDebitPartition, hs, ok_bind, e1, ok_bind]
  dsimp only
  rw [ite_eq_left hd, tryU64_ok (Nat.le_trans h he), ok_bind, ite_eq_left hd, pure_eq, ok_bind,
    ite_eq_right (Nat.lt_irrefl loss), pure_eq, Nat.sub_self]

/-- When it does not fit: all the eligible atoms are debited; they cover their quote value at the
    low price rounded down, at most the loss; the rest of the loss is uncovered. -/
theorem finalDebit_partial {loss eligible d s : Nat} {prices : PriceBoundsQ64} (hl : loss ≤ U64_MAX)
    (he : eligible ≤ U64_MAX) (hp : prices.pLo ≤ U128_MAX) (hz : prices.pLo ≠ 0)
    (hs : collateralScale d = .ok s)
    (h : eligible < ceilDiv (loss * s * Q64) (prices.pLo * E6)) :
    finalDebitPartition loss prices d eligible =
      .ok ⟨ceilDiv (loss * s * Q64) (prices.pLo * E6), eligible,
        min (eligible * prices.pLo * E6 / (s * Q64)) loss,
        loss - min (eligible * prices.pLo * E6 / (s * Q64)) loss⟩ := by
  have e1 := atomsDebitCeilWide_ok hp hs hz (loss_scale hl hs)
  have hd : ¬ decide (ceilDiv (loss * s * Q64) (prices.pLo * E6) ≤ eligible) = true :=
    fun h' => absurd (of_decide_eq_true h') (by omega)
  rw [finalDebitPartition, hs, ok_bind, e1, ok_bind]
  dsimp only
  rw [ite_eq_right hd, pure_eq, ok_bind, ite_eq_right hd, quoteE6FloorWide_ok he hp hs hz, ok_bind,
    pure_eq, ok_bind, capQuoteWide_min hl,
    ite_eq_right (show ¬ loss < min (eligible * prices.pLo * E6 / (s * Q64))
        loss by omega), pure_eq]

/-! ### `compose_confidence_bps` (convert.rs:17) -/

theorem composeConfidence_inv {point lower upper : Nat}
    (h : point = 0 ∨ lower = 0 ∨ lower > point ∨ point > upper) :
    composeConfidence point lower upper = .error .invertedPriceBounds := by
  rw [composeConfidence]
  dsimp only
  rw [ite_eq_left h, throw_eq, err_bind]

/-- For `0 < lower ≤ point ≤ upper` below `2^128`: the half-width in bps of `point`, rounded up,
    when it fits in 16 bits; `OutOfEnvelope` otherwise. -/
theorem composeConfidence_ok {point lower upper : Nat} (hu : upper ≤ U128_MAX)
    (h0 : 0 < lower) (h1 : lower ≤ point) (h2 : point ≤ upper) :
    composeConfidence point lower upper =
      if 65535 < ceilDiv (max (point - lower) (upper - point) * BPS) point then
        .error .outOfEnvelope
      else .ok (ceilDiv (max (point - lower) (upper - point) * BPS) point) := by
  have hn : ¬ (point = 0 ∨ lower = 0 ∨ lower > point ∨ point > upper) := by omega
  have hm : max (point - lower) (upper - point) ≤ U128_MAX := by omega
  have hb : max (point - lower) (upper - point) * BPS ≤ U256_MAX :=
    Nat.le_trans (Nat.mul_le_mul_right _ hm) (by unfold U128_MAX BPS U256_MAX; omega)
  have e1 := checkU256_ok hb
  have e2 : divCeil (max (point - lower) (upper - point) * BPS) point =
      .ok (ceilDiv (max (point - lower) (upper - point) * BPS) point) := divCeil_ok (by omega)
  rw [composeConfidence]
  dsimp only
  rw [ite_eq_right hn, e1, ok_bind, e2, ok_bind]
  by_cases h3 : 65535 < ceilDiv (max (point - lower) (upper - point) * BPS) point
  · by_cases h4 : U64_MAX < ceilDiv (max (point - lower) (upper - point) * BPS) point
    · rw [ite_eq_left h4, throw_eq, err_bind, ite_eq_left h3]
    · rw [ite_eq_right h4, ite_eq_left h3, throw_eq, err_bind, ite_eq_left h3]
  · have h4 : ¬ U64_MAX < ceilDiv (max (point - lower) (upper - point) * BPS) point := by
      unfold U64_MAX; omega
    rw [ite_eq_right h4, ite_eq_right h3, pure_eq, ite_eq_right h3]

end RealSpec.ConvertWide
