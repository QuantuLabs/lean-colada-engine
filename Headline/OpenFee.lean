/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.OpenFee

/-!
# Headline theorems on the extracted Open fee of `accounting/position.rs`

Headline theorems on the extracted Open fee of `accounting/position.rs`, from
`Interface.OpenFee` and the specification of `Spec/OpenFee.lean`. For `candidate_open_pool_fee`:
the charge, the debit and the protocol and creator atoms in integers, with their rounding (the
debit rounded up at the low price bound, the two shares rounded down at the high bound); where
the debited atoms go, none created or lost; the charge of a zero rate and of a zero charge; its
first refusals in the order of the Rust. For its two callers: the atoms of the trader moved by
the allocation and by the fee, none created or lost; their refusals before the fee, in the order
of the Rust; after the Open allocation, the answer is the fee's. For the three: with a protocol
share and a creator share of at most 10,000 bps together, no refusal with `Underflow`.

The theorems take the `Refines` statements of `Interface.OpenFee` as hypotheses; the extracted code
and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OpenFee
open Interface.OpenFee RealSpec.OpenAllocation Spec.OpenFee

/-! ### Integer facts -/

/-- A quotient rounded up is the least multiple of `d` that covers `x`. -/
theorem ceilDiv_bounds (x d : Nat) (hd : 0 < d) :
    x ≤ ColadaEngineM.ceilDiv x d * d ∧ ColadaEngineM.ceilDiv x d * d < x + d := by
  unfold ColadaEngineM.ceilDiv
  have h1 := Nat.div_add_mod (x + d - 1) d
  have h2 := Nat.mod_lt (x + d - 1) hd
  rw [Nat.mul_comm] at h1
  constructor <;> omega

/-- A quotient rounded down is the largest multiple of `d` that does not exceed `x`. -/
theorem floor_bounds (x d : Nat) (hd : 0 < d) : x / d * d ≤ x ∧ x < (x / d + 1) * d := by
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.mod_lt x hd
  rw [Nat.mul_comm] at h1
  rw [Nat.add_mul, Nat.one_mul]
  constructor <;> omega

/-- The collateral scale of 6 to 9 decimals is `10^dec`. -/
theorem scale_val {d : Nat} (hd : 6 ≤ d ∧ d ≤ 9) :
    ColadaEngineM.collateralScale d = .ok (10 ^ d) := by
  rcases (by omega : d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9) with e | e | e | e <;> subst e <;> rfl

/-- Outside 6 to 9 decimals there is no collateral scale. -/
theorem scale_err {d : Nat} (hd : d < 6 ∨ 9 < d) :
    ColadaEngineM.collateralScale d = .error .invalidDecimals := by
  unfold ColadaEngineM.collateralScale
  split <;> first | rfl | omega

theorem scale_ok {d s : Nat} (h : ColadaEngineM.collateralScale d = .ok s) :
    6 ≤ d ∧ d ≤ 9 ∧ s = 10 ^ d := by
  by_cases hd : 6 ≤ d ∧ d ≤ 9
  · rw [scale_val hd] at h
    exact ⟨hd.1, hd.2, (Except.ok.inj h).symm⟩
  · rw [scale_err (by omega)] at h
    cases h

theorem debit_zero {p s : Nat} (hp : 0 < p) : debitAtoms 0 p s = 0 := by
  unfold debitAtoms ColadaEngineM.ceilDiv
  simp only [Nat.zero_mul, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

theorem payout_zero {p s : Nat} : payoutAtoms 0 p s = 0 := by
  unfold payoutAtoms
  simp only [Nat.zero_mul, Nat.zero_div]

theorem part_zero (b : Nat) : part 0 b = 0 := by
  unfold part
  simp only [Nat.zero_mul, Nat.zero_div]

/-! ### The specification -/

/-- A bucket after a debit of `d` atoms. -/
def debited (t : Bucket) (d : Nat) : Bucket := { t with free := t.free - d }

/-- A margin after a debit of `d` atoms of which `pa` go to the protocol and `ca` to the creator:
    both go to the payable claims, the rest of the debit to the backing. -/
def credited (g : Margin) (d pa ca : Nat) : Margin :=
  { g with backing := g.backing + (d - pa - ca), claims := g.claims + pa + ca }

theorem debited_zero (t : Bucket) : debited t 0 = t := rfl

theorem credited_zero (g : Margin) : credited g 0 0 0 = g := rfl

set_option linter.deprecated false in
/-- A successful Open fee, on the specification: the price bounds are valid, the creator share is
    at most 2,500 bps and the decimals are 6 to 9; the charge is the trader fee plus the pool cost
    and fits `u64`; the debit, the protocol atoms and the creator atoms are their closed forms at
    the scale `10^dec`; the protocol and creator atoms are at most the debit, which is at most the
    bucket's free atoms; the debit leaves the bucket's free atoms, the protocol and creator atoms
    go to the payable claims and the rest of the debit to the backing; every other field is kept.
    This holds for a zero charge too, where the four amounts are 0. -/
theorem poolFee_ok {g : Margin} {t : Bucket} {cs n c tf ps plo phi dec : Nat} {g' : Margin}
    {t' : Bucket} {k : Charge} (h : poolFee g t cs n c tf ps plo phi dec = .ok (g', t', k)) :
    0 < plo ∧ plo ≤ phi ∧ cs ≤ 2500 ∧ 6 ≤ dec ∧ dec ≤ 9 ∧
      k.quote = traderFee n tf + c ∧ k.quote ≤ U64_MAX ∧
      k.debit = debitAtoms k.quote plo (10 ^ dec) ∧
      k.protocol = payoutAtoms (part (traderFee n tf) ps) phi (10 ^ dec) ∧
      k.creator = payoutAtoms (part (traderFee n tf) cs) phi (10 ^ dec) ∧
      k.protocol + k.creator ≤ k.debit ∧ k.debit ≤ t.free ∧
      t' = { t with free := t.free - k.debit } ∧
      g' = { g with
        backing := g.backing + (k.debit - k.protocol - k.creator),
        claims := g.claims + k.protocol + k.creator } := by
  unfold poolFee at h
  by_cases h1 : plo = 0 ∨ phi = 0 ∨ phi < plo
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1] at h
  by_cases h2 : 2500 < cs
  · rw [if_pos h2] at h; cases h
  rw [if_neg h2] at h
  by_cases h3 : U64_MAX < traderFee n tf + c
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h
  by_cases h4 : traderFee n tf + c = 0 ∧ 6 ≤ dec ∧ dec ≤ 9
  · rw [if_pos h4] at h
    cases hf : freeAtoms g with
    | error e => rw [hf] at h; cases h
    | ok f =>
      rw [hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hz : traderFee n tf = 0 := by omega
      refine ⟨by omega, by omega, by omega, h4.2.1, h4.2.2, h4.1.symm, Nat.zero_le _,
        (debit_zero (by omega)).symm, ?_, ?_, by simp, by simp, ?_, ?_⟩
      · rw [hz, part_zero, payout_zero]
      · rw [hz, part_zero, payout_zero]
      · exact (debited_zero t).symm
      · exact (credited_zero g).symm
  rw [if_neg h4] at h
  cases hs : ColadaEngineM.collateralScale dec with
  | error e => rw [hs] at h; cases h
  | ok s =>
    rw [hs] at h
    simp only at h
    obtain ⟨s6, s9, rfl⟩ := scale_ok hs
    generalize hd : debitAtoms (traderFee n tf + c) plo (10 ^ dec) = d at h
    generalize hp : payoutAtoms (part (traderFee n tf) ps) phi (10 ^ dec) = pa at h
    generalize hc : payoutAtoms (part (traderFee n tf) cs) phi (10 ^ dec) = ca at h
    by_cases c1 : U64_MAX < d
    · rw [if_pos c1] at h; cases h
    rw [if_neg c1] at h
    by_cases c2 : U64_MAX < pa
    · rw [if_pos c2] at h; cases h
    rw [if_neg c2] at h
    by_cases c3 : U64_MAX < ca
    · rw [if_pos c3] at h; cases h
    rw [if_neg c3] at h
    by_cases c4 : d < pa + ca
    · rw [if_pos c4] at h; cases h
    rw [if_neg c4] at h
    by_cases c5 : t.free < d
    · rw [if_pos c5] at h; cases h
    rw [if_neg c5] at h
    by_cases c6 : U64_MAX < g.backing + (d - pa - ca)
    · rw [if_pos c6] at h; cases h
    rw [if_neg c6] at h
    by_cases c7 : U64_MAX < g.claims + pa + ca
    · rw [if_pos c7] at h; cases h
    rw [if_neg c7] at h
    cases hf : freeAtoms
        { g with backing := g.backing + (d - pa - ca), claims := g.claims + pa + ca } with
    | error e => rw [hf] at h; cases h
    | ok f =>
      rw [hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by omega, by omega, by omega, s6, s9, rfl, Nat.not_lt.mp h3, hd.symm, rfl, rfl,
        Nat.not_lt.mp c4, Nat.not_lt.mp c5, rfl, rfl⟩

set_option linter.deprecated false in
/-- A successful Increase with fee, on the specification: the margin and the bucket name the same
    market, the position's shape is accepted, the market is `Active` without bad debt, the bucket
    has exactly one open unsettled position whose allocated atoms are the position's, `a` is at
    least 1 and at most the bucket's and the market's free atoms; and the answer is the fee on the
    margin with `a` more allocated user atoms and the next revision and the bucket with `a` fewer
    free atoms, `a` more allocated atoms and the next revision. -/
theorem increaseWithFee_ok {g : Margin} {t : Bucket} {same : Bool} {shp : Except Nat Unit}
    {pa cs vault a n c tf ps plo phi dec : Nat} {g' : Margin} {t' : Bucket} {k : Charge}
    (h : increaseWithFee g t same shp pa cs vault a n c tf ps plo phi dec = .ok (g', t', k)) :
    same = true ∧ shp = .ok () ∧ (∃ f, marketFree g vault = .ok f ∧ a ≤ f) ∧ g.active = true ∧
      t.count = 1 ∧ t.allocated = pa ∧ 0 < a ∧ a ≤ t.free ∧ g.badDebt = 0 ∧
      poolFee { g with alloc := g.alloc + a, rev := g.rev + 1 }
        { t with free := t.free - a, allocated := t.allocated + a, rev := t.rev + 1 }
        cs n c tf ps plo phi dec = .ok (g', t', k) := by
  unfold increaseWithFee at h
  cases same
  · rw [if_pos rfl] at h; cases h
  rw [if_neg (by decide)] at h
  cases shp with
  | error e => cases h
  | ok u =>
    cases u
    simp only at h
    cases hf : marketFree g vault with
    | error e => rw [hf] at h; cases h
    | ok f =>
      rw [hf] at h
      simp only at h
      by_cases hA : g.active = false ∨ t.count ≠ 1 ∨ t.allocated ≠ pa ∨ a = 0 ∨ t.free < a ∨ f < a
      · rw [if_pos hA] at h; cases h
      rw [if_neg hA] at h
      by_cases hB : g.badDebt ≠ 0
      · rw [if_pos hB] at h; cases h
      rw [if_neg hB] at h
      by_cases o1 : U64_MAX < g.alloc + a
      · rw [if_pos o1] at h; cases h
      rw [if_neg o1] at h
      by_cases o2 : U64_MAX < t.allocated + a
      · rw [if_pos o2] at h; cases h
      rw [if_neg o2] at h
      by_cases o3 : U64_MAX < g.rev + 1
      · rw [if_pos o3] at h; cases h
      rw [if_neg o3] at h
      by_cases o4 : U64_MAX < t.rev + 1
      · rw [if_pos o4] at h; cases h
      rw [if_neg o4] at h
      have hA' : g.active = true := by
        cases e : g.active
        · exact absurd (Or.inl e) hA
        · rfl
      have e1 : t.count = 1 := Decidable.byContradiction fun e => hA (Or.inr (Or.inl e))
      have e2 : t.allocated = pa :=
        Decidable.byContradiction fun e => hA (Or.inr (Or.inr (Or.inl e)))
      have e3 : ¬ a = 0 := fun e => hA (Or.inr (Or.inr (Or.inr (Or.inl e))))
      have e4 : ¬ t.free < a := fun e => hA (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e)))))
      have e5 : ¬ f < a := fun e => hA (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr e)))))
      have e6 : g.badDebt = 0 := Decidable.byContradiction hB
      clear hA
      exact ⟨rfl, rfl, ⟨f, rfl, by omega⟩, hA', e1, e2, by omega, by omega, e6, h⟩

/-! ### `candidate_open_pool_fee` (accounting/position.rs:4) -/

variable {m : Model}

/-- What the Open fee charges, in integers: a candidate is returned only when `0 < p_lo ≤ p_hi`,
    the creator share is at most 2,500 bps and the decimals are 6 to 9; the charge in quote units
    is the trader fee `⌊notional · rate / 10^6⌋` plus the pool cost; the debit is
    `⌈charge · 10^dec · 2^64 / (p_lo · 10^6)⌉`; the protocol atoms are
    `⌊⌊trader fee · protocol share / 10^4⌋ · 10^dec · 2^64 / (p_hi · 10^6)⌋` and the creator atoms
    the same with the creator share. -/
theorem pool_fee_charge (h : Refines m) {a : m.A} {n c : Std.U64} {tf ps : Std.U16}
    {plo phi : Std.U128} {dec : Std.U8} {o : m.O}
    (hx : m.candidate_open_pool_fee a n c tf ps plo phi dec = ok (.Ok o)) :
    0 < plo.val ∧ plo.val ≤ phi.val ∧ (m.share (m.margin a)).val ≤ 2500 ∧ 6 ≤ dec.val ∧
      dec.val ≤ 9 ∧
      (m.quote o).val = n.val * tf.val / 1000000 + c.val ∧
      (m.debit o).val = ((m.quote o).val * 10 ^ dec.val * 2 ^ 64 + plo.val * 1000000 - 1) /
        (plo.val * 1000000) ∧
      (m.protocol o).val = n.val * tf.val / 1000000 * ps.val / 10000 * 10 ^ dec.val * 2 ^ 64 /
        (phi.val * 1000000) ∧
      (m.creator o).val = n.val * tf.val / 1000000 * (m.share (m.margin a)).val / 10000 *
        10 ^ dec.val * 2 ^ 64 / (phi.val * 1000000) := by
  have hs := (h.pool_fee a n c tf ps plo phi dec).ok_spec hx
  unfold Model.rdO at hs
  obtain ⟨p1, p2, p3, p4, p5, p6, -, p8, p9, p10, -⟩ := poolFee_ok hs
  exact ⟨p1, p2, p3, p4, p5, p6, p8, p9, p10⟩

/-- The rounding of the Open fee: the debit is the least number of atoms whose value at the low
    price bound covers the charge, and the protocol's and the creator's atoms are the largest
    numbers of atoms whose value at the high bound does not exceed their share of the trader fee
    (values in quote units × `10^dec · 2^64`, prices × `10^6`). -/
theorem pool_fee_rounding (h : Refines m) {a : m.A} {n c : Std.U64} {tf ps : Std.U16}
    {plo phi : Std.U128} {dec : Std.U8} {o : m.O}
    (hx : m.candidate_open_pool_fee a n c tf ps plo phi dec = ok (.Ok o)) :
    (m.quote o).val * 10 ^ dec.val * 2 ^ 64 ≤ (m.debit o).val * (plo.val * 1000000) ∧
      (m.debit o).val * (plo.val * 1000000) <
        (m.quote o).val * 10 ^ dec.val * 2 ^ 64 + plo.val * 1000000 ∧
      (m.protocol o).val * (phi.val * 1000000) ≤
        n.val * tf.val / 1000000 * ps.val / 10000 * 10 ^ dec.val * 2 ^ 64 ∧
      n.val * tf.val / 1000000 * ps.val / 10000 * 10 ^ dec.val * 2 ^ 64 <
        ((m.protocol o).val + 1) * (phi.val * 1000000) ∧
      (m.creator o).val * (phi.val * 1000000) ≤
        n.val * tf.val / 1000000 * (m.share (m.margin a)).val / 10000 * 10 ^ dec.val * 2 ^ 64 ∧
      n.val * tf.val / 1000000 * (m.share (m.margin a)).val / 10000 * 10 ^ dec.val * 2 ^ 64 <
        ((m.creator o).val + 1) * (phi.val * 1000000) := by
  obtain ⟨p1, p2, -, -, -, -, p7, p8, p9⟩ := pool_fee_charge h hx
  have hD : 0 < plo.val * 1000000 := Nat.mul_pos p1 (by decide)
  have hH : 0 < phi.val * 1000000 := Nat.mul_pos (Nat.lt_of_lt_of_le p1 p2) (by decide)
  obtain ⟨d1, d2⟩ := ceilDiv_bounds ((m.quote o).val * 10 ^ dec.val * 2 ^ 64) _ hD
  obtain ⟨e1, e2⟩ := floor_bounds
    (n.val * tf.val / 1000000 * ps.val / 10000 * 10 ^ dec.val * 2 ^ 64) _ hH
  obtain ⟨f1, f2⟩ := floor_bounds (n.val * tf.val / 1000000 * (m.share (m.margin a)).val / 10000 *
    10 ^ dec.val * 2 ^ 64) _ hH
  rw [p7, p8, p9]
  exact ⟨d1, d2, e1, e2, f1, f2⟩

/-- Where the debited atoms go, none created or lost: the bucket's free atoms pay the debit; the
    protocol and creator atoms, at most the debit, go to the payable claims and the rest of the
    debit to the backing; so the bucket's free atoms, the backing and the payable claims sum to
    the same total before and after; every other field the specification reads is kept. -/
theorem pool_fee_moves (h : Refines m) {a : m.A} {n c : Std.U64} {tf ps : Std.U16}
    {plo phi : Std.U128} {dec : Std.U8} {o : m.O}
    (hx : m.candidate_open_pool_fee a n c tf ps plo phi dec = ok (.Ok o)) :
    (m.protocol o).val + (m.creator o).val ≤ (m.debit o).val ∧
      (m.debit o).val ≤ (m.rdT (m.bucket a)).free ∧
      (m.rdT (m.outBucket o)).free + (m.debit o).val = (m.rdT (m.bucket a)).free ∧
      (m.rdG (m.outMargin o)).backing + (m.protocol o).val + (m.creator o).val =
        (m.rdG (m.margin a)).backing + (m.debit o).val ∧
      (m.rdG (m.outMargin o)).claims =
        (m.rdG (m.margin a)).claims + (m.protocol o).val + (m.creator o).val ∧
      (m.rdT (m.outBucket o)).free + (m.rdG (m.outMargin o)).backing +
          (m.rdG (m.outMargin o)).claims =
        (m.rdT (m.bucket a)).free + (m.rdG (m.margin a)).backing + (m.rdG (m.margin a)).claims ∧
      m.rdT (m.outBucket o) = debited (m.rdT (m.bucket a)) (m.debit o).val ∧
      m.rdG (m.outMargin o) =
        credited (m.rdG (m.margin a)) (m.debit o).val (m.protocol o).val (m.creator o).val := by
  have hs := (h.pool_fee a n c tf ps plo phi dec).ok_spec hx
  unfold Model.rdO at hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hk1, hk2, ht', hg'⟩ := poolFee_ok hs
  have hk1' : (m.protocol o).val + (m.creator o).val ≤ (m.debit o).val := hk1
  have hk2' : (m.debit o).val ≤ (m.rdT (m.bucket a)).free := hk2
  have e1 : (m.rdT (m.outBucket o)).free = (m.rdT (m.bucket a)).free - (m.debit o).val := by
    simp only [ht']
  have e2 : (m.rdG (m.outMargin o)).backing = (m.rdG (m.margin a)).backing +
      ((m.debit o).val - (m.protocol o).val - (m.creator o).val) := by
    simp only [hg']
  have e3 : (m.rdG (m.outMargin o)).claims =
      (m.rdG (m.margin a)).claims + (m.protocol o).val + (m.creator o).val := by
    simp only [hg']
  exact ⟨hk1', hk2', by omega, by omega, e3, by omega, ht', hg'⟩

/-- With a trader fee rate of 0, the charge is the pool cost, nothing goes to the protocol or the
    creator, and every debited atom goes to the backing. -/
theorem pool_fee_zero_rate (h : Refines m) {a : m.A} {n c : Std.U64} {ps : Std.U16}
    {plo phi : Std.U128} {dec : Std.U8} {o : m.O}
    (hx : m.candidate_open_pool_fee a n c 0#u16 ps plo phi dec = ok (.Ok o)) :
    (m.quote o).val = c.val ∧ (m.protocol o).val = 0 ∧ (m.creator o).val = 0 ∧
      (m.rdG (m.outMargin o)).backing = (m.rdG (m.margin a)).backing + (m.debit o).val ∧
      (m.rdG (m.outMargin o)).claims = (m.rdG (m.margin a)).claims := by
  obtain ⟨-, -, -, -, -, p6, -, p8, p9⟩ := pool_fee_charge h hx
  obtain ⟨-, -, -, q4, q5, -, -, -⟩ := pool_fee_moves h hx
  have z : (0#u16 : Std.U16).val = 0 := rfl
  rw [z, Nat.mul_zero, Nat.zero_div] at p6 p8 p9
  simp only [Nat.zero_div, Nat.zero_mul, Nat.zero_add] at p6 p8 p9
  refine ⟨p6, p8, p9, ?_, ?_⟩ <;> omega

/-- A zero charge (a zero trader fee and a zero pool cost) leaves the margin and the bucket as
    they are and charges nothing. -/
theorem pool_fee_zero_charge (h : Refines m) {a : m.A} {n c : Std.U64} {tf ps : Std.U16}
    {plo phi : Std.U128} {dec : Std.U8} {o : m.O}
    (hz : n.val * tf.val / 1000000 + c.val = 0)
    (hx : m.candidate_open_pool_fee a n c tf ps plo phi dec = ok (.Ok o)) :
    (m.quote o).val = 0 ∧ (m.debit o).val = 0 ∧ (m.protocol o).val = 0 ∧
      (m.creator o).val = 0 ∧ m.rdT (m.outBucket o) = m.rdT (m.bucket a) ∧
      m.rdG (m.outMargin o) = m.rdG (m.margin a) := by
  obtain ⟨p1, -, -, -, -, p6, p7, p8, p9⟩ := pool_fee_charge h hx
  obtain ⟨-, -, -, -, -, -, ht, hg⟩ := pool_fee_moves h hx
  have t0 : n.val * tf.val / 1000000 = 0 := by omega
  have q0 : (m.quote o).val = 0 := by omega
  have d0 : (m.debit o).val = 0 := by
    rw [p7, q0]
    exact debit_zero (p := plo.val) (s := 10 ^ dec.val) p1
  have r0 : (m.protocol o).val = 0 := by
    rw [p8, t0]; simp only [Nat.zero_mul, Nat.zero_div]
  have c0 : (m.creator o).val = 0 := by
    rw [p9, t0]; simp only [Nat.zero_mul, Nat.zero_div]
  refine ⟨q0, d0, r0, c0, ?_, ?_⟩
  · rw [ht, d0]; exact debited_zero _
  · rw [hg, d0, r0, c0]; exact credited_zero _

set_option linter.deprecated false in
/-- The first refusals of the Open fee, in the order of the Rust: `InvalidOraclePrice` (29)
    when a price bound is 0 or the bounds are inverted, whatever the other inputs. -/
theorem pool_fee_price_refused (h : Refines m) (a : m.A) (n c : Std.U64) (tf ps : Std.U16)
    (plo phi : Std.U128) (dec : Std.U8) (hp : plo.val = 0 ∨ phi.val = 0 ∨ phi.val < plo.val) :
    ∃ e, m.candidate_open_pool_fee a n c tf ps plo phi dec = ok (.Err e) ∧ m.code e = PRICE :=
  (h.pool_fee a n c tf ps plo phi dec).spec_err (by unfold poolFee; rw [if_pos hp])

set_option linter.deprecated false in
/-- Then `PoolFeeInvariantViolation` (104) when the creator share is above 2,500 bps. -/
theorem pool_fee_share_refused (h : Refines m) (a : m.A) (n c : Std.U64) (tf ps : Std.U16)
    (plo phi : Std.U128) (dec : Std.U8) (hp : 0 < plo.val ∧ plo.val ≤ phi.val)
    (hs : 2500 < (m.share (m.margin a)).val) :
    ∃ e, m.candidate_open_pool_fee a n c tf ps plo phi dec = ok (.Err e) ∧ m.code e = POOL_FEE :=
  (h.pool_fee a n c tf ps plo phi dec).spec_err (by
    unfold poolFee
    rw [if_neg (show ¬ (plo.val = 0 ∨ phi.val = 0 ∨ phi.val < plo.val) by omega), if_pos hs])

set_option linter.deprecated false in
/-- Then `Overflow` (12) when the charge, the trader fee plus the pool cost, does not fit `u64`. -/
theorem pool_fee_charge_refused (h : Refines m) (a : m.A) (n c : Std.U64) (tf ps : Std.U16)
    (plo phi : Std.U128) (dec : Std.U8) (hp : 0 < plo.val ∧ plo.val ≤ phi.val)
    (hs : (m.share (m.margin a)).val ≤ 2500) (hq : 2 ^ 64 ≤ n.val * tf.val / 1000000 + c.val) :
    ∃ e, m.candidate_open_pool_fee a n c tf ps plo phi dec = ok (.Err e) ∧ m.code e = OVERFLOW :=
  (h.pool_fee a n c tf ps plo phi dec).spec_err (by
    unfold poolFee
    rw [if_neg (show ¬ (plo.val = 0 ∨ phi.val = 0 ∨ phi.val < plo.val) by omega),
      if_neg (show ¬ 2500 < (m.share (m.margin a)).val by omega),
      if_pos (show U64_MAX < traderFee n.val tf.val + c.val by unfold U64_MAX traderFee; omega)])

set_option linter.deprecated false in
/-- Then `InvalidCollateralProfile` (72) outside 6 to 9 decimals, even for a zero charge. -/
theorem pool_fee_decimals_refused (h : Refines m) (a : m.A) (n c : Std.U64) (tf ps : Std.U16)
    (plo phi : Std.U128) (dec : Std.U8) (hp : 0 < plo.val ∧ plo.val ≤ phi.val)
    (hs : (m.share (m.margin a)).val ≤ 2500) (hq : n.val * tf.val / 1000000 + c.val < 2 ^ 64)
    (hd : dec.val < 6 ∨ 9 < dec.val) :
    ∃ e, m.candidate_open_pool_fee a n c tf ps plo phi dec = ok (.Err e) ∧ m.code e = DECIMALS :=
  (h.pool_fee a n c tf ps plo phi dec).spec_err (by
    unfold poolFee
    rw [if_neg (show ¬ (plo.val = 0 ∨ phi.val = 0 ∨ phi.val < plo.val) by omega),
      if_neg (show ¬ 2500 < (m.share (m.margin a)).val by omega),
      if_neg (show ¬ U64_MAX < traderFee n.val tf.val + c.val by unfold U64_MAX traderFee; omega),
      if_neg (show ¬ (traderFee n.val tf.val + c.val = 0 ∧ 6 ≤ dec.val ∧ dec.val ≤ 9) by omega),
      scale_err hd])

set_option linter.deprecated false in
/-- `InsufficientBalance` (22) when the debit is above the bucket's free atoms, the checks before
    it passing: valid bounds, a creator share of at most 2,500 bps, a charge that is not 0 and fits
    `u64`, 6 to 9 decimals, a debit and two shares that fit `u64`, shares of at most the debit. -/
theorem pool_fee_balance_refused (h : Refines m) (a : m.A) (n c : Std.U64) (tf ps : Std.U16)
    (plo phi : Std.U128) (dec : Std.U8) (hp : 0 < plo.val ∧ plo.val ≤ phi.val)
    (hs : (m.share (m.margin a)).val ≤ 2500)
    (hq : 0 < traderFee n.val tf.val + c.val ∧ traderFee n.val tf.val + c.val < 2 ^ 64)
    (hd : 6 ≤ dec.val ∧ dec.val ≤ 9)
    (hD : debitAtoms (traderFee n.val tf.val + c.val) plo.val (10 ^ dec.val) < 2 ^ 64)
    (hP : payoutAtoms (part (traderFee n.val tf.val) ps.val) phi.val (10 ^ dec.val) < 2 ^ 64)
    (hC : payoutAtoms (part (traderFee n.val tf.val) (m.share (m.margin a)).val) phi.val
      (10 ^ dec.val) < 2 ^ 64)
    (hU : payoutAtoms (part (traderFee n.val tf.val) ps.val) phi.val (10 ^ dec.val) +
      payoutAtoms (part (traderFee n.val tf.val) (m.share (m.margin a)).val) phi.val
        (10 ^ dec.val) ≤ debitAtoms (traderFee n.val tf.val + c.val) plo.val (10 ^ dec.val))
    (hB : (m.rdT (m.bucket a)).free <
      debitAtoms (traderFee n.val tf.val + c.val) plo.val (10 ^ dec.val)) :
    ∃ e, m.candidate_open_pool_fee a n c tf ps plo phi dec = ok (.Err e) ∧ m.code e = BALANCE :=
  (h.pool_fee a n c tf ps plo phi dec).spec_err (by
    unfold poolFee
    rw [if_neg (show ¬ (plo.val = 0 ∨ phi.val = 0 ∨ phi.val < plo.val) by omega),
      if_neg (show ¬ 2500 < (m.share (m.margin a)).val by omega),
      if_neg (show ¬ U64_MAX < traderFee n.val tf.val + c.val by unfold U64_MAX; omega),
      if_neg (show ¬ (traderFee n.val tf.val + c.val = 0 ∧ 6 ≤ dec.val ∧ dec.val ≤ 9) by omega),
      scale_val hd]
    simp only
    rw [if_neg (show ¬ U64_MAX < debitAtoms (traderFee n.val tf.val + c.val) plo.val
        (10 ^ dec.val) by unfold U64_MAX; omega),
      if_neg (show ¬ U64_MAX < payoutAtoms (part (traderFee n.val tf.val) ps.val) phi.val
        (10 ^ dec.val) by unfold U64_MAX; omega),
      if_neg (show ¬ U64_MAX < payoutAtoms (part (traderFee n.val tf.val)
        (m.share (m.margin a)).val) phi.val (10 ^ dec.val) by unfold U64_MAX; omega),
      if_neg (show ¬ debitAtoms (traderFee n.val tf.val + c.val) plo.val (10 ^ dec.val) <
        payoutAtoms (part (traderFee n.val tf.val) ps.val) phi.val (10 ^ dec.val) +
        payoutAtoms (part (traderFee n.val tf.val) (m.share (m.margin a)).val) phi.val
          (10 ^ dec.val) by omega),
      if_pos hB])

/-! ### `candidate_open_allocation_with_pool_fee` (accounting/position.rs:103) -/

/-- The Open with fee refuses first with every refusal of the Open allocation, with its code. -/
theorem open_with_fee_allocation_refused (h : Refines m) (g : m.G) (t : m.T)
    (vault a n c : Std.U64) (tf ps : Std.U16) (plo phi : Std.U128) (dec : Std.U8) {k : Nat}
    (hk : openAllocation (m.rdG g) (m.rdT t) (m.same g t) vault.val a.val = .error k) :
    ∃ e, m.candidate_open_allocation_with_pool_fee g t vault a n c tf ps plo phi dec =
      ok (.Err e) ∧ m.code e = k :=
  (h.open_with_fee g t vault a n c tf ps plo phi dec).spec_err (by
    unfold openWithFee; rw [hk])

/-- After a successful Open allocation, the answer of the Open with fee is the Open fee's on the
    allocated margin and bucket, refusals included. -/
theorem open_with_fee_is_fee (h : Refines m) (g : m.G) (t : m.T) (vault a n c : Std.U64)
    (tf ps : Std.U16) (plo phi : Std.U128) (dec : Std.U8) {g1 : Margin} {t1 : Bucket} {k : Nat}
    (hk : openAllocation (m.rdG g) (m.rdT t) (m.same g t) vault.val a.val = .ok (g1, t1, k)) :
    Interface.Refines m.code (m.candidate_open_allocation_with_pool_fee g t
        vault a n c tf ps plo phi
      dec) m.rdO (poolFee g1 t1 (m.share g).val n.val c.val tf.val ps.val plo.val phi.val
        dec.val) := by
  have := h.open_with_fee g t vault a n c tf ps plo phi dec
  unfold openWithFee at this
  rw [hk] at this
  exact this

/-- The atoms of the trader in a successful Open with fee: the bucket had no allocated atoms; `a`
    atoms leave its free atoms for its allocated atoms and the debit leaves its free atoms; the
    market's allocated user atoms grow by `a`; the protocol and creator atoms go to the payable
    claims and the rest of the debit to the backing; so the bucket's free and allocated atoms, the
    backing and the payable claims sum to the same total before and after. -/
theorem open_with_fee_moves (h : Refines m) {g : m.G} {t : m.T} {vault a n c : Std.U64}
    {tf ps : Std.U16} {plo phi : Std.U128} {dec : Std.U8} {o : m.O}
    (hx : m.candidate_open_allocation_with_pool_fee g t vault a n c tf ps plo phi dec =
      ok (.Ok o)) :
    (m.rdT t).allocated = 0 ∧ (m.rdT (m.outBucket o)).allocated = a.val ∧
      (m.rdT (m.outBucket o)).free + a.val + (m.debit o).val = (m.rdT t).free ∧
      (m.rdG (m.outMargin o)).alloc = (m.rdG g).alloc + a.val ∧
      (m.rdG (m.outMargin o)).backing + (m.protocol o).val + (m.creator o).val =
        (m.rdG g).backing + (m.debit o).val ∧
      (m.rdG (m.outMargin o)).claims = (m.rdG g).claims + (m.protocol o).val + (m.creator o).val ∧
      (m.rdT (m.outBucket o)).free + (m.rdT (m.outBucket o)).allocated +
          (m.rdG (m.outMargin o)).backing + (m.rdG (m.outMargin o)).claims =
        (m.rdT t).free + (m.rdT t).allocated + (m.rdG g).backing + (m.rdG g).claims := by
  have hs := (h.open_with_fee g t vault a n c tf ps plo phi dec).ok_spec hx
  unfold Model.rdO openWithFee at hs
  cases ho : openAllocation (m.rdG g) (m.rdT t) (m.same g t) vault.val a.val with
  | error e => rw [ho] at hs; cases hs
  | ok v =>
    obtain ⟨g1, t1, k1⟩ := v
    rw [ho] at hs
    simp only at hs
    obtain ⟨f, -, -, -, -, a0, -, -, afree, -, -, t1f, t1a, -, -, hg1⟩ := openAllocation_ok ho
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hk1, hk2, ht', hg'⟩ := poolFee_ok hs
    have hk1' : (m.protocol o).val + (m.creator o).val ≤ (m.debit o).val := hk1
    have hk2' : (m.debit o).val ≤ t1.free := hk2
    have e1 : (m.rdT (m.outBucket o)).free = t1.free - (m.debit o).val := by simp only [ht']
    have e2 : (m.rdT (m.outBucket o)).allocated = t1.allocated := by simp only [ht']
    have e3 : (m.rdG (m.outMargin o)).alloc = g1.alloc := by simp only [hg']
    have e4 : (m.rdG (m.outMargin o)).backing =
        g1.backing + ((m.debit o).val - (m.protocol o).val - (m.creator o).val) := by
      simp only [hg']
    have e5 : (m.rdG (m.outMargin o)).claims =
        g1.claims + (m.protocol o).val + (m.creator o).val := by
      simp only [hg']
    have e6 : g1.alloc = (m.rdG g).alloc + a.val := by simp only [hg1]
    have e7 : g1.backing = (m.rdG g).backing := by simp only [hg1]
    have e8 : g1.claims = (m.rdG g).claims := by simp only [hg1]
    refine ⟨a0, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-! ### `candidate_increase_allocation_with_pool_fee` (accounting/position.rs:186) -/

set_option linter.deprecated false in
/-- The refusals of the Increase with fee before the fee, in the order of the Rust: first
    `CollateralProfileMismatch` (73) when the margin and the bucket do not name the same market,
    incarnation, collateral descriptor and descriptor hash. -/
theorem increase_profile_refused (h : Refines m) (g : m.G) (t : m.T) (p : m.P)
    (vault a n c : Std.U64) (tf ps : Std.U16) (plo phi : Std.U128) (dec : Std.U8)
    (hs : m.same g t = false) :
    ∃ e, m.candidate_increase_allocation_with_pool_fee g t p vault a n c tf ps plo phi dec =
      ok (.Err e) ∧ m.code e = PROFILE :=
  (h.increase_with_fee g t p vault a n c tf ps plo phi dec).spec_err (by
    unfold increaseWithFee; rw [if_pos hs])

set_option linter.deprecated false in
/-- Then the refusal of the position's shape check, with its code. -/
theorem increase_shape_refused (h : Refines m) (g : m.G) (t : m.T) (p : m.P)
    (vault a n c : Std.U64) (tf ps : Std.U16) (plo phi : Std.U128) (dec : Std.U8)
    (hs : m.same g t = true) {k : Nat} (hk : RealSpec.PositionShape.shape (m.pos p) = .error k) :
    ∃ e, m.candidate_increase_allocation_with_pool_fee g t p vault a n c tf ps plo phi dec =
      ok (.Err e) ∧ m.code e = k :=
  (h.increase_with_fee g t p vault a n c tf ps plo phi dec).spec_err (by
    unfold increaseWithFee
    rw [hs, if_neg (by decide), hk])

set_option linter.deprecated false in
/-- Then the refusal of `validate_vault_ledger`, with its code. -/
theorem increase_ledger_refused (h : Refines m) (g : m.G) (t : m.T) (p : m.P)
    (vault a n c : Std.U64) (tf ps : Std.U16) (plo phi : Std.U128) (dec : Std.U8)
    (hs : m.same g t = true) (hk : RealSpec.PositionShape.shape (m.pos p) = .ok ()) {k : Nat}
    (hf : marketFree (m.rdG g) vault.val = .error k) :
    ∃ e, m.candidate_increase_allocation_with_pool_fee g t p vault a n c tf ps plo phi dec =
      ok (.Err e) ∧ m.code e = k :=
  (h.increase_with_fee g t p vault a n c tf ps plo phi dec).spec_err (by
    unfold increaseWithFee
    rw [hs, if_neg (by decide), hk]
    simp only [hf])

set_option linter.deprecated false in
/-- Then `CollateralAllocationMismatch` (76) unless the market is `Active`, the bucket has exactly
    one open unsettled position, the bucket's allocated atoms are the position's, and `a` is at
    least 1 and at most the bucket's free atoms and the market's free atoms `f`. -/
theorem increase_allocation_refused (h : Refines m) (g : m.G) (t : m.T) (p : m.P)
    (vault a n c : Std.U64) (tf ps : Std.U16) (plo phi : Std.U128) (dec : Std.U8)
    (hs : m.same g t = true) (hk : RealSpec.PositionShape.shape (m.pos p) = .ok ()) {f : Nat}
    (hf : marketFree (m.rdG g) vault.val = .ok f)
    (hA : (m.rdG g).active = false ∨ (m.rdT t).count ≠ 1 ∨
      (m.rdT t).allocated ≠ (m.posAlloc p).val ∨ a.val = 0 ∨ (m.rdT t).free < a.val ∨
      f < a.val) :
    ∃ e, m.candidate_increase_allocation_with_pool_fee g t p vault a n c tf ps plo phi dec =
      ok (.Err e) ∧ m.code e = ALLOCATION :=
  (h.increase_with_fee g t p vault a n c tf ps plo phi dec).spec_err (by
    unfold increaseWithFee
    rw [hs, if_neg (by decide), hk]
    simp only [hf]
    rw [if_pos hA])

set_option linter.deprecated false in
/-- Then `MarketBadDebt` (118) when the market has bad debt. -/
theorem increase_bad_debt_refused (h : Refines m) (g : m.G) (t : m.T) (p : m.P)
    (vault a n c : Std.U64) (tf ps : Std.U16) (plo phi : Std.U128) (dec : Std.U8)
    (hs : m.same g t = true) (hk : RealSpec.PositionShape.shape (m.pos p) = .ok ()) {f : Nat}
    (hf : marketFree (m.rdG g) vault.val = .ok f)
    (hA : ¬ ((m.rdG g).active = false ∨ (m.rdT t).count ≠ 1 ∨
      (m.rdT t).allocated ≠ (m.posAlloc p).val ∨ a.val = 0 ∨ (m.rdT t).free < a.val ∨
      f < a.val))
    (hB : (m.rdG g).badDebt ≠ 0) :
    ∃ e, m.candidate_increase_allocation_with_pool_fee g t p vault a n c tf ps plo phi dec =
      ok (.Err e) ∧ m.code e = BAD_DEBT :=
  (h.increase_with_fee g t p vault a n c tf ps plo phi dec).spec_err (by
    unfold increaseWithFee
    rw [hs, if_neg (by decide), hk]
    simp only [hf]
    rw [if_neg hA, if_pos hB])

/-- The atoms of the trader in a successful Increase with fee: the bucket's allocated atoms were
    the position's; `a` atoms leave the bucket's free atoms for its allocated atoms and the debit
    leaves its free atoms; the market's allocated user atoms grow by `a`; the protocol and creator
    atoms go to the payable claims and the rest of the debit to the backing; so the bucket's free
    and allocated atoms, the backing and the payable claims sum to the same total before and
    after. -/
theorem increase_with_fee_moves (h : Refines m) {g : m.G} {t : m.T} {p : m.P}
    {vault a n c : Std.U64} {tf ps : Std.U16} {plo phi : Std.U128} {dec : Std.U8} {o : m.O}
    (hx : m.candidate_increase_allocation_with_pool_fee g t p vault a n c tf ps plo phi dec =
      ok (.Ok o)) :
    (m.rdT t).allocated = (m.posAlloc p).val ∧
      (m.rdT (m.outBucket o)).allocated = (m.rdT t).allocated + a.val ∧
      (m.rdT (m.outBucket o)).free + a.val + (m.debit o).val = (m.rdT t).free ∧
      (m.rdG (m.outMargin o)).alloc = (m.rdG g).alloc + a.val ∧
      (m.rdG (m.outMargin o)).backing + (m.protocol o).val + (m.creator o).val =
        (m.rdG g).backing + (m.debit o).val ∧
      (m.rdG (m.outMargin o)).claims = (m.rdG g).claims + (m.protocol o).val + (m.creator o).val ∧
      (m.rdT (m.outBucket o)).free + (m.rdT (m.outBucket o)).allocated +
          (m.rdG (m.outMargin o)).backing + (m.rdG (m.outMargin o)).claims =
        (m.rdT t).free + (m.rdT t).allocated + (m.rdG g).backing + (m.rdG g).claims := by
  have hs := (h.increase_with_fee g t p vault a n c tf ps plo phi dec).ok_spec hx
  unfold Model.rdO at hs
  obtain ⟨-, -, -, -, -, e2, -, afree, -, hpf⟩ := increaseWithFee_ok hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hk1, hk2, ht', hg'⟩ := poolFee_ok hpf
  have hk1' : (m.protocol o).val + (m.creator o).val ≤ (m.debit o).val := hk1
  have hk2' : (m.debit o).val ≤ (m.rdT t).free - a.val := hk2
  have q1 : (m.rdT (m.outBucket o)).free = (m.rdT t).free - a.val - (m.debit o).val := by
    simp only [ht']
  have q2 : (m.rdT (m.outBucket o)).allocated = (m.rdT t).allocated + a.val := by
    simp only [ht']
  have q3 : (m.rdG (m.outMargin o)).alloc = (m.rdG g).alloc + a.val := by simp only [hg']
  have q4 : (m.rdG (m.outMargin o)).backing =
      (m.rdG g).backing + ((m.debit o).val - (m.protocol o).val - (m.creator o).val) := by
    simp only [hg']
  have q5 : (m.rdG (m.outMargin o)).claims =
      (m.rdG g).claims + (m.protocol o).val + (m.creator o).val := by
    simp only [hg']
  refine ⟨e2, q2, by omega, q3, by omega, q5, by omega⟩

/-! ### No `Underflow` when the two shares are at most 10,000 bps together -/

/-- Two shares of a fee, each rounded down, whose rates sum to at most 10,000 bps are together at
    most the fee. -/
theorem part_add_le {F ps cs : Nat} (hps : ps + cs ≤ 10000) : part F ps + part F cs ≤ F := by
  unfold part
  have h3 : F * ps + F * cs ≤ F * 10000 := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left F hps
  omega

/-- Two quotients rounded down by `dh`, of dividends that sum to at most `z`, are together at most
    `z` divided by a positive `dl ≤ dh` and rounded up. -/
theorem floor_add_le_ceil {x y z dl dh : Nat} (hl : 0 < dl) (hlh : dl ≤ dh) (hxy : x + y ≤ z) :
    x / dh + y / dh ≤ ColadaEngineM.ceilDiv z dl := by
  unfold ColadaEngineM.ceilDiv
  have h1 := Nat.div_mul_le_self x dh
  have h2 := Nat.div_mul_le_self y dh
  have h4 : x / dh * dl ≤ x / dh * dh := Nat.mul_le_mul_left _ hlh
  have h5 : y / dh * dl ≤ y / dh * dh := Nat.mul_le_mul_left _ hlh
  have h3 : (x / dh + y / dh) * dl ≤ z + dl - 1 := by rw [Nat.add_mul]; omega
  exact (Nat.le_div_iff_mul_le hl).mpr h3

/-- With `0 < p_lo ≤ p_hi` and a protocol share and a creator share of at most 10,000 bps
    together, the two shares of the trader fee, converted at `p_hi` and rounded down, are together
    at most the debit, the charge (the trader fee plus the pool cost) converted at `p_lo` and
    rounded up, at any scale. -/
theorem shares_le_debit {F c ps cs plo phi s : Nat} (hp : 0 < plo ∧ plo ≤ phi)
    (hps : ps + cs ≤ 10000) :
    payoutAtoms (part F ps) phi s + payoutAtoms (part F cs) phi s ≤ debitAtoms (F + c) plo s := by
  unfold payoutAtoms debitAtoms
  apply floor_add_le_ceil (Nat.mul_pos hp.1 (by decide)) (Nat.mul_le_mul_right _ hp.2)
  have h1 : part F ps + part F cs ≤ F + c := by have := part_add_le (F := F) hps; omega
  have h2 : (part F ps + part F cs) * s * 2 ^ 64 ≤ (F + c) * s * 2 ^ 64 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  rw [Nat.add_mul (part F ps) (part F cs) s,
    Nat.add_mul (part F ps * s) (part F cs * s) (2 ^ 64)] at h2
  exact h2

set_option linter.deprecated false in
/-- The free-atoms check of a margin never answers `Underflow`. -/
theorem freeAtoms_ne_underflow (g : Margin) : freeAtoms g ≠ .error UNDERFLOW := by
  intro h
  unfold freeAtoms at h
  by_cases h1 : U64_MAX < nonfree g
  · rw [if_pos h1] at h; exact absurd (Except.error.inj h) (by decide)
  rw [if_neg h1] at h
  by_cases h2 : g.recognized < nonfree g
  · rw [if_pos h2] at h; exact absurd (Except.error.inj h) (by decide)
  rw [if_neg h2] at h
  cases h

set_option linter.deprecated false in
/-- The vault ledger check never answers `Underflow`. -/
theorem marketFree_ne_underflow (g : Margin) (vault : Nat) :
    marketFree g vault ≠ .error UNDERFLOW := by
  intro h
  unfold marketFree at h
  by_cases h1 : vault < g.recognized
  · rw [if_pos h1] at h; exact absurd (Except.error.inj h) (by decide)
  rw [if_neg h1] at h
  by_cases h2 : U64_MAX < nonfree g
  · rw [if_pos h2] at h; exact absurd (Except.error.inj h) (by decide)
  rw [if_neg h2] at h
  by_cases h3 : g.recognized < nonfree g
  · rw [if_pos h3] at h; exact absurd (Except.error.inj h) (by decide)
  rw [if_neg h3] at h
  cases h

set_option linter.deprecated false in
/-- On the specification, with a protocol share and a creator share of at most 10,000 bps
    together, the Open fee never answers `Underflow`. -/
theorem poolFee_ne_underflow {g : Margin} {t : Bucket} {cs n c tf ps plo phi dec : Nat}
    (hps : ps + cs ≤ 10000) : poolFee g t cs n c tf ps plo phi dec ≠ .error UNDERFLOW := by
  intro h
  unfold poolFee at h
  by_cases h1 : plo = 0 ∨ phi = 0 ∨ phi < plo
  · rw [if_pos h1] at h; exact absurd (Except.error.inj h) (by decide)
  rw [if_neg h1] at h
  by_cases h2 : 2500 < cs
  · rw [if_pos h2] at h; exact absurd (Except.error.inj h) (by decide)
  rw [if_neg h2] at h
  by_cases h3 : U64_MAX < traderFee n tf + c
  · rw [if_pos h3] at h; exact absurd (Except.error.inj h) (by decide)
  rw [if_neg h3] at h
  by_cases h4 : traderFee n tf + c = 0 ∧ 6 ≤ dec ∧ dec ≤ 9
  · rw [if_pos h4] at h
    cases hf : freeAtoms g with
    | error e =>
      rw [hf] at h
      simp only [Except.error.injEq] at h
      subst h
      exact freeAtoms_ne_underflow g hf
    | ok f => rw [hf] at h; cases h
  rw [if_neg h4] at h
  cases hs : ColadaEngineM.collateralScale dec with
  | error e => rw [hs] at h; simp only [Except.error.injEq] at h; exact absurd h (by decide)
  | ok s =>
    rw [hs] at h
    simp only at h
    have hle : payoutAtoms (part (traderFee n tf) ps) phi s +
        payoutAtoms (part (traderFee n tf) cs) phi s ≤ debitAtoms (traderFee n tf + c) plo s :=
      shares_le_debit ⟨by omega, by omega⟩ hps
    generalize hd : debitAtoms (traderFee n tf + c) plo s = d at h hle
    generalize hp : payoutAtoms (part (traderFee n tf) ps) phi s = pa at h hle
    generalize hc : payoutAtoms (part (traderFee n tf) cs) phi s = ca at h hle
    by_cases c1 : U64_MAX < d
    · rw [if_pos c1] at h; exact absurd (Except.error.inj h) (by decide)
    rw [if_neg c1] at h
    by_cases c2 : U64_MAX < pa
    · rw [if_pos c2] at h; exact absurd (Except.error.inj h) (by decide)
    rw [if_neg c2] at h
    by_cases c3 : U64_MAX < ca
    · rw [if_pos c3] at h; exact absurd (Except.error.inj h) (by decide)
    rw [if_neg c3] at h
    rw [if_neg (show ¬ d < pa + ca by omega)] at h
    by_cases c5 : t.free < d
    · rw [if_pos c5] at h; exact absurd (Except.error.inj h) (by decide)
    rw [if_neg c5] at h
    by_cases c6 : U64_MAX < g.backing + (d - pa - ca)
    · rw [if_pos c6] at h; exact absurd (Except.error.inj h) (by decide)
    rw [if_neg c6] at h
    by_cases c7 : U64_MAX < g.claims + pa + ca
    · rw [if_pos c7] at h; exact absurd (Except.error.inj h) (by decide)
    rw [if_neg c7] at h
    cases hf : freeAtoms
        { g with backing := g.backing + (d - pa - ca), claims := g.claims + pa + ca } with
    | error e =>
      rw [hf] at h
      simp only [Except.error.injEq] at h
      subst h
      exact freeAtoms_ne_underflow _ hf
    | ok f => rw [hf] at h; cases h

set_option linter.deprecated false in
/-- The Open allocation never answers `Underflow`. -/
theorem openAllocation_ne_underflow (g : Margin) (t : Bucket) (same : Bool) (vault a : Nat) :
    openAllocation g t same vault a ≠ .error UNDERFLOW := by
  intro h
  unfold openAllocation at h
  by_cases h1 : same = false
  · rw [if_pos h1] at h; exact absurd (Except.error.inj h) (by decide)
  rw [if_neg h1] at h
  by_cases h2 : g.active = false
  · rw [if_pos h2] at h; exact absurd (Except.error.inj h) (by decide)
  rw [if_neg h2] at h
  by_cases h3 : g.badDebt ≠ 0
  · rw [if_pos h3] at h; exact absurd (Except.error.inj h) (by decide)
  rw [if_neg h3] at h
  cases hm : marketFree g vault with
  | error e =>
    rw [hm] at h
    simp only [Except.error.injEq] at h
    subst h
    exact marketFree_ne_underflow g vault hm
  | ok f =>
    rw [hm] at h
    simp only at h
    by_cases c1 : t.allocated ≠ 0 ∨ t.count ≠ 0
    · rw [if_pos c1] at h; exact absurd (Except.error.inj h) (by decide)
    rw [if_neg c1] at h
    by_cases c2 : a = 0 ∨ t.free < a ∨ f < a
    · rw [if_pos c2] at h; exact absurd (Except.error.inj h) (by decide)
    rw [if_neg c2] at h
    by_cases c3 : U64_MAX < g.alloc + a
    · rw [if_pos c3] at h; exact absurd (Except.error.inj h) (by decide)
    rw [if_neg c3] at h
    by_cases c4 : U64_MAX < g.rev + 1
    · rw [if_pos c4] at h; exact absurd (Except.error.inj h) (by decide)
    rw [if_neg c4] at h
    by_cases c5 : U64_MAX < t.rev + 1
    · rw [if_pos c5] at h; exact absurd (Except.error.inj h) (by decide)
    rw [if_neg c5] at h
    cases h

/-- On the specification, with a protocol share and a creator share of at most 10,000 bps
    together, the Open with fee never answers `Underflow`. -/
theorem openWithFee_ne_underflow {g : Margin} {t : Bucket} {same : Bool}
    {cs vault a n c tf ps plo phi dec : Nat} (hps : ps + cs ≤ 10000) :
    openWithFee g t same cs vault a n c tf ps plo phi dec ≠ .error UNDERFLOW := by
  intro h
  unfold openWithFee at h
  cases ho : openAllocation g t same vault a with
  | error e =>
    rw [ho] at h
    simp only [Except.error.injEq] at h
    subst h
    exact openAllocation_ne_underflow g t same vault a ho
  | ok r =>
    obtain ⟨g', t', k⟩ := r
    rw [ho] at h
    simp only at h
    exact poolFee_ne_underflow hps h

set_option linter.deprecated false in
/-- On the specification, with a protocol share and a creator share of at most 10,000 bps
    together and a shape check that does not answer `Underflow`, the Increase with fee never
    answers `Underflow`. -/
theorem increaseWithFee_ne_underflow {g : Margin} {t : Bucket} {same : Bool}
    {shp : Except Nat Unit} {pa cs vault a n c tf ps plo phi dec : Nat}
    (hshp : shp ≠ .error UNDERFLOW) (hps : ps + cs ≤ 10000) :
    increaseWithFee g t same shp pa cs vault a n c tf ps plo phi dec ≠ .error UNDERFLOW := by
  intro h
  unfold increaseWithFee at h
  by_cases h0 : same = false
  · rw [if_pos h0] at h; exact absurd (Except.error.inj h) (by decide)
  rw [if_neg h0] at h
  cases shp with
  | error e =>
    simp only [Except.error.injEq] at h
    subst h
    exact hshp rfl
  | ok u =>
    cases u
    simp only at h
    cases hm : marketFree g vault with
    | error e =>
      rw [hm] at h
      simp only [Except.error.injEq] at h
      subst h
      exact marketFree_ne_underflow g vault hm
    | ok f =>
      rw [hm] at h
      simp only at h
      by_cases c1 : g.active = false ∨ t.count ≠ 1 ∨ t.allocated ≠ pa ∨ a = 0 ∨ t.free < a ∨
          f < a
      · rw [if_pos c1] at h; exact absurd (Except.error.inj h) (by decide)
      rw [if_neg c1] at h
      by_cases c2 : g.badDebt ≠ 0
      · rw [if_pos c2] at h; exact absurd (Except.error.inj h) (by decide)
      rw [if_neg c2] at h
      by_cases c3 : U64_MAX < g.alloc + a
      · rw [if_pos c3] at h; exact absurd (Except.error.inj h) (by decide)
      rw [if_neg c3] at h
      by_cases c4 : U64_MAX < t.allocated + a
      · rw [if_pos c4] at h; exact absurd (Except.error.inj h) (by decide)
      rw [if_neg c4] at h
      by_cases c5 : U64_MAX < g.rev + 1
      · rw [if_pos c5] at h; exact absurd (Except.error.inj h) (by decide)
      rw [if_neg c5] at h
      by_cases c6 : U64_MAX < t.rev + 1
      · rw [if_pos c6] at h; exact absurd (Except.error.inj h) (by decide)
      rw [if_neg c6] at h
      exact poolFee_ne_underflow hps h

/-- With a protocol share and a creator share of at most 10,000 bps together, the Open fee never
    refuses with `Underflow` (13): its two shares, converted at `p_hi` and rounded down, are
    together at most its debit. -/
theorem pool_fee_no_underflow (h : Refines m) {a : m.A} {n c : Std.U64} {tf ps : Std.U16}
    {plo phi : Std.U128} {dec : Std.U8} {e : m.E}
    (hps : ps.val + (m.share (m.margin a)).val ≤ 10000)
    (hx : m.candidate_open_pool_fee a n c tf ps plo phi dec = ok (.Err e)) :
    m.code e ≠ UNDERFLOW := by
  intro hc
  have hs := (h.pool_fee a n c tf ps plo phi dec).err_spec hx
  rw [hc] at hs
  exact poolFee_ne_underflow hps hs

/-- The same for the Open with fee. -/
theorem open_with_fee_no_underflow (h : Refines m) {g : m.G} {t : m.T} {vault a n c : Std.U64}
    {tf ps : Std.U16} {plo phi : Std.U128} {dec : Std.U8} {e : m.E}
    (hps : ps.val + (m.share g).val ≤ 10000)
    (hx : m.candidate_open_allocation_with_pool_fee g t vault a n c tf ps plo phi dec =
      ok (.Err e)) :
    m.code e ≠ UNDERFLOW := by
  intro hc
  have hs := (h.open_with_fee g t vault a n c tf ps plo phi dec).err_spec hx
  rw [hc] at hs
  exact openWithFee_ne_underflow hps hs

/-- The same for the Increase with fee. -/
theorem increase_with_fee_no_underflow (h : Refines m) {g : m.G} {t : m.T} {p : m.P}
    {vault a n c : Std.U64} {tf ps : Std.U16} {plo phi : Std.U128} {dec : Std.U8} {e : m.E}
    (hps : ps.val + (m.share g).val ≤ 10000)
    (hx : m.candidate_increase_allocation_with_pool_fee g t p vault a n c tf ps plo phi dec =
      ok (.Err e)) :
    m.code e ≠ UNDERFLOW := by
  intro hc
  have hs := (h.increase_with_fee g t p vault a n c tf ps plo phi dec).err_spec hx
  rw [hc] at hs
  exact increaseWithFee_ne_underflow
    (fun hk => absurd (RealSpec.PositionShape.shape_error hk) (by decide)) hps hs

end Headline.OpenFee
