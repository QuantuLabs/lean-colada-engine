/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.ConvertCallers
public import Headline.ConvertWide

/-!
# Headline theorems on `degraded_close_price`

Headline theorems on `degraded_close_price`, `liquidation_reward_cap_atoms`,
`closeout_capacity_sufficient_vnext` and `candidate_open_pool_fee`, from
`Interface.ConvertCallers` and the closed forms of `Props/ConvertWide.lean`: no hypothesis on
what a conversion or a fill answers.

Rust source: `accounting/close.rs`, `accounting/liquidation.rs` and `accounting/position.rs` under
`programs/engine/src` at commit d8a4d29f, as `Interface.ConvertCallers` gives it.

The theorems take the `Refines` statements of `Interface.ConvertCallers` as hypotheses; the
extracted code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.ConvertCallers
open Interface.ConvertCallers ColadaEngineM ColadaEngineM.Convert RealSpec.ConvertWide
open RealSpec.SecureFillM
open Headline.ConvertWide (u64_le u128_le scale_err)

/-! ### Closed forms of a debit and a payout that the conversion answers -/

theorem env_of_lt {q s d : Nat} (hq : q < 2 ^ 162) (hs : collateralScale d = .ok s) :
    q * s < 2 ^ 192 := by
  have h1 := (scale_bounds hs).2
  have h2 : q * s ≤ q * 2 ^ 30 := Nat.mul_le_mul_left q (Nat.le_of_lt h1)
  have h3 : q * 2 ^ 30 < 2 ^ 162 * 2 ^ 30 := Nat.mul_lt_mul_of_pos_right hq (by omega)
  omega

/-- A debit that `atomsDebitCeilWide` answers implies decimals with a scale `s` and a nonzero
    price, and is the exact amount rounded up. -/
theorem debit_answer {q p d w : Nat} (hq : q < 2 ^ 162) (hp : p ≤ U128_MAX)
    (h : atomsDebitCeilWide q p d = .ok w) :
    ∃ s, collateralScale d = .ok s ∧ p ≠ 0 ∧
      q * s * Q64 ≤ w * (p * E6) ∧ w * (p * E6) < q * s * Q64 + p * E6 := by
  rcases scale_cases d with ⟨hs, -⟩ | ⟨s, hs, -, -⟩
  · rw [atomsDebitCeilWide_err (atomRatioWide_dec hs)] at h; cases h
  · by_cases hz : p = 0
    · subst hz; rw [atomsDebitCeilWide_err (atomRatioWide_zero hs)] at h; cases h
    · rw [atomsDebitCeilWide_ok hp hs hz (env_of_lt hq hs)] at h
      cases h
      exact ⟨s, hs, hz, ceilDiv_spec (Nat.mul_pos (Nat.pos_of_ne_zero hz) e6_pos)⟩

/-- A payout that `atomsPayoutFloorWide` answers implies decimals with a scale `s` and a nonzero
    price, and is the exact amount rounded down. -/
theorem payout_answer {q p d w : Nat} (hq : q < 2 ^ 162) (hp : p ≤ U128_MAX)
    (h : atomsPayoutFloorWide q p d = .ok w) :
    ∃ s, collateralScale d = .ok s ∧ p ≠ 0 ∧
      w * (p * E6) ≤ q * s * Q64 ∧ q * s * Q64 < (w + 1) * (p * E6) := by
  rcases scale_cases d with ⟨hs, -⟩ | ⟨s, hs, -, -⟩
  · rw [atomsPayoutFloorWide_err (atomRatioWide_dec hs)] at h; cases h
  · by_cases hz : p = 0
    · subst hz; rw [atomsPayoutFloorWide_err (atomRatioWide_zero hs)] at h; cases h
    · rw [atomsPayoutFloorWide_ok hp hs hz (env_of_lt hq hs)] at h
      cases h
      exact ⟨s, hs, hz, floor_spec (Nat.mul_pos (Nat.pos_of_ne_zero hz) e6_pos)⟩

theorem u64_lt (x : Std.U64) : x.val < 2 ^ 162 := by
  have h := u64_le x; unfold U64_MAX at h; omega

/-- A fee share of a `u64` notional at `u16` rates is below `2^162`. -/
theorem share_lt (n : Std.U64) (tf ps : Std.U16) : n.val * tf.val / 1000000 * ps.val / 10000 <
    2 ^ 162 := by
  have hn := u64_le n
  have ht := tf.hBounds
  have hp := ps.hBounds
  simp only [UScalarTy.numBits] at ht hp
  have h1 : n.val * tf.val / 1000000 * ps.val / 10000 ≤ n.val * tf.val / 1000000 * ps.val :=
    Nat.div_le_self _ _
  have h2 : n.val * tf.val / 1000000 * ps.val ≤ n.val * tf.val * ps.val :=
    Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  have h3 : n.val * tf.val * ps.val ≤ U64_MAX * 2 ^ 16 * 2 ^ 16 :=
    Nat.mul_le_mul (Nat.mul_le_mul hn (Nat.le_of_lt ht)) (Nat.le_of_lt hp)
  have h4 : U64_MAX * 2 ^ 16 * 2 ^ 16 < 2 ^ 162 := by unfold U64_MAX; omega
  exact Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans h2 h3)) h4

/-! ### `degraded_close_price` -/

section
variable {m : DegModel}

/-- With a reference, when `checkedFill` answers the fill `f` at the quote, the carried point and
    the reference: the degraded close reads as `price` with the fill `f`. -/
theorem degraded_reference_fill (h : DegRefines m) {q b : Std.U64} {c : Array Std.U64 3#usize}
    {lo pt up : Std.U64} {ref : Std.U128} {buy : Bool} {lim : Std.U64} {rec : Bool} {f : Nat}
    (hc : c.val = [lo, pt, up]) (hf : checkedFill q.val pt.val ref.val buy = .ok f) :
    Interface.Refines m.code (m.degraded_close_price q b c (some ref) buy lim rec)
      (fun r => (r.1.val, r.2.val))
      ((RealSpec.CloseExit.price b.val lo.val up.val (some f) buy lim.val rec).mapError
        Interface.CloseExit.degCode) := by
  have hr := h.degraded_reference q b c lo pt up ref buy lim rec hc
  rw [hf] at hr
  exact hr

/-- With a reference, when `checkedFill` refuses: the degraded close reads as `price` without a
    fill. -/
theorem degraded_reference_refused (h : DegRefines m) {q b : Std.U64}
    {c : Array Std.U64 3#usize} {lo pt up : Std.U64} {ref : Std.U128} {buy : Bool} {lim : Std.U64}
    {rec : Bool} {e : MathError} (hc : c.val = [lo, pt, up])
    (hf : checkedFill q.val pt.val ref.val buy = .error e) :
    Interface.Refines m.code (m.degraded_close_price q b c (some ref) buy lim rec)
      (fun r => (r.1.val, r.2.val))
      ((RealSpec.CloseExit.price b.val lo.val up.val none buy lim.val rec).mapError
        Interface.CloseExit.degCode) := by
  have hr := h.degraded_reference q b c lo pt up ref buy lim rec hc
  rw [hf] at hr
  exact hr

end

/-! ### The reward cap and the closeout capacity -/

section
variable {m : CapModel}

/-- For decimals with a scale `s` and a nonzero upper price, the reward cap returns: 50,000,000
    quote units converted at the price and rounded down, `u64::MAX` when that does not fit. -/
theorem reward_cap_value (h : CapRefines m) {p : Std.U128} {d : Std.U8} {s : Nat}
    (hs : collateralScale d.val = .ok s) (hz : p.val ≠ 0) :
    ∃ v, m.liquidation_reward_cap_atoms p d = ok (.Ok v) ∧
      v.val = min (50000000 * s * Q64 / (p.val * E6)) RealSpec.CloseoutCap.U64_MAX := by
  have hr := h.reward_cap p d
  rw [atomsPayoutFloorWide_ok (u128_le p) hs hz (env_of_lt (by omega) hs)] at hr
  obtain ⟨v, hv, hvv⟩ := hr.spec_ok
    (w := RealSpec.CloseoutCap.narrow (50000000 * s * Q64 / (p.val * E6))) rfl
  exact ⟨v, hv, hvv.trans (RealSpec.CloseoutCap.narrow_eq_min _)⟩

/-- Outside 6 to 9 decimals the reward cap is refused with `InvalidCollateralProfile` (72). -/
theorem reward_cap_invalid_decimals (h : CapRefines m) (p : Std.U128) {d : Std.U8}
    (hd : d.val < 6 ∨ 9 < d.val) :
    ∃ e, m.liquidation_reward_cap_atoms p d = ok (.Err e) ∧ m.code e = 72 := by
  have hr := h.reward_cap p d
  rw [atomsPayoutFloorWide_err (atomRatioWide_dec (scale_err hd))] at hr
  exact hr.spec_err (c := 72) rfl

/-- For decimals with a scale `s` and a nonzero lower collateral price, the capacity check is
    `sufficient` with the backing's quote value rounded down,
    `⌊backing · p_lo · 10^6 / (s · 2^64)⌋`. -/
theorem sufficient_backing (h : CapRefines m) {g : m.G} {s : m.S} {o : m.O} {d : Std.U8}
    {req : Std.U64} {carried : Bool} {slot : Std.U64} {sc : Nat}
    (hs : collateralScale d.val = .ok sc) (hz : (m.pLo o).val ≠ 0) :
    Interface.Refines m.code (m.closeout_capacity_sufficient_vnext g s o d req carried slot) id
      (RealSpec.CloseoutCap.sufficient ((m.cert s).map m.rdK) (m.marginRev g) (m.solvencyRev s)
        (RealSpec.CloseoutCap.live carried slot.val (m.validUntil s))
        (some ((m.backing g).val * (m.pLo o).val * E6 / (sc * Q64))) (m.badDebt g) req.val) := by
  have hr := h.sufficient g s o d req carried slot
  rw [quoteE6FloorWide_ok (u64_le _) (u128_le _) hs hz] at hr
  exact hr

end

/-! ### The pool fee -/

section
variable {m : Interface.PoolFee.Model}

/-- When the Open fee returns with a nonzero debit: the decimals have a scale `s`, the lower price
    bound is not 0, and the debit is the charge converted at that bound and rounded up. -/
theorem pool_fee_debit_rounds_up (h : FeeRefines m) {a : m.Alloc} {n c : Std.U64}
    {tf ps : Std.U16} {plo phi : Std.U128} {dec : Std.U8} {r : m.Out}
    (hr : m.pool_fee a n c tf ps plo phi dec = ok (.Ok r)) (hd : (m.debit r).val ≠ 0) :
    ∃ s, collateralScale dec.val = .ok s ∧ plo.val ≠ 0 ∧
      (m.feeQuote r).val * s * Q64 ≤ (m.debit r).val * (plo.val * E6) ∧
      (m.debit r).val * (plo.val * E6) < (m.feeQuote r).val * s * Q64 + plo.val * E6 := by
  rcases (h.pool_fee a n c tf ps plo phi dec r hr).1 with h0 | hD
  · exact absurd h0 hd
  · exact debit_answer (u64_lt _) (u128_le _) hD

/-- When the Open fee returns with nonzero protocol atoms: they are the protocol's share of the
    trader fee converted at the upper price bound and rounded down. -/
theorem pool_fee_protocol_rounds_down (h : FeeRefines m) {a : m.Alloc} {n c : Std.U64}
    {tf ps : Std.U16} {plo phi : Std.U128} {dec : Std.U8} {r : m.Out}
    (hr : m.pool_fee a n c tf ps plo phi dec = ok (.Ok r)) (hd : (m.protocol r).val ≠ 0) :
    ∃ s, collateralScale dec.val = .ok s ∧ phi.val ≠ 0 ∧
      (m.protocol r).val * (phi.val * E6) ≤
        n.val * tf.val / 1000000 * ps.val / 10000 * s * Q64 ∧
      n.val * tf.val / 1000000 * ps.val / 10000 * s * Q64 <
        ((m.protocol r).val + 1) * (phi.val * E6) := by
  rcases (h.pool_fee a n c tf ps plo phi dec r hr).2.1 with h0 | ⟨-, hP⟩
  · exact absurd h0 hd
  · exact payout_answer (share_lt n tf ps) (u128_le _) hP

/-- When the Open fee returns with nonzero creator atoms: they are the creator's share of the
    trader fee converted at the upper price bound and rounded down. -/
theorem pool_fee_creator_rounds_down (h : FeeRefines m) {a : m.Alloc} {n c : Std.U64}
    {tf ps : Std.U16} {plo phi : Std.U128} {dec : Std.U8} {r : m.Out}
    (hr : m.pool_fee a n c tf ps plo phi dec = ok (.Ok r)) (hd : (m.creator r).val ≠ 0) :
    ∃ s, collateralScale dec.val = .ok s ∧ phi.val ≠ 0 ∧
      (m.creator r).val * (phi.val * E6) ≤
        n.val * tf.val / 1000000 * (m.creatorShare a).val / 10000 * s * Q64 ∧
      n.val * tf.val / 1000000 * (m.creatorShare a).val / 10000 * s * Q64 <
        ((m.creator r).val + 1) * (phi.val * E6) := by
  rcases (h.pool_fee a n c tf ps plo phi dec r hr).2.2 with h0 | ⟨-, hP⟩
  · exact absurd h0 hd
  · exact payout_answer (share_lt n tf (m.creatorShare a)) (u128_le _) hP

end

end Headline.ConvertCallers
