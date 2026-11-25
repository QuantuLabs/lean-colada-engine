/-
  Clauses of the engine's numerical contract (`colada-engine/spec.md`, engine commit 5a45cbd)
  that no earlier theorem stated exactly. Every theorem is about the executable specifications
  of `ColadaEngine/Spec` that the differential test runs against the Rust. Clause ids
  (`Funding.3`, `Reference.4`, …) refer to `docs/SPEC_MAP_SA.md`.
-/
import ColadaEngine.Proofs.Funding
import ColadaEngine.Proofs.Secure
import ColadaEngine.Proofs.Partition
import ColadaEngine.Proofs.Discovery
import ColadaEngine.Proofs.Compose
import ColadaEngine.Spec.Identity

namespace ColadaEngine.SpecMapSA

open ColadaEngine.Lemmas

/-! ## Funding (`funding.rs`) -/

section Funding
open ColadaEngine.Funding

private theorem i64_max_val : I64_MAX = 9223372036854775807 := by decide
private theorem i64_min_val : I64_MIN = -9223372036854775808 := by decide
private theorem i128_max_val : I128_MAX = 170141183460469231731687303715884105727 := by decide
private theorem i128_min_val : I128_MIN = -170141183460469231731687303715884105728 := by decide

/-- Clause Funding.4 (funding.rs:26 `clamp_funding_premium_q32`). A premium below 5 bps in
    absolute value pays no funding at all; any other premium is charged, capped at ±300 bps.
    The Rust's `saturating_abs` (which maps `i64::MIN` to `i64::MAX`) never changes which side
    of the deadband a premium falls on. Hypothesis: the premium is an `i64`, its Rust type. -/
theorem clampPremium_eq (p : Int) (hp : I64_MIN ≤ p ∧ p ≤ I64_MAX) :
    clampPremium p =
      if (p.natAbs : Int) < DEADBAND_Q32 then 0
      else rustClamp p (-MAX_PREMIUM_Q32) MAX_PREMIUM_Q32 := by
  have hD : DEADBAND_Q32 = 2147480 := rate_consts.1
  rw [i64_min_val, i64_max_val] at hp
  have key : ((if p < 0 then min (-p) I64_MAX else p) < DEADBAND_Q32) ↔
      ((p.natAbs : Int) < DEADBAND_Q32) := by
    rw [hD, i64_max_val, Int.min_def]
    rcases Int.natAbs_eq p with h | h <;> split <;> (try split) <;> omega
  simp only [clampPremium, key]

private theorem adj_cases (r d : Int) (hd : d ≠ 0) :
    (r ≠ 0 ∧ ((0 < r) ≠ (0 < d))) ↔ ((r < 0 ∧ 0 < d) ∨ (0 < r ∧ d < 0)) := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases a : 0 < r <;> by_cases b : 0 < d
    · exact absurd (propext ⟨fun _ => b, fun _ => a⟩) h2
    · right; omega
    · left; omega
    · exact absurd (propext ⟨fun x => absurd x a, fun x => absurd x b⟩) h2
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact ⟨by omega, fun e => by have : 0 < r := cast e.symm b; omega⟩
    · exact ⟨by omega, fun e => by have : 0 < d := cast e a; omega⟩

/-- Clause Funding.15, rounding of `div_i128_floor` (funding.rs:141): whenever it returns a
    quotient `q`, `q` is the floor of `n / d` for either sign of the divisor: `q·d` is the
    multiple of `d` just at or below `n` (for `d > 0`) or just at or above it (for `d < 0`).
    No funding settled through it is ever rounded in the payer's favour. -/
theorem divFloor_is_floor (n d q : Int) (h : divFloor n d = .ok q) :
    d ≠ 0 ∧ (0 < d → q * d ≤ n ∧ n < q * d + d) ∧ (d < 0 → n ≤ q * d ∧ q * d + d < n) := by
  unfold divFloor at h
  split at h
  · cases h
  rename_i hd
  dsimp only at h
  have hd0 : d ≠ 0 := fun e => hd (Or.inl e)
  have e := Int.tdiv_mul_add_tmod n d
  have hm : (n.tmod d).natAbs < d.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (Int.natAbs_pos.mpr hd0)
  have ra := Int.natAbs_eq (n.tmod d)
  have da := Int.natAbs_eq d
  refine ⟨hd0, ?_⟩
  split at h
  · rename_i hadj
    rw [adj_cases _ _ hd0] at hadj
    unfold ckI128 at h
    split at h
    · cases h
      rw [Int.sub_mul, Int.one_mul]
      constructor <;> intro hs <;> omega
    · cases h
  · rename_i hadj
    rw [adj_cases _ _ hd0] at hadj
    cases h
    constructor <;> intro hs <;> omega

/-- Clause Funding.15, refusals of `div_i128_floor`: it fails only on a zero divisor and on
    `i128::MIN / -1`; for every other pair of `i128` values it returns a quotient (the floor,
    `divFloor_is_floor`). Hypotheses: `n` and `d` are `i128`, their Rust type. -/
theorem divFloor_ok_iff (n d : Int) (hn : inI128 n) :
    (∃ q, divFloor n d = .ok q) ↔ ¬ (d = 0 ∨ (n = I128_MIN ∧ d = -1)) := by
  constructor
  · rintro ⟨q, h⟩ hbad
    unfold divFloor at h
    rw [if_pos hbad] at h
    cases h
  · intro hgood
    unfold divFloor
    rw [if_neg hgood]
    dsimp only
    have hd0 : d ≠ 0 := fun e => hgood (Or.inl e)
    split
    · rename_i hadj
      -- a nonzero remainder needs `|d| ≥ 2`, so the truncated quotient is at most `|n| / 2`
      have hd2 : 2 ≤ d.natAbs := by
        have hm : (n.tmod d).natAbs = n.natAbs % d.natAbs := Int.natAbs_tmod n d
        have hpos := Int.natAbs_pos.mpr hd0
        have hr : (n.tmod d).natAbs ≠ 0 := by
          intro h0; exact hadj.1 (Int.natAbs_eq_zero.mp h0)
        rcases Nat.lt_or_ge d.natAbs 2 with hl | hl
        · have h1 : d.natAbs = 1 := by omega
          rw [h1, Nat.mod_one] at hm; exact absurd hm hr
        · exact hl
      have hq : (n.tdiv d).natAbs ≤ n.natAbs / 2 := by
        rw [Int.natAbs_tdiv]; exact Nat.div_le_div_left hd2 (by decide)
      have qa := Int.natAbs_eq (n.tdiv d)
      have na := Int.natAbs_eq n
      unfold inI128 at hn
      rw [i128_min_val, i128_max_val] at hn
      refine ⟨n.tdiv d - 1, ?_⟩
      unfold ckI128
      rw [if_pos (by rw [i128_min_val, i128_max_val]; omega)]
    · exact ⟨_, rfl⟩

/-- Clause Funding.15, rounding of `div_i128_trunc_toward_zero` (funding.rs:39): whenever it
    returns `q`, `q·d` lies between zero and `n` (it never overshoots `n` away from zero) and
    misses `n` by less than one divisor: the quotient is truncated toward zero. -/
theorem divTrunc_is_trunc (n d q : Int) (h : divTrunc n d = .ok q) :
    d ≠ 0 ∧ (0 ≤ n → 0 ≤ q * d ∧ q * d ≤ n) ∧ (n ≤ 0 → n ≤ q * d ∧ q * d ≤ 0) ∧
      (n - q * d).natAbs < d.natAbs := by
  unfold divTrunc at h
  split at h
  · cases h
  rename_i hd
  cases h
  have hd0 : d ≠ 0 := fun e => hd (Or.inl e)
  have e := Int.tdiv_mul_add_tmod n d
  have hr : n - n.tdiv d * d = n.tmod d := by omega
  have hm : (n.tmod d).natAbs < d.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (Int.natAbs_pos.mpr hd0)
  have hle : (n.tmod d).natAbs ≤ n.natAbs := by rw [Int.natAbs_tmod]; exact Nat.mod_le _ _
  have na := Int.natAbs_eq n
  refine ⟨hd0, ?_, ?_, by rw [hr]; exact hm⟩
  · intro hn
    have := Int.tmod_nonneg d hn
    have ra := Int.natAbs_eq (n.tmod d)
    have da := Int.natAbs_eq d
    constructor <;> omega
  · intro hn
    have h1 := Int.tmod_nonneg d (Int.neg_nonneg_of_nonpos hn)
    rw [Int.neg_tmod] at h1
    have ra := Int.natAbs_eq (n.tmod d)
    constructor <;> omega

/-- Clause Funding.15, refusals: both divisions refuse exactly a zero divisor and
    `i128::MIN / -1` (the one quotient that does not fit an `i128`). -/
theorem div_refusals (n : Int) :
    divFloor n 0 = .error .overflow ∧ divTrunc n 0 = .error .overflow ∧
      divFloor I128_MIN (-1) = .error .overflow ∧ divTrunc I128_MIN (-1) = .error .overflow := by
  simp [divFloor, divTrunc]

/-- Clause Funding.13 (funding.rs:105 `funding_pnl_for_signed_size_values`, "a long pays when
    the index rises"). When the position's side and the index move agree in sign (a long while
    the index rises, a short while it falls), the settled funding is never a credit, and it is a
    strict debit once the move exceeds the carried dust; in the opposite case it is never a
    debit. Hypothesis: the carry is a `u64` (its Rust type). -/
theorem fundingPnl_direction (size entry current : Int) (carry : Nat) (p : Int) (r : Nat)
    (hc : carry ≤ U64_MAX) (h : fundingPnl size entry current carry = .ok (p, r)) :
    (0 < size * (current - entry) → p ≤ 0 ∧ ((carry : Int) < size * (current - entry) → p < 0)) ∧
      (size * (current - entry) < 0 → 0 ≤ p) := by
  have ex := fundingPnl_exact size entry current carry p r hc h
  have hm : size * entry - size * current = -(size * (current - entry)) := by
    rw [Int.mul_sub]; omega
  rw [hm] at ex
  have hU : (U64_MAX : Int) = 18446744073709551615 := by decide
  have hc' : (carry : Int) ≤ 18446744073709551615 := by rw [← hU]; exact_mod_cast hc
  have hr' : (r : Int) ≤ 18446744073709551615 := by rw [← hU]; exact_mod_cast ex.2
  have e1 := ex.1
  refine ⟨fun hpos => ⟨by omega, fun hlt => by omega⟩, fun hneg => by omega⟩

end Funding

/-! ## Secure reference (`math.rs:518-633`) -/

section Secure
open ColadaEngine.Secure

/-- Clause Reference.1: the constants of the secure reference are the documented values. -/
theorem secure_constants :
    RATE_BPS_PER_HOUR = 200 ∧ STEP_CAP_BPS = 100 ∧ SLOT_MS = 400 ∧ BREAKER_BPS = 500 ∧
      BREAKER_BOTH_SIDES = true ∧ Identity.SECURE_IM_FLOOR_BPS = 5000 ∧
      P_MAX_Q32 = (2 ^ 64 - 1) * 2 ^ 32 ∧ HOUR_MS = 3600000 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem elapsed_key (x : Int) (ds : Nat) :
    min ((max (max I64_MIN (min I64_MAX x)) 0).toNat * 1000) ds =
        min ((max x 0).toNat * 1000) ds ∨
      (360000000 ≤ min ((max (max I64_MIN (min I64_MAX x)) 0).toNat * 1000) ds ∧
        360000000 ≤ min ((max x 0).toNat * 1000) ds) := by
  have m1 : I64_MIN = -9223372036854775808 := by decide
  have m2 : I64_MAX = 9223372036854775807 := by decide
  rw [m1, m2]
  omega

/-- Clause Reference.3 (math.rs:567-569): the movement budget of a step depends on the elapsed
    time `min(max(unix − r.unix, 0)·1000, (slot − r.slot)·400)` ms exactly as documented. The
    Rust's extra `i64` saturation of `unix − r.unix` never changes it: it only bites beyond
    about 292 million years, where the 1 % step cap has long been reached. -/
theorem stepNum_eq_documented (rate : Nat) (r : Reference) (slot : Nat) (unix : Int) :
    stepNum rate r slot unix =
      min (rate * min ((max (unix - r.unix) 0).toNat * 1000) ((slot - r.slot) * SLOT_MS))
        (STEP_CAP_BPS * HOUR_MS) := by
  unfold stepNum
  by_cases hr : rate = 0
  · subst hr; simp
  have hC : STEP_CAP_BPS * HOUR_MS = 360000000 := rfl
  rw [hC]
  rcases elapsed_key (unix - r.unix) ((slot - r.slot) * SLOT_MS) with k | ⟨k1, k2⟩
  · rw [k]
  · have m1 := Nat.le_mul_of_pos_left
      (min ((max (max I64_MIN (min I64_MAX (unix - r.unix))) 0).toNat * 1000)
        ((slot - r.slot) * SLOT_MS)) (Nat.pos_of_ne_zero hr)
    have m2 := Nat.le_mul_of_pos_left
      (min ((max (unix - r.unix) 0).toNat * 1000) ((slot - r.slot) * SLOT_MS))
      (Nat.pos_of_ne_zero hr)
    omega

/-- Clause Reference.5 (math.rs:545 `secure_reference_step`): "at most 2 % per hour and at most
    1 % per step". Whatever the oracle price and the mode, one step moves the reference by at
    most `ref · 200 bps · elapsed / 1 h` (elapsed as documented, `stepNum_eq_documented`) and by
    at most 1 % of the reference. Hypothesis `r.refQ32 ≤ SECURE_P_MAX_Q32`: the documented
    caller obligation (the helpers do not validate it), preserved by every step
    (`referenceStepAt_le_pmax`). -/
theorem referenceStep_move_bounds (r : Reference) (p slot : Nat) (unix : Int) (mode : StepMode)
    (hr : r.refQ32 ≤ P_MAX_Q32) :
    let x := (referenceStep r p slot unix mode).refQ32
    let e := min ((max (unix - r.unix) 0).toNat * 1000) ((slot - r.slot) * SLOT_MS)
    (x - r.refQ32) * (10000 * HOUR_MS) ≤ r.refQ32 * (RATE_BPS_PER_HOUR * e) ∧
      (r.refQ32 - x) * (10000 * HOUR_MS) ≤ r.refQ32 * (RATE_BPS_PER_HOUR * e) ∧
      (x - r.refQ32) * 100 ≤ r.refQ32 ∧ (r.refQ32 - x) * 100 ≤ r.refQ32 := by
  intro x e
  have hw := referenceStepAt_within RATE_BPS_PER_HOUR r p slot unix mode hr
  have hx : x = (referenceStepAt RATE_BPS_PER_HOUR r p slot unix mode).refQ32 := rfl
  rw [← hx] at hw
  have hn := stepNum_eq_documented RATE_BPS_PER_HOUR r slot unix
  have hle : stepNum RATE_BPS_PER_HOUR r slot unix ≤ RATE_BPS_PER_HOUR * e := by
    rw [hn]; exact Nat.min_le_left _ _
  have hcap : stepNum RATE_BPS_PER_HOUR r slot unix ≤ STEP_CAP_BPS * HOUR_MS := by
    rw [hn]; exact Nat.min_le_right _ _
  have hD : stepDelta RATE_BPS_PER_HOUR r slot unix * (10000 * HOUR_MS) ≤
      r.refQ32 * (RATE_BPS_PER_HOUR * e) :=
    Nat.le_trans (Nat.div_mul_le_self _ _) (Nat.mul_le_mul_left _ hle)
  have h1 := delta_cap r.refQ32 _ hcap
  have hd : stepDelta RATE_BPS_PER_HOUR r slot unix =
      r.refQ32 * stepNum RATE_BPS_PER_HOUR r slot unix / (10000 * HOUR_MS) := rfl
  rw [← hd] at h1
  generalize stepDelta RATE_BPS_PER_HOUR r slot unix = d at hw hD h1
  have a1 : x - r.refQ32 ≤ d := by omega
  have a2 : r.refQ32 - x ≤ d := by omega
  exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ a1) hD, Nat.le_trans (Nat.mul_le_mul_right _ a2) hD,
    by omega, by omega⟩

end Secure

/-! ## Collateral (`math.rs:287-458`) -/

section Collateral
open ColadaEngine.Convert

private theorem scale_invalid {d : Nat} (hd : ¬ (6 ≤ d ∧ d ≤ 9)) :
    collateralScale d = .error .invalidDecimals := by
  unfold collateralScale
  split <;> first | rfl | omega

/-- Clause Units.11 ("invalid `d` returns `InvalidDecimals`") for the three decimal-taking
    functions no earlier theorem covered: the margin credit, the displayed impairment bound and
    the final loss partition all refuse decimals outside 6..=9 before anything else. -/
theorem invalidDecimals_rest {d : Nat} (hd : ¬ (6 ≤ d ∧ d ≤ 9)) (a p loss eligible : Nat)
    (pr : PriceBoundsQ64) :
    creditedQuoteE6Wide a p d = .error .invalidDecimals ∧
      displayedSubatomImpairmentBoundQuoteE6 pr d = .error .invalidDecimals ∧
      finalDebitPartition loss pr d eligible = .error .invalidDecimals := by
  have hs := scale_invalid hd
  refine ⟨?_, ?_, ?_⟩
  · unfold creditedQuoteE6Wide quoteE6FloorWide; rw [hs]; rfl
  · unfold displayedSubatomImpairmentBoundQuoteE6; rw [hs]; rfl
  · unfold finalDebitPartition; rw [hs]; rfl

/-- Clause Units.12 ("a zero price returns `ZeroPrice`") for the margin credit: a zero low
    price never credits margin, it is refused. -/
theorem creditedQuoteE6Wide_zero_price {d s a : Nat} (hs : collateralScale d = .ok s) :
    creditedQuoteE6Wide a 0 d = .error .zeroPrice := by
  unfold creditedQuoteE6Wide quoteE6FloorWide; rw [hs]; rfl

/-- Clause Collateral.14 (math.rs:412 `final_debit_partition`): when the eligible atoms cannot
    pay the whole loss, every eligible atom is debited and the covered loss is exactly
    `min(quote_e6_floor_wide(eligible, p_lo, d), loss)`, the value of those atoms rounded down
    and never more than the loss; the rest is uncovered. Hypotheses: `loss` and `eligible` are
    `u64` and `p_lo` is `u128` (their Rust types). -/
theorem finalDebitPartition_short_covered {loss d eligible : Nat} {pr : PriceBoundsQ64}
    {r : FinalDebitPartition} (h : finalDebitPartition loss pr d eligible = .ok r)
    (hl : loss ≤ U64_MAX) (he : eligible ≤ U64_MAX) (hp : pr.pLo ≤ U128_MAX)
    (hshort : eligible < r.theoreticalDebitAtomsWide) :
    r.debitedAtoms = eligible ∧
      ∃ v, quoteE6FloorWide eligible pr.pLo d = .ok v ∧ r.coveredLossQuoteE6 = min v loss ∧
        r.coveredLossQuoteE6 + r.uncoveredLossQuoteE6 = loss := by
  obtain ⟨s, hs, hp0, _, hc⟩ := finalDebitPartition_ok h
  rcases hc with ⟨hle, _⟩ | ⟨_, hdeb, hcov, hunc⟩
  · omega
  · refine ⟨hdeb, _, quoteE6FloorWide_eval hs hp0 he hp, ?_, finalDebitPartition_conserves h⟩
    rw [hcov, capQuoteWide_eq_min hl]

end Collateral

/-! ## Composition (`math.rs:221`) -/

/-- Clause Arithmetic.12 and the exact form of clause Units.12 for `compose_confidence_bps`:
    a zero point or a zero lower bound is refused with `InvertedPriceBounds` (the variant of
    every band violation), never with `ZeroPrice`. -/
theorem composeConfidenceBps_zero (p l u : Nat) :
    Compose.composeConfidenceBps 0 l u = .error .invertedPriceBounds ∧
      Compose.composeConfidenceBps p 0 u = .error .invertedPriceBounds := by
  constructor <;> simp [Compose.composeConfidenceBps] <;> rfl

/-! ## Supports (`discovery.rs:109`) -/

/-- Clause Discovery.16 (`overlap`): a nonempty list of legs that are all current points has the
    point tag as common support; the empty list has no support (`None`). -/
theorem overlap_all_points (legs : List (Support × Bool)) (hne : legs ≠ [])
    (hp : ∀ leg ∈ legs, leg.1 = POINT) : overlap legs = .ok POINT := by
  have hf : legs.filter (fun leg => leg.1 != POINT) = [] := by
    rw [List.filter_eq_nil_iff]
    intro leg hl
    simp [hp leg hl]
  unfold overlap
  simp only [hf, List.length_nil]
  have : legs.isEmpty = false := by cases legs <;> simp_all
  simp [this]

theorem overlap_nil : overlap [] = .ok none := rfl

end ColadaEngine.SpecMapSA
