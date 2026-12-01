/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of the `session` trust scores and status code

Hand specification of the `session` trust scores and status code (programs/engine/src/session.rs,
commit 8f7606dd), as a Lean `module`: the confidence score `confidence` (word for word
`RealSpec.Session.confidence`), the legit score `score` and the status code `statusCode`.
Integers only, nothing extracted.

A hand-written model: `Interface.Session` and `Interface.SessionArith` state the equality of the
extracted functions with it.
-/

@[expose] public section
namespace RealSpec.SessionM

/-- The review flag of the eighth metric (`TRUST_FLAG_UNDER_REVIEW`, bit 1 of its 64-bit
    pattern). -/
def underReview (bits : Nat) : Bool := decide (bits &&& 2 ≠ 0)

/-- `legit_confidence_bps` (session.rs:241) once the review flag test passed and both metrics
    read as non-negative: `n` resolved cycles and `basis` the qualifying basis (quote e6). -/
def confidence (n basis : Nat) : Nat :=
  if n = 0 ∨ basis = 0 then 0
  else min (min (min n (basis / 10000000000) * 500) 4000 + min (basis * 6000 / 250000000000) 6000)
    10000

/-- The confidence is at most 10,000 basis points. -/
theorem confidence_le (n basis : Nat) : confidence n basis ≤ 10000 := by
  unfold confidence
  split
  · omega
  · exact Nat.min_le_right _ _

/-- More resolved cycles never lower the confidence. -/
theorem confidence_mono_n {n n' : Nat} (basis : Nat) (h : n ≤ n') :
    confidence n basis ≤ confidence n' basis := by
  unfold confidence
  split
  · omega
  · rename_i h0
    rw [if_neg (by omega)]
    omega

theorem conf_core_mono (n i i' g g' : Nat) (hi : i ≤ i') (hg : g ≤ g') :
    min (min (min n i * 500) 4000 + min g 6000) 10000 ≤
      min (min (min n i' * 500) 4000 + min g' 6000) 10000 := by
  omega

/-- A larger qualifying basis never lowers the confidence. -/
theorem confidence_mono_basis (n : Nat) {b b' : Nat} (h : b ≤ b') :
    confidence n b ≤ confidence n b' := by
  unfold confidence
  split
  · omega
  · rename_i h0
    rw [if_neg (by omega)]
    exact conf_core_mono _ _ _ _ _ (Nat.div_le_div_right h)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ h))

/-- `legit_score_bps` (session.rs:261) once the review flag test passed, the metrics it reads as
    non-negative are so, and neither the cycle count nor the basis is zero: `basis`, `terminal`
    and `loss` the qualifying basis, terminal value and loss (quote e6), `worst` the worst cycle
    net return (bps), `forced` and `impaired` the forced-liquidation and capital-impairment cycle
    counts. The weights are 10 % preservation, 35 % upside, 25 % loss guard, 20 % tail guard and
    10 % stress guard. -/
def score (basis terminal loss : Nat) (worst : Int) (forced impaired : Nat) : Nat :=
  min ((10 * min (terminal * 10000 / basis) 10000
      + 35 * min (terminal * 10000 / basis - 10000) 10000
      + 25 * (10000 - min (loss * 10000 / basis) 10000)
      + 20 * (10000 - (min (max (-worst) 0) 10000).toNat)
      + 10 * (10000 - min (forced * 1500 + impaired * 750) 6000)) / 100) 10000

/-- The score is at most 10,000 basis points. -/
theorem score_le (basis terminal loss : Nat) (worst : Int) (forced impaired : Nat) :
    score basis terminal loss worst forced impaired ≤ 10000 :=
  Nat.min_le_right _ _

theorem min_div_mono {x y : Nat} (h : x ≤ y) : min (x / 100) 10000 ≤ min (y / 100) 10000 := by
  have h' : x / 100 ≤ y / 100 := Nat.div_le_div_right h
  generalize x / 100 = p at *
  generalize y / 100 = q at *
  omega

theorem score_core_terminal (a b c r r' : Nat) (h : r ≤ r') :
    min ((10 * min r 10000 + 35 * min (r - 10000) 10000 + a + b + c) / 100) 10000 ≤
      min ((10 * min r' 10000 + 35 * min (r' - 10000) 10000 + a + b + c) / 100) 10000 := by
  apply min_div_mono
  have h1 : min r 10000 ≤ min r' 10000 := by omega
  have h2 : min (r - 10000) 10000 ≤ min (r' - 10000) 10000 := by omega
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 10 h1) (Nat.mul_le_mul_left 35 h2)) a) b) c

theorem score_core_loss (a a' b c r r' : Nat) (h : r ≤ r') :
    min ((a + a' + 25 * (10000 - min r' 10000) + b + c) / 100) 10000 ≤
      min ((a + a' + 25 * (10000 - min r 10000) + b + c) / 100) 10000 := by
  omega

theorem score_core_worst (a a' b c x y : Nat) (h : y ≤ x) :
    min ((a + a' + b + 20 * (10000 - x) + c) / 100) 10000 ≤
      min ((a + a' + b + 20 * (10000 - y) + c) / 100) 10000 := by
  omega

theorem score_core_stress (a a' b c s s' : Nat) (h : s ≤ s') :
    min ((a + a' + b + c + 10 * (10000 - min s' 6000)) / 100) 10000 ≤
      min ((a + a' + b + c + 10 * (10000 - min s 6000)) / 100) 10000 := by
  omega

/-- A larger terminal value never lowers the score. -/
theorem score_mono_terminal (basis loss : Nat) (worst : Int) (forced impaired : Nat)
    {t t' : Nat} (h : t ≤ t') :
    score basis t loss worst forced impaired ≤ score basis t' loss worst forced impaired :=
  score_core_terminal _ _ _ _ _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ h))

/-- A larger loss never raises the score. -/
theorem score_anti_loss (basis terminal : Nat) (worst : Int) (forced impaired : Nat)
    {l l' : Nat} (h : l ≤ l') :
    score basis terminal l' worst forced impaired ≤ score basis terminal l worst forced impaired :=
  score_core_loss _ _ _ _ _ _ (Nat.div_le_div_right (Nat.mul_le_mul_right _ h))

/-- A worse (lower) worst cycle return never raises the score. -/
theorem score_mono_worst (basis terminal loss : Nat) (forced impaired : Nat) {w w' : Int}
    (h : w ≤ w') :
    score basis terminal loss w forced impaired ≤ score basis terminal loss w' forced impaired :=
  score_core_worst _ _ _ _ _ _ (Int.toNat_le_toNat (by omega))

/-- More forced liquidations or capital impairments never raise the score. -/
theorem score_anti_stress (basis terminal loss : Nat) (worst : Int) {f f' i i' : Nat}
    (hf : f ≤ f') (hi : i ≤ i') :
    score basis terminal loss worst f' i' ≤ score basis terminal loss worst f i :=
  score_core_stress _ _ _ _ _ _ (Nat.add_le_add (Nat.mul_le_mul_right _ hf)
    (Nat.mul_le_mul_right _ hi))

/-- `legit_status_code` (session.rs:324): 5 when flag bit 2 is set, else 4 for bit 3, else 3 for
    any of bits 0, 1 and 8 (`TRUST_FLAG_SUBTHRESHOLD_ADVERSE_HISTORY_OBSERVED`), else 0 with no
    resolved cycle and 2 otherwise. -/
def statusCode (flags cycles : Nat) : Nat :=
  if flags &&& 4 ≠ 0 then 5
  else if flags &&& 8 ≠ 0 then 4
  else if flags &&& 259 ≠ 0 then 3
  else if cycles = 0 then 0 else 2

/-- `validate_long_lived_limits` (session.rs:170) accepts: no scope bit above the five scope bits
    (`LONG_LIVED_SCOPE_BITS_CEILING` = 31; the mask is its 64-bit complement), a collateral floor of
    at least 1, at most 8 open orders, a position notional of at most 25,000 and a cumulative
    notional of at most 250,000 (quote e6, 10^6 per unit), a loss budget of at most 2,500, at most
    120 actions per window and a window of at least 100 slots. -/
def limitsOk (scope lev orders posN cumN loss window actions : Nat) : Prop :=
  scope &&& 18446744073709551584 = 0 ∧ 1 ≤ lev ∧ orders ≤ 8 ∧ posN ≤ 25000000000 ∧
    cumN ≤ 250000000000 ∧ loss ≤ 2500000000 ∧ actions ≤ 120 ∧ 100 ≤ window

instance (scope lev orders posN cumN loss window actions : Nat) :
    Decidable (limitsOk scope lev orders posN cumN loss window actions) := by
  unfold limitsOk; infer_instance

end RealSpec.SessionM
