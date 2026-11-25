/-
  Harness 81 (`proof_execute_trade_margin_enforcement`, `kani.rs:4036`) end to end.
-/
import ColadaEngine.Percolator.Kani.FinalFOh

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator

/-- A trade that opens a position from flat increases risk (`colada.rs:3280–3291`): the margin
    the check requires is the initial margin. -/
theorem risk_from_zero {x : Int} (hx : x ≠ 0) : tradeRiskIncreasing 0 x = true := by
  unfold tradeRiskIncreasing saturating_abs_i128
  have h0 : ¬ ((0 : Int) = I128_MIN) := by unfold I128_MIN; omega
  rw [if_neg h0]
  have hp := Int.natAbs_pos.mpr hx
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  left
  split
  · unfold I128_MAX; simp
  · simp only [Int.natAbs_zero, Int.natCast_zero]; omega

/-- **Harness 81, end to end** (`proof_execute_trade_margin_enforcement`, `kani.rs:4036`): after a
    successful `NoOpMatcher` trade (a fill at the oracle price) between two flat traders with PnL
    0, each side that holds a position is strictly above initial margin on the committed state,
    measured as the harness measures it (`is_above_margin_bps_mtm`, `colada.rs:2924`, at the
    oracle price, with the engine's `initial_margin_bps`). The margin check of the trade
    (`tradeMarginChecks_iff`) is made on the pre-commit equity; the committed equity is never
    below it: the PnL stays 0 through the after-commit phase, the entry price is the oracle (mark
    0), the fee credits only rise by the fee, and the capital the check used is the capital
    committed. Hypotheses: `hsz`, the slab has `M` slots (`SlabInv`); `hfu`, `hfl`, `hpu`, `hpl`,
    fresh accounts (no position, PnL 0; the harness's accounts); `hfc`, every fee-credit field is
    an `i128` (its Rust type). Every value of the harness's size and price is covered, and every
    capital. -/
theorem harness81 {M : Nat} {e e' : RiskEngine} {l u now o : Nat} {size : Int}
    (hsz : e.accounts.size = M)
    (hfu : (acct e u).position_size = 0) (hfl : (acct e l).position_size = 0)
    (hpu : (acct e u).pnl = 0) (hpl : (acct e l).pnl = 0) (hfc : FcOk e)
    (h : execute_trade M NoOpMatcher e l u now o size = .ok e') :
    ((acct e' u).position_size ≠ 0 →
      is_above_margin_bps_mtm e' (acct e' u) o e'.params.initial_margin_bps = true) ∧
    ((acct e' l).position_size ≠ 0 →
      is_above_margin_bps_mtm e' (acct e' l) o e'.params.initial_margin_bps = true) := by
  rw [← Kani.tl_acc_eq] at hfu hfl hpu hpl ⊢
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, hx, b, _, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  obtain ⟨hlM, huM, hul, _⟩ := tradeChecks_ok hc
  simp only [NoOpMatcher, Except.ok.injEq] at hx
  subst hx
  cases b with
  | false =>
    simp only [Bool.not_false, ite_true] at h
    cases h
    exact ⟨fun hne => absurd hfu hne, fun hne => absurd hfl hne⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    unfold tradeFill at h
    simp only [ex_bind_ok] at h
    obtain ⟨⟨es, una, lna⟩, hs, fee, hf, g, hg, _, hm, ec, hcm, ha⟩ := h
    have sp := tradeSettle_samePos hs
    have q := tradeSettle_flat (e := { e with current_slot := now }) hfu hfl hs
    have fcs := tradeSettle_flat_fcOk (e := { e with current_slot := now }) hfu hfl hs hfc
    have hu' : u < es.accounts.size := by rw [sp.size]; show u < e.accounts.size; omega
    have hl' : l < es.accounts.size := by rw [sp.size]; show l < e.accounts.size; omega
    have pus : (Local.acc es u).pnl = 0 := by rw [q.2 u]; exact hpu
    have pls : (Local.acc es l).pnl = 0 := by rw [q.2 l]; exact hpl
    have zus : (Local.acc es u).position_size = 0 := by rw [sp.pos u]; exact hfu
    have zls : (Local.acc es l).position_size = 0 := by rw [sp.pos l]; exact hfl
    obtain ⟨gu, gl, _⟩ := Kani.tradeLegs_pnl hg
    rw [Kani.trade_pnl_at_oracle, pus, Int.add_zero] at gu
    rw [Kani.trade_pnl_at_oracle, pls, Int.sub_zero] at gl
    obtain ⟨gpu, gpl, _⟩ := tradeLegs_ok hg
    obtain ⟨mu, ml⟩ := (tradeMarginChecks_iff.1.mp hm)
    obtain ⟨cpar, cuc, cup, cupos, cue, cufc, clc, clp, clpos, cle, clfc⟩ :=
      tradeCommit_accs hul hu' hl' hcm
    have sm := tradeAfter_sameMF (by rw [cup, gu]) (by rw [clp, gl]) ha
    have hfee := Kani.tradeFee_lt hf
    obtain ⟨fcle, _⟩ := Kani.tradeCommit_fee_credits hul hu' hfee (fcs u).2 hcm
    have hpar : e'.params = es.params := sm.1.trans cpar
    obtain ⟨auc, aup, aupos, aue, aufc⟩ := sm.2 u
    obtain ⟨alc, alp, alpos, ale, alfc⟩ := sm.2 l
    refine ⟨fun hne => ?_, fun hne => ?_⟩
    · rw [aupos, cupos] at hne
      have hm1 := mu hne
      rw [zus] at hm1
      unfold tradeMarginRequired at hm1
      rw [risk_from_zero hne] at hm1
      simp only [ite_true] at hm1
      rw [gu] at hm1
      have hle := side_le (h := tradeHaircutOf es (Local.acc es u) (Local.acc es l) g)
        (cap := g.new_user_capital) (feeDebt_anti (fcs u).1 fcle)
      unfold is_above_margin_bps_mtm
      rw [equity_mtm_zero (by rw [aup, cup, gu]) (by rw [aue, cue]), hpar, aupos, cupos, auc, cuc,
        aufc]
      simp only [decide_eq_true_eq]
      exact Nat.lt_of_lt_of_le hm1 hle
    · rw [alpos, clpos] at hne
      have hm1 := ml hne
      rw [zls] at hm1
      unfold tradeMarginRequired at hm1
      rw [risk_from_zero hne] at hm1
      simp only [ite_true] at hm1
      rw [gl] at hm1
      have hle := side_le (h := tradeHaircutOf es (Local.acc es u) (Local.acc es l) g)
        (cap := (Local.acc es l).capital) (fc := (Local.acc es l).fee_credits)
        (fc' := (Local.acc es l).fee_credits) (Nat.le_refl _)
      unfold is_above_margin_bps_mtm
      rw [equity_mtm_zero (by rw [alp, clp, gl]) (by rw [ale, cle]), hpar, alpos, clpos, alc, clc,
        alfc, clfc]
      simp only [decide_eq_true_eq]
      exact Nat.lt_of_lt_of_le hm1 hle

end ColadaEngine.Percolator.FO
