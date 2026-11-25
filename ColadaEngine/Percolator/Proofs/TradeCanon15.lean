/-
  `TradeReserveOk` is necessary for `canonical_inv` after a trade that fills.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon14
import ColadaEngine.Percolator.Proofs.TradeCanon5

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

/-- **A trade that fills and leaves every account's reserve covered had both traders' reserves
    covered by the PnL its commit wrote** (`colada.rs:2978`): if `canonical_inv` holds before and
    the per-account part (Kani's `inv_per_account`, `kani.rs:373`) holds after a successful
    `execute_trade` whose matcher returned `ex` and whose validation decided to fill, then the
    fill's settlement and legs wrote, for each trader, a PnL whose positive part covers its
    `reserved_pnl`. With `execute_trade_canon` this makes `TradeReserveOk` exact: it is the
    condition, for the fill that happens, under which the trade keeps `canonical_inv`.
    Hypotheses: `hinv` `canonical_inv` before; `hx` the matcher's result; `hv` the validation's
    decision to fill (`colada.rs:3046–3074`). -/
theorem execute_trade_reserve_necessary {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} {ex : TradeExecution} (hinv : CanonInv M e)
    (h : execute_trade M matcher e l u now o size = .ok e')
    (hx : matcher (Local.acc e l).matcher_program (Local.acc e l).matcher_context
      (Local.acc e l).account_id o size = .ok ex)
    (hv : validateExecution { e with current_slot := now } o size ex = .ok true)
    (hpa : PerAccountInv M e') :
    ∃ es una lna fee g,
      tradeSettle M { e with current_slot := now } l u now o = .ok (es, una, lna) ∧
      tradeLegs (Local.acc es u) (Local.acc es l) o ex.price fee ex.size = .ok g ∧
      (acct e u).reserved_pnl ≤ clamp_pos_i128 g.new_user_pnl ∧
      (acct e l).reserved_pnl ≤ clamp_pos_i128 g.new_lp_pnl := by
  have hinv1 : SlabInv M { e with current_slot := now } := hinv.1
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, hx', b, hb, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  have hxe : x = ex := by
    have := hx'.symm.trans hx
    cases this; rfl
  subst hxe
  have hbt : b = true := by
    have := hb.symm.trans hv
    cases this; rfl
  subst hbt
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  obtain ⟨_, _, hul, _⟩ := tradeChecks_ok hc
  obtain ⟨hl, hu, _⟩ := TradeInv.tradeChecks_used hc
  have hU : e'.used = e.used := (tradeFill_sameRes h).used
  have hu' : is_used M e' u = true := by
    unfold Percolator.is_used at hu ⊢; rw [hU]; exact hu
  have hl' : is_used M e' l = true := by
    unfold Percolator.is_used at hl ⊢; rw [hU]; exact hl
  have pu := hpa u hu'
  have pl := hpa l hl'
  rw [← Kani.tl_acc_eq] at pu pl
  exact tradeFill_reserve_necessary hinv1 hl hu hul h pu pl

end ColadaEngine.Percolator.TradeCanon
