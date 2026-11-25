/-
  `percolator/tests/kani.rs` harness 117 with the trade's own bounds derived from its success.
-/
import ColadaEngine.Percolator.Kani.FinalFNl
import ColadaEngine.Percolator.Proofs.TradeCanon12

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- A successful trade had a size within `MAX_POSITION_ABS` (`colada.rs:3004–3008`). -/
theorem execute_trade_size_le {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (h : execute_trade M matcher e l u now o size = .ok e') :
    size.natAbs ≤ MAX_POSITION_ABS := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, _, _, hc, _⟩ := h
  unfold tradeChecks at hc
  obtain ⟨_, _, hc⟩ := ex_bind_ok.mp hc
  split at hc
  · cases hc
  split at hc
  · cases hc
  split at hc
  · cases hc
  split at hc
  · cases hc
  rename_i _ _ h1 h2
  unfold saturating_abs_i128 at h2
  split at h2
  · exact absurd (Or.inr ‹size = I128_MIN›) h1
  · omega

/-- **Harness 117 for every pair of oracle prices and every size, with no hypothesis**: on the
    harness's state, if the opening trade of `size` at `oracle_1` and the closing trade of `−size`
    at `oracle_2` succeed, `canonical_inv` holds after each, the vault still covers capital plus
    insurance, and the two `touch_account` calls leave the state unchanged. The bounds on the
    oracle prices and the size that `kani117` takes are those the trade itself checks
    (`colada.rs:2999–3008`), so they follow from the trades' success. -/
theorem kani117_all :
    ∃ e user lp, h117Setup = some (e, user, lp) ∧ CanonInv 4 e ∧
      ∀ (o1 o2 : Nat) (size : Int) (e1 e2 : RiskEngine),
        execute_trade 4 NoOpMatcher e lp user 100 o1 size = .ok e1 →
        execute_trade 4 NoOpMatcher e1 lp user 100 o2 (-size) = .ok e2 →
        CanonInv 4 e1 ∧ CanonInv 4 e2 ∧ e2.c_tot + e2.insurance_fund.balance ≤ e2.vault ∧
        (∀ e3, Percolator.touch_account 4 e2 user = .ok e3 → e3 = e2) ∧
        (∀ e3, Percolator.touch_account 4 e2 lp = .ok e3 → e3 = e2) := by
  obtain ⟨e, user, lp, hs, hinv, hk⟩ := kani117
  exact ⟨e, user, lp, hs, hinv, fun o1 o2 size e1 e2 h1 h2 =>
    hk o1 o2 size e1 e2 (TradeCanon.execute_trade_oracle_le h1)
      (TradeCanon.execute_trade_oracle_le h2) (execute_trade_size_le h1) h1 h2⟩

end ColadaEngine.Percolator.Kani.FN
