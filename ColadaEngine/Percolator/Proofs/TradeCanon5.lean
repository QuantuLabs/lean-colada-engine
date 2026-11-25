/-
  `execute_trade` (`colada.rs:2978`) keeps Kani's `canonical_inv` (`kani.rs:441`, `CanonInv`).
-/
import ColadaEngine.Percolator.Proofs.TradeCanon4

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

/-- A fill writes no reserve and frees no slot. -/
theorem tradeFill_sameRes {M : Nat} {e e' : RiskEngine} {l u now o px : Nat} {x : Int}
    (h : tradeFill M e l u now o px x = .ok e') : SameRes e e' := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨es, una, lna⟩, hs, fee, _, g, _, _, _, ec, hc, ha⟩ := h
  exact ((tradeSettle_sameRes hs).trans (tradeCommit_sameRes hc)).trans (tradeAfter_sameRes ha)

/-- A successful trade had both traders in used slots (`colada.rs:2995`). -/
theorem execute_trade_used {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (h : execute_trade M matcher e l u now o size = .ok e') :
    is_used M e l = true ∧ is_used M e u = true ∧ u ≠ l := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, _⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  obtain ⟨hl, hu, _⟩ := TradeInv.tradeChecks_used hc
  exact ⟨hl, hu, (tradeChecks_ok hc).2.2.1⟩

/-- **A trade keeps the per-account invariant** (`colada.rs:2978`, Kani `inv_per_account`,
    `kani.rs:373`): after a successful `execute_trade` every used account still has its reserve
    covered by its positive PnL, no PnL or position at `i128::MIN`, and a warmup slope below
    `u128::MAX`. Accounts other than the two traders are untouched; each trader ends with a PnL in
    `[0, 2^127)` (its loss is settled), a position bounded by `MAX_POSITION_ABS` and a freshly
    computed slope.
    Hypotheses: `hinv` — `canonical_inv` before; `hres` — `TradeReserveOk` for the fill the matcher
    returns (on the engine after the slot update, `colada.rs:2990`). -/
theorem execute_trade_perAccount {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (hinv : CanonInv M e)
    (hres : ∀ ex : TradeExecution, matcher (Local.acc e l).matcher_program
      (Local.acc e l).matcher_context (Local.acc e l).account_id o size = .ok ex →
      TradeReserveOk M { e with current_slot := now } l u now o ex.price ex.size)
    (h : execute_trade M matcher e l u now o size = .ok e') : PerAccountInv M e' := by
  have hfr := (Kani.Part1P3.execute_trade_frame hinv.1.2.2.2.1 h).1
  have hinv1 : SlabInv M { e with current_slot := now } := hinv.1
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, hx, b, _, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  obtain ⟨_, _, hul, _⟩ := tradeChecks_ok hc
  obtain ⟨hl, hu, _⟩ := TradeInv.tradeChecks_used hc
  cases b with
  | false =>
    simp only [Bool.not_false, ite_true] at h
    cases h
    exact hinv.2.2
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    have hpa := tradeFill_pa hinv1 hl hu hul (hres x hx) h
    have hU : e'.used = e.used := (tradeFill_sameRes h).used
    intro j hj
    have hj' : is_used M e j = true := by
      unfold Percolator.is_used at hj ⊢; rw [hU] at hj; exact hj
    rw [← Kani.tl_acc_eq]
    by_cases hju : j = u
    · subst hju; exact hpa.1
    by_cases hjl : j = l
    · subst hjl; exact hpa.2
    rw [hfr j hju hjl, Kani.tl_acc_eq]
    exact hinv.2.2 j hj'

/-- **A trade keeps Kani's `canonical_inv`** (`colada.rs:2978`, `kani.rs:441`): after a successful
    `execute_trade` — no fill, or a fill at any price and size the matcher returns — the aggregates
    are still the exact sums over the used slots, the vault still covers capital plus insurance,
    the free list, account cap and cursors are intact, and every used account satisfies the
    per-account invariant.
    Hypotheses: `hinv` — `canonical_inv` before; `hns` — `NoSat` (no `u128` sum of the trade
    saturates, `TradeInv.NoSat`); `hres` — `TradeReserveOk` (each trader's reserve is covered by
    the PnL the fill writes; `tradeReserveOk_of_zero` when both reserves are 0). PA2 of the two
    traders, a hypothesis of `TradeInv.execute_trade_slab`, comes from `hinv`. -/
theorem execute_trade_canon {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (hinv : CanonInv M e)
    (hns : ∀ ex : TradeExecution, matcher (Local.acc e l).matcher_program
      (Local.acc e l).matcher_context (Local.acc e l).account_id o size = .ok ex →
      TradeInv.NoSat M { e with current_slot := now } l u now o ex.price ex.size)
    (hres : ∀ ex : TradeExecution, matcher (Local.acc e l).matcher_program
      (Local.acc e l).matcher_context (Local.acc e l).account_id o size = .ok ex →
      TradeReserveOk M { e with current_slot := now } l u now o ex.price ex.size)
    (h : execute_trade M matcher e l u now o size = .ok e') : CanonInv M e' := by
  obtain ⟨hl, hu, _⟩ := execute_trade_used h
  have hpos : (acct e u).position_size ≠ I128_MIN ∧ (acct e l).position_size ≠ I128_MIN :=
    ⟨(hinv.2.2 u hu).2.2.1, (hinv.2.2 l hl).2.2.1⟩
  exact ⟨TradeInv.execute_trade_slab hinv.1 hpos hns h,
    TradeInv.execute_trade_crankBounds hinv.2.1 h, execute_trade_perAccount hinv hres h⟩

/-- `execute_trade_canon` when neither trader holds a reserve (every Kani trade harness): only
    `NoSat` remains. -/
theorem execute_trade_canon_noReserve {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (hinv : CanonInv M e)
    (hru : (acct e u).reserved_pnl = 0) (hrl : (acct e l).reserved_pnl = 0)
    (hns : ∀ ex : TradeExecution, matcher (Local.acc e l).matcher_program
      (Local.acc e l).matcher_context (Local.acc e l).account_id o size = .ok ex →
      TradeInv.NoSat M { e with current_slot := now } l u now o ex.price ex.size)
    (h : execute_trade M matcher e l u now o size = .ok e') : CanonInv M e' :=
  execute_trade_canon hinv hns (fun _ _ => tradeReserveOk_of_zero hru hrl) h

end ColadaEngine.Percolator.TradeCanon
