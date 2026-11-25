/-
  A trade through `NoOpMatcher` (fill at the oracle price) between two traders whose funding is
  settled keeps Kani's `canonical_inv`, with every hypothesis stated on the input.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon9
import ColadaEngine.Percolator.Proofs.TradeCanon5
import ColadaEngine.Percolator.Proofs.TradeInvNoSat

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

/-- A successful trade had an oracle price within `MAX_ORACLE_PRICE` (`colada.rs:2999`). -/
theorem execute_trade_oracle_le {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (h : execute_trade M matcher e l u now o size = .ok e') :
    o ≤ MAX_ORACLE_PRICE := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, _, _, hc, _⟩ := h
  unfold tradeChecks at hc
  obtain ⟨_, _, hc⟩ := ex_bind_ok.mp hc
  split at hc
  · cases hc
  split at hc
  · cases hc
  rename_i hn
  omega

/-- **A trade at the oracle price between two traders with settled funding cannot break the
    canonical invariant** (`colada.rs:2978` through `NoOpMatcher`, the fill Kani's harnesses use):
    if the engine satisfies `canonical_inv` before, it satisfies it after — the vault still covers
    every unit of capital and insurance, the aggregates still match the accounts, and every
    account keeps its reserve covered. The closing trade realises the mark PnL
    `(oracle − entry)·position / 10^6` on both sides.
    Hypotheses, all on the input:
    `hM` — the slab is small enough that `(M + 2)·MAX_POSITION_ABS` fits in `u128` (true for every
    deployed `MAX_ACCOUNTS`);
    `hru`, `hrl` — neither trader holds a reserve (`reserved_pnl = 0`; for a non-zero reserve use
    `execute_trade_canon` with `TradeReserveOk`);
    `hsu`, `hsl` — both traders' funding snapshots equal the global index (true after any trade or
    touch, `colada.rs:2523`);
    `hb` — every used position is within `MAX_POSITION_ABS` (enforced on every new position,
    `colada.rs:3146`);
    `heu`, `hel` — both entry prices within `MAX_ORACLE_PRICE` (an entry price is an oracle price
    the trade checked, `colada.rs:2999`);
    `hroom` — the positive-PnL aggregate stays below `2^127` with room for both traders' positive
    PnL and mark PnL (no saturation, `TradeInv.NoSat`). -/
theorem execute_trade_noop_settled_canon {M : Nat} {e e' : RiskEngine} {l u now o : Nat}
    {size : Int} (hinv : CanonInv M e) (hM : (M + 2) * MAX_POSITION_ABS ≤ U128_MAX)
    (hru : (acct e u).reserved_pnl = 0) (hrl : (acct e l).reserved_pnl = 0)
    (hsu : (Local.acc e u).funding_index = e.funding_index_qpb_e6)
    (hsl : (Local.acc e l).funding_index = e.funding_index_qpb_e6)
    (hb : ∀ j, is_used M e j = true → (acct e j).position_size.natAbs ≤ MAX_POSITION_ABS)
    (heu : (Local.acc e u).entry_price ≤ MAX_ORACLE_PRICE)
    (hel : (Local.acc e l).entry_price ≤ MAX_ORACLE_PRICE)
    (hroom : e.pnl_pos_tot + 2 * (clamp_pos_i128 (Local.acc e u).pnl +
      clamp_pos_i128 (Local.acc e l).pnl +
      ((o : Int) - (Local.acc e u).entry_price).natAbs * (Local.acc e u).position_size.natAbs +
      ((o : Int) - (Local.acc e l).entry_price).natAbs * (Local.acc e l).position_size.natAbs) <
        2 ^ 127)
    (h : execute_trade M NoOpMatcher e l u now o size = .ok e') : CanonInv M e' := by
  have hMs : e.accounts.size = M := hinv.1.2.2.2.1
  obtain ⟨hlu, huu, hul⟩ := execute_trade_used h
  have hu4 := is_used_lt huu
  have hl4 := is_used_lt hlu
  have ho := execute_trade_oracle_le h
  have hoi := TradeInv.noSat_oi_of_bounds hinv.1.1 hb hM
  have hpu := hb u huu
  have hpl := hb l hlu
  rw [← Kani.tl_acc_eq] at hpu hpl
  refine execute_trade_canon_noReserve hinv hru hrl (fun ex hx => ?_) h
  unfold NoOpMatcher at hx
  cases hx
  exact noSat_settled_at_oracle (e := { e with current_slot := now }) hul
    (by show u < e.accounts.size; omega) (by show l < e.accounts.size; omega) hsu hsl hpu hpl
    heu hel ho hroom hoi

end ColadaEngine.Percolator.TradeCanon
