/-
  Conservation through trade → funding-rate update → `accrue_funding` → `touch_account_full`
  (the conservation assertion of harness 145, `kani.rs:7682`).
-/
import ColadaEngine.Percolator.Kani.FinalFOc
import ColadaEngine.Percolator.Kani.Part3c

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani ColadaEngine.Percolator.TradeInv

/-- A successful full settlement (`colada.rs:2604`) was run on a used slot: its first step,
    `touch_account`, refuses any other. -/
theorem touch_full_used {M : Nat} {e e' : RiskEngine} {i now o : Nat}
    (h : Local.touch_account_full M e i now o = .ok e') : is_used M e i = true := by
  unfold Local.touch_account_full at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, _⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  exact (FS.touch_account_shape h2).1

/-- The single-account conservation facts (`CP`: conservation, the account's capital inside
    `c_tot`, its positive PnL inside `pnl_pos_tot`, its PnL an `i128`) hold for every used slot of
    a state with the slab invariant. `hmax` is the `i128` type of the PnL field. -/
theorem cp_of_slab {M : Nat} {e : RiskEngine} {i : Nat} (hs : SlabInv M e)
    (hu : is_used M e i = true) (hmax : (acct e i).pnl ≤ I128_MAX) : CP e i := by
  have hv := hs.2.2.2.2.2.2
  refine ⟨⟨hs.2.1, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [tl_acc_eq]; exact cap_le_c_tot hs.1 hu
  · unfold U128_MAX at hv; omega
  · rw [tl_acc_eq, posPart_eq_clamp, hs.1.2.1]
    exact le_slotSum M e i (fun a => clamp_pos_i128 a.pnl) hu
  · rw [tl_acc_eq]; exact hmax

/-- **Harness 145, conservation assertion** (`proof_lifecycle_trade_then_touch_full_conservation`,
    `kani.rs:7682`): after a successful trade, a funding-rate update, a funding accrual at any
    oracle price and the full settlement of the user (funding, mark, warmup, maintenance fee, loss
    and profit settlement), the vault still covers all capital plus the insurance fund.
    Hypotheses: those of `execute_trade_conserved` (`hinv`, `hpos`, `hns`); `hmax`, the user's PnL
    after the trade is an `i128` (its Rust type; `tradeCommit` writes it from a checked `i128`
    sum). No bound on the oracle price, the funding rate, or the slots. -/
theorem trade_accrue_touch_full_conserved {M : Nat} {matcher : MatchingEngine}
    {e e1 e2 e3 e4 : RiskEngine} {l u now o t o2 : Nat} {size r : Int} (hinv : SlabInv M e)
    (hpos : (acct e u).position_size ≠ I128_MIN ∧ (acct e l).position_size ≠ I128_MIN)
    (hns : ∀ ex : TradeExecution, matcher (Local.acc e l).matcher_program
      (Local.acc e l).matcher_context (Local.acc e l).account_id o size = .ok ex →
      NoSat M { e with current_slot := now } l u now o ex.price ex.size)
    (h : execute_trade M matcher e l u now o size = .ok e1)
    (hmax : (acct e1 u).pnl ≤ I128_MAX)
    (hr : set_funding_rate_for_next_interval e1 r = .ok e2)
    (ha : accrue_funding e2 t o2 = .ok e3)
    (ht : Local.touch_account_full M e3 u t o2 = .ok e4) :
    Conserved e4 ∧ conservationFast e4 = true := by
  have hs1 := execute_trade_slab hinv hpos hns h
  unfold set_funding_rate_for_next_interval at hr
  split at hr
  · cases hr
  cases hr
  obtain ⟨fi, he3⟩ := accrue_funding_shape ha
  have hu1 : is_used M e1 u = true := by
    have hu3 := touch_full_used ht
    rw [he3] at hu3; exact hu3
  have h1 := cp_of_slab hs1 hu1 hmax
  have hcp : CP e3 u := by
    rw [he3]; exact ⟨⟨h1.1.1, h1.1.2, h1.1.3⟩, ⟨h1.2.1, h1.2.2⟩⟩
  have hc := (touch_account_full_consAt hcp ht).cons
  exact ⟨hc, conservationFast_of_conserved hc⟩

/-- **`NoSat` for every `NoOpMatcher` fill between flat traders** (the opening trade of harnesses
    80, 81, 125, 126, 145–147): the matcher fills the requested size at the oracle price, so
    `noSat_flat_oracle` applies. Hypotheses as in `noSat_flat_oracle`. -/
theorem noSat_noOp_flat {M : Nat} {e : RiskEngine} {l u now o : Nat} {size : Int}
    (ha : AggregatesExact M e) (hu : is_used M e u = true) (hl : is_used M e l = true)
    (hul : u ≠ l) (hfu : (acct e u).position_size = 0) (hfl : (acct e l).position_size = 0)
    (hb : ∀ j, is_used M e j = true → (acct e j).position_size.natAbs ≤ MAX_POSITION_ABS)
    (hM : (M + 2) * MAX_POSITION_ABS ≤ U128_MAX) (hroom : 2 * e.pnl_pos_tot < 2 ^ 127) :
    ∀ ex : TradeExecution, NoOpMatcher (Local.acc e l).matcher_program
      (Local.acc e l).matcher_context (Local.acc e l).account_id o size = .ok ex →
      NoSat M { e with current_slot := now } l u now o ex.price ex.size := by
  intro ex hex
  simp only [NoOpMatcher, Except.ok.injEq] at hex
  subst hex
  exact noSat_flat_oracle (e := { e with current_slot := now }) ha hu hl hul hfu hfl hb hM hroom

/-- **Harness 145, conservation assertion, for the harness's shape** (`kani.rs:7682`): the
    opening trade is a `NoOpMatcher` fill between flat traders; then funding rate, accrual at any
    `oracle_2` and any rate, and the user's full settlement leave `c_tot + insurance ≤ vault`
    (Kani's `conservation_fast_no_funding`). Hypotheses: `hinv` (Kani asserts `canonical_inv`
    after the deposits, which contains it), `hfu`/`hfl` (fresh accounts), `hb`/`hM` (open-interest
    room, all positions 0 and `MAX_ACCOUNTS = 4` in the harness), `hroom` (the harness's
    `pnl_pos_tot` is 0), `hmax` (the `i128` type of the PnL field). -/
theorem harness145_conservation {M : Nat} {e e1 e2 e3 e4 : RiskEngine} {l u now o t o2 : Nat}
    {size r : Int} (hinv : SlabInv M e) (hfu : (acct e u).position_size = 0)
    (hfl : (acct e l).position_size = 0)
    (hb : ∀ j, is_used M e j = true → (acct e j).position_size.natAbs ≤ MAX_POSITION_ABS)
    (hM : (M + 2) * MAX_POSITION_ABS ≤ U128_MAX) (hroom : 2 * e.pnl_pos_tot < 2 ^ 127)
    (h : execute_trade M NoOpMatcher e l u now o size = .ok e1)
    (hmax : (acct e1 u).pnl ≤ I128_MAX)
    (hr : set_funding_rate_for_next_interval e1 r = .ok e2)
    (ha : accrue_funding e2 t o2 = .ok e3)
    (ht : Local.touch_account_full M e3 u t o2 = .ok e4) :
    Conserved e4 ∧ conservationFast e4 = true := by
  obtain ⟨hl, hu, hul⟩ := execute_trade_checks h
  exact trade_accrue_touch_full_conserved hinv ⟨by rw [hfu]; decide, by rw [hfl]; decide⟩
    (noSat_noOp_flat hinv.1 hu hl hul hfu hfl hb hM hroom) h hmax hr ha ht

end ColadaEngine.Percolator.FO
