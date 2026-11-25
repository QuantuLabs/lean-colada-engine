/-
  Spot checks and theorems for `percolator/src/colada.rs` lines 2676–3692
  (deposits, withdrawals, trading, utilities).
-/
import ColadaEngine.Percolator.Vault

namespace ColadaEngine.Percolator
open Local

/-! ## Spot checks

A consistent version of the first phases of `tests/amm_tests.rs`
`test_e2e_complete_user_journey` (`default_params`, after `sanitize_params`: staleness window
`min(u64::MAX, 100 − 1) = 99`), at `MAX_ACCOUNTS = 4`. Slot 0 = LP (capital 100 000),
slot 1 = Alice (10 000), slot 2 = Bob (15 000); insurance 50 000; vault = 175 000 = Σ capital +
insurance. Expected values are computed by hand from the Rust. -/

/-- `default_params` of `tests/amm_tests.rs` after `sanitize_params`, `max_accounts` clamped to 4. -/
def demoParams : RiskParams where
  warmup_period_slots := 100
  maintenance_margin_bps := 500
  initial_margin_bps := 1000
  trading_fee_bps := 10
  max_accounts := 4
  max_exec_deviation_bps := 1000
  new_account_fee := 0
  risk_reduction_threshold := 0
  maintenance_fee_per_slot := 0
  max_crank_staleness_slots := 99
  max_funding_rate_bps_per_slot := 100
  liquidation_fee_bps := 50
  liquidation_fee_cap := 100000
  liquidation_buffer_bps := 100
  min_liquidation_abs := 100000

def demoAccount (id kind capital : Nat) : Account :=
  { empty_account with account_id := id, kind := kind, capital := capital }

def demoEngine : RiskEngine where
  vault := 175000
  insurance_fund := { balance := 50000, fee_revenue := 0 }
  params := demoParams
  current_slot := 0
  funding_index_qpb_e6 := 0
  last_funding_slot := 0
  funding_rate_bps_per_slot_last := 0
  last_crank_slot := 0
  max_crank_staleness_slots := 99
  total_open_interest := 0
  c_tot := 125000
  pnl_pos_tot := 0
  liq_cursor := 0
  gc_cursor := 0
  last_full_sweep_start_slot := 0
  last_full_sweep_completed_slot := 0
  crank_cursor := 0
  sweep_start_idx := 0
  lifetime_liquidations := 0
  lifetime_force_realize_closes := 0
  net_lp_pos := 0
  lp_sum_abs := 0
  lp_max_abs := 0
  lp_max_abs_sweep := 0
  used := #[7]
  num_used_accounts := 3
  next_account_id := 3
  free_head := 3
  next_free := #[1, 2, 3, 65535]
  accounts := #[demoAccount 0 1 100000, demoAccount 1 0 10000, demoAccount 2 0 15000,
    empty_account]

/-- Alice long 5 000 at 1.0, Bob short 3 000 at 1.0, Alice sells 2 500 at 1.2. -/
def demoAfter3 : Result RiskEngine := do
  let e ← execute_trade 4 NoOpMatcher demoEngine 0 1 0 1000000 5000
  let e ← execute_trade 4 NoOpMatcher e 0 2 0 1000000 (-3000)
  execute_trade 4 NoOpMatcher e 0 1 0 1200000 (-2500)

def demoView (e : RiskEngine) : List Int :=
  [(acc e 0).position_size, (acc e 1).position_size, (acc e 2).position_size,
   (acc e 0).capital, (acc e 1).capital, (acc e 2).capital,
   (acc e 0).pnl, (acc e 1).pnl, (acc e 2).pnl,
   e.insurance_fund.balance, e.c_tot, e.pnl_pos_tot, e.total_open_interest, e.net_lp_pos,
   e.lp_sum_abs, e.lp_max_abs, (acc e 1).fee_credits, (acc e 1).warmup_slope_per_step]

-- Fees: ceil(5 000·10/10⁴) = 5, ceil(3 000·10/10⁴) = 3, ceil(3 000·10/10⁴) = 3 (notional 2 500·1.2).
-- Third trade: Alice marks +1 000 ((1.2−1.0)·5 000), the LP (−2 000) marks −400 and settles it
-- from capital; Alice's slope = 1 000/100 = 10; OI = 2 500 + 3 000 + 500 counted pairwise.
#guard (demoAfter3.toOption.map demoView) ==
  some [500, 2500, -3000, 99600, 9992, 14997, 0, 1000, 0, 50011, 124589, 1000, 6000, 500,
        500, 5000, 8, 10]

-- A trade with the LP and user roles swapped is refused (`AccountKindMismatch`).
#guard (execute_trade 4 NoOpMatcher demoEngine 1 0 0 1000000 5000).toOption.isNone

-- `NoOpMatcher` at a price 11 % from the oracle: refused by the 10 % deviation bound.
#guard match execute_trade 4 (fun _ _ _ _ s => .ok { price := 1110000, size := s })
    demoEngine 0 1 0 1000000 5000 with
  | .error .InvalidMatchingEngine => true
  | _ => false

-- Alice cannot open 100 000 at 1.0 (initial margin 10 000 > equity 10 000 − 100 fee).
#guard match execute_trade 4 NoOpMatcher demoEngine 0 1 0 1000000 100000 with
  | .error .Undercollateralized => true
  | _ => false

-- `kani.rs` `proof_deposit_preserves_inv`: capital rises by exactly the amount.
#guard ((deposit 4 demoEngine 1 777 0).toOption.map fun e =>
  ((acc e 1).capital, e.vault, e.c_tot)) == some (10777, 175777, 125777)

-- A withdrawal of all of Alice's capital with no position succeeds; one unit more is refused.
#guard ((withdraw 4 demoEngine 1 10000 0 1000000).toOption.map fun e =>
  ((acc e 1).capital, e.vault, e.c_tot)) == some (0, 165000, 115000)
#guard match withdraw 4 demoEngine 1 10001 0 1000000 with
  | .error .InsufficientBalance => true
  | _ => false

-- The demo state is conserved (`check_conservation`), and stays so after the three trades.
#guard check_conservation 4 demoEngine 1000000
#guard (demoAfter3.toOption.map fun e => check_conservation 4 e 1200000) == some true

-- `top_up_insurance_fund`: above the threshold 0 after any positive top-up.
#guard ((top_up_insurance_fund demoEngine 5).toOption.map fun r =>
  (r.1.vault, r.1.insurance_fund.balance, r.2)) == some (175005, 50005, true)

/-! ## Matcher trust boundary -/

/-- A successful `x >>= f` in `Except` is a successful `x` followed by a successful `f`. -/
theorem ex_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- An execution the Rust trust boundary (`colada.rs:3046–3074`) must refuse: zero or too-high
    price, a price deviating from the oracle by more than `max_exec_deviation_bps`, or a non-zero
    size that is `i128::MIN`, above `MAX_POSITION_ABS`, of the opposite sign to the request, or
    larger than the request. -/
def ExecutionInvalid (e : RiskEngine) (oracle_price : Nat) (size : Int) (x : TradeExecution) : Prop :=
  x.price = 0 ∨ x.price > MAX_ORACLE_PRICE ∨
  mul_u128 (u64_abs_diff oracle_price x.price) 10000 / oracle_price > e.params.max_exec_deviation_bps ∨
  (x.size ≠ 0 ∧ (x.size = I128_MIN ∨ saturating_abs_i128 x.size > (MAX_POSITION_ABS : Int) ∨
    decide (x.size > 0) ≠ decide (size > 0) ∨ saturating_abs_i128 x.size > saturating_abs_i128 size))

/-- The output check refuses every invalid execution with `InvalidMatchingEngine`. -/
theorem validateExecution_invalid {e : RiskEngine} {oracle_price : Nat} {size : Int}
    {x : TradeExecution} (hx : ExecutionInvalid e oracle_price size x) :
    validateExecution e oracle_price size x = .error .InvalidMatchingEngine := by
  unfold ExecutionInvalid at hx
  unfold validateExecution validate_exec_price_deviation
  by_cases h1 : x.price = 0 ∨ x.price > MAX_ORACLE_PRICE
  · simp [h1]; rfl
  simp only [h1, ite_false]
  by_cases h2 : mul_u128 (u64_abs_diff oracle_price x.price) 10000 / oracle_price >
      e.params.max_exec_deviation_bps
  · simp [h2, bind, Except.bind]
  obtain ⟨hs0, hs⟩ : x.size ≠ 0 ∧ (x.size = I128_MIN ∨
      saturating_abs_i128 x.size > (MAX_POSITION_ABS : Int) ∨
      decide (x.size > 0) ≠ decide (size > 0) ∨
      saturating_abs_i128 x.size > saturating_abs_i128 size) := by
    rcases hx with h | h | h | h
    · exact absurd (Or.inl h) h1
    · exact absurd (Or.inr h) h1
    · exact absurd h h2
    · exact h
  simp only [h2, hs0, ite_false, bind, Except.bind]
  by_cases h3 : x.size = I128_MIN
  · simp [h3]; rfl
  by_cases h4 : saturating_abs_i128 x.size > (MAX_POSITION_ABS : Int)
  · simp [h3, h4]; rfl
  by_cases h5 : decide (x.size > 0) ≠ decide (size > 0)
  · simp only [h3, h4, ite_false]
    have h5' : (decide (x.size > 0) != decide (size > 0)) = true := by simpa using h5
    simp only [h5', ite_true]; rfl
  have h6 : saturating_abs_i128 x.size > saturating_abs_i128 size := by
    rcases hs with h | h | h | h
    · exact absurd h h3
    · exact absurd h h4
    · exact absurd h h5
    · exact h
  simp only [h3, h4, ite_false]
  have h5' : (decide (x.size > 0) != decide (size > 0)) = false := by simpa using h5
  simp only [h5', Bool.false_eq_true, ite_false, h6, ite_true]; rfl

/-- **Matcher trust boundary.** Whatever the matching engine is, if it answers the call
    `execute_trade` makes with an invalid execution, the trade fails: no state change is committed,
    so a malicious or buggy matcher can never fill at a zero, out-of-range or off-oracle price,
    flip the requested direction, or fill more than requested. (`hm` only fixes what the matcher
    returns on that call; there is no hypothesis on the engine state.) -/
theorem execute_trade_rejects_invalid_execution (M : Nat) (matcher : MatchingEngine)
    (e : RiskEngine) (lp_idx user_idx now_slot oracle_price : Nat) (size : Int)
    (x : TradeExecution)
    (hm : matcher (acc e lp_idx).matcher_program (acc e lp_idx).matcher_context
      (acc e lp_idx).account_id oracle_price size = .ok x)
    (hx : ExecutionInvalid e oracle_price size x) (e' : RiskEngine) :
    execute_trade M matcher e lp_idx user_idx now_slot oracle_price size ≠ .ok e' := by
  intro h
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, _, x', hx', v, hv, _⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  have hxx : x' = x := by
    have := hx'.symm.trans hm
    cases this; rfl
  subst hxx
  have hinv := validateExecution_invalid (e := { e with current_slot := now_slot }) hx
  rw [hinv] at hv
  cases hv

end ColadaEngine.Percolator
