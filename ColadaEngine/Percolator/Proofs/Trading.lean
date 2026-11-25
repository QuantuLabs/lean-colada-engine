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
  · simp [h1]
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
  · simp [h3]
  by_cases h4 : saturating_abs_i128 x.size > (MAX_POSITION_ABS : Int)
  · simp [h3, h4]
  by_cases h5 : decide (x.size > 0) ≠ decide (size > 0)
  · simp only [h3, h4, ite_false]
    have h5' : (decide (x.size > 0) != decide (size > 0)) = true := by simpa using h5
    simp only [h5', ite_true]
  have h6 : saturating_abs_i128 x.size > saturating_abs_i128 size := by
    rcases hs with h | h | h | h
    · exact absurd h h3
    · exact absurd h h4
    · exact absurd h h5
    · exact h
  simp only [h3, h4, ite_false]
  have h5' : (decide (x.size > 0) != decide (size > 0)) = false := by simpa using h5
  simp only [h5', Bool.false_eq_true, ite_false, h6, ite_true]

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

/-! ## Accounting lemmas -/


theorem ex_throw_bind_ok {ε α β : Type} {err : ε} {f : α → Except ε β} {b : β} :
    ((throw err : Except ε α) >>= f) = .ok b ↔ False := by
  simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
theorem ex_throw_ok {ε α : Type} {err : ε} {b : α} :
    (throw err : Except ε α) = .ok b ↔ False := by
  simp [throw, throwThe, MonadExceptOf.throw]
theorem ex_pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

section fields
variable {e : RiskEngine} {i : Nat} {a : Account} {f : Account → Account}
@[simp] theorem setAcc_vault : (setAcc e i a).vault = e.vault := rfl
@[simp] theorem modAcc_vault : (modAcc e i f).vault = e.vault := rfl
@[simp] theorem setAcc_c_tot : (setAcc e i a).c_tot = e.c_tot := rfl
@[simp] theorem modAcc_c_tot : (modAcc e i f).c_tot = e.c_tot := rfl
@[simp] theorem setAcc_insurance_fund : (setAcc e i a).insurance_fund = e.insurance_fund := rfl
@[simp] theorem modAcc_insurance_fund : (modAcc e i f).insurance_fund = e.insurance_fund := rfl
@[simp] theorem setAcc_pnl_pos_tot : (setAcc e i a).pnl_pos_tot = e.pnl_pos_tot := rfl
@[simp] theorem modAcc_pnl_pos_tot : (modAcc e i f).pnl_pos_tot = e.pnl_pos_tot := rfl
@[simp] theorem setAcc_total_open_interest : (setAcc e i a).total_open_interest =
    e.total_open_interest := rfl
@[simp] theorem modAcc_total_open_interest : (modAcc e i f).total_open_interest =
    e.total_open_interest := rfl
@[simp] theorem setAcc_params : (setAcc e i a).params = e.params := rfl
@[simp] theorem modAcc_params : (modAcc e i f).params = e.params := rfl
@[simp] theorem setAcc_current_slot : (setAcc e i a).current_slot = e.current_slot := rfl
@[simp] theorem modAcc_current_slot : (modAcc e i f).current_slot = e.current_slot := rfl
@[simp] theorem setAcc_net_lp_pos : (setAcc e i a).net_lp_pos = e.net_lp_pos := rfl
@[simp] theorem modAcc_net_lp_pos : (modAcc e i f).net_lp_pos = e.net_lp_pos := rfl
@[simp] theorem setAcc_lp_sum_abs : (setAcc e i a).lp_sum_abs = e.lp_sum_abs := rfl
@[simp] theorem modAcc_lp_sum_abs : (modAcc e i f).lp_sum_abs = e.lp_sum_abs := rfl
@[simp] theorem setAcc_lp_max_abs : (setAcc e i a).lp_max_abs = e.lp_max_abs := rfl
@[simp] theorem modAcc_lp_max_abs : (modAcc e i f).lp_max_abs = e.lp_max_abs := rfl
@[simp] theorem setAcc_funding_index_qpb_e6 : (setAcc e i a).funding_index_qpb_e6 =
    e.funding_index_qpb_e6 := rfl
@[simp] theorem modAcc_funding_index_qpb_e6 : (modAcc e i f).funding_index_qpb_e6 =
    e.funding_index_qpb_e6 := rfl
@[simp] theorem setAcc_max_crank_staleness_slots : (setAcc e i a).max_crank_staleness_slots =
    e.max_crank_staleness_slots := rfl
@[simp] theorem modAcc_max_crank_staleness_slots : (modAcc e i f).max_crank_staleness_slots =
    e.max_crank_staleness_slots := rfl
@[simp] theorem setAcc_last_crank_slot : (setAcc e i a).last_crank_slot = e.last_crank_slot := rfl
@[simp] theorem modAcc_last_crank_slot : (modAcc e i f).last_crank_slot = e.last_crank_slot := rfl
@[simp] theorem setAcc_last_full_sweep_start_slot : (setAcc e i a).last_full_sweep_start_slot =
    e.last_full_sweep_start_slot := rfl
@[simp] theorem modAcc_last_full_sweep_start_slot : (modAcc e i f).last_full_sweep_start_slot =
    e.last_full_sweep_start_slot := rfl
@[simp] theorem setAcc_used : (setAcc e i a).used = e.used := rfl
@[simp] theorem modAcc_used : (modAcc e i f).used = e.used := rfl
@[simp] theorem modAcc_accounts_size : (modAcc e i f).accounts.size = e.accounts.size := by
  simp [modAcc, setAcc]
end fields

theorem acc_oob {e : RiskEngine} {i : Nat} (h : ¬ i < e.accounts.size) :
    acc e i = empty_account := by
  unfold acc; simp [Array.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem acc_setAcc {e : RiskEngine} {i j : Nat} {a : Account} :
    acc (setAcc e i a) j = if i = j ∧ i < e.accounts.size then a else acc e j := by
  unfold acc setAcc
  simp only [Array.getElem?_setIfInBounds]
  by_cases h : i = j
  · subst h; by_cases h2 : i < e.accounts.size
    · simp [h2]
    · simp [h2]
  · simp [h]

theorem acc_modAcc {e : RiskEngine} {i j : Nat} {f : Account → Account} :
    acc (modAcc e i f) j = if i = j ∧ i < e.accounts.size then f (acc e i) else acc e j := by
  unfold modAcc; exact acc_setAcc

@[simp] theorem accounts_size_setAcc {e : RiskEngine} {i : Nat} {a : Account} :
    (setAcc e i a).accounts.size = e.accounts.size := by simp [setAcc]

theorem Local.u128_sat_add_eq {a b : Nat} (h : a + b < 2 ^ 128) : u128_sat_add a b = a + b := by
  unfold u128_sat_add satU; split <;> (try split) <;> omega

theorem Local.u128_sat_add_le {a b : Nat} : u128_sat_add a b ≤ a + b := by
  unfold u128_sat_add satU; split <;> (try split) <;> omega
theorem u128_sat_add_lt {a b : Nat} : u128_sat_add a b < 2 ^ 128 := by
  unfold u128_sat_add satU; split <;> (try split) <;> omega
theorem u128_sat_add_ge {a b : Nat} (h : a + b < 2 ^ 128) : a + b ≤ u128_sat_add a b := by
  unfold u128_sat_add satU; split <;> (try split) <;> omega
theorem u128_sat_add_ge_left {a b : Nat} (ha : a < 2 ^ 128) : a ≤ u128_sat_add a b := by
  unfold u128_sat_add satU; split <;> (try split) <;> omega
theorem u128_sat_sub_spec {a b : Nat} (ha : a < 2 ^ 128) : u128_sat_sub a b = a - b := by
  unfold u128_sat_sub satU; split <;> (try split) <;> omega

/-- The primary conservation inequality (`spec.md` §3.1): the vault holds at least all capital
    plus insurance. -/
def Conserved (e : RiskEngine) : Prop := e.c_tot + e.insurance_fund.balance ≤ e.vault

/-- `Conserved` plus the two facts a single-account step needs: the account's capital is part
    of `c_tot` (true when `c_tot = Σ capital`, which `check_conservation` checks) and the vault is
    a `u128`. -/
structure ConsAt (e : RiskEngine) (i : Nat) : Prop where
  cons : e.c_tot + e.insurance_fund.balance ≤ e.vault
  cap : (acc e i).capital ≤ e.c_tot
  vault : e.vault < 2 ^ 128

theorem set_capital_spec {e : RiskEngine} {i c : Nat} (hold : (acc e i).capital ≤ e.c_tot)
    (hc : c < 2 ^ 128) (hct : e.c_tot < 2 ^ 128) :
    (set_capital e i c).c_tot + (acc e i).capital ≤ e.c_tot + c ∧
    (acc (set_capital e i c) i).capital ≤ (set_capital e i c).c_tot ∧
    (set_capital e i c).c_tot < 2 ^ 128 := by
  unfold set_capital
  dsimp only
  simp only [modAcc_c_tot, acc_modAcc, true_and]
  split
  · rename_i hge
    have h1 := @u128_sat_add_le e.c_tot (c - (acc e i).capital)
    have h3 := @u128_sat_add_lt e.c_tot (c - (acc e i).capital)
    refine ⟨by omega, ?_, h3⟩
    split
    · simp only
      by_cases hs : e.c_tot + (c - (acc e i).capital) < 2 ^ 128
      · have := u128_sat_add_ge hs; omega
      · unfold u128_sat_add satU; split <;> (try split) <;> omega
    · have := @u128_sat_add_ge_left e.c_tot (c - (acc e i).capital) hct
      change (acc e i).capital ≤ _; omega
  · rename_i hlt
    rw [u128_sat_sub_spec hct]
    refine ⟨by omega, ?_, by omega⟩
    split
    · simp only; omega
    · rename_i hoob
      have h0 : (acc e i).capital = 0 := by rw [acc_oob (by simpa using hoob)]; rfl
      omega

section steps
variable {e : RiskEngine} {i : Nat}

@[simp] theorem set_pnl_c_tot {p : Int} : (set_pnl e i p).c_tot = e.c_tot := rfl
@[simp] theorem set_pnl_vault {p : Int} : (set_pnl e i p).vault = e.vault := rfl
@[simp] theorem set_pnl_insurance {p : Int} : (set_pnl e i p).insurance_fund =
    e.insurance_fund := rfl
@[simp] theorem set_pnl_params {p : Int} : (set_pnl e i p).params = e.params := rfl
@[simp] theorem set_pnl_current_slot {p : Int} : (set_pnl e i p).current_slot =
    e.current_slot := rfl
@[simp] theorem set_pnl_accounts_size {p : Int} : (set_pnl e i p).accounts.size = e.accounts.size := by
  simp [set_pnl]
theorem set_pnl_capital {p : Int} {j : Nat} : (acc (set_pnl e i p) j).capital = (acc e j).capital := by
  unfold set_pnl; dsimp only; rw [acc_modAcc]; split
  · rename_i h; obtain ⟨rfl, _⟩ := h; rfl
  · rfl
@[simp] theorem set_capital_vault {c : Nat} : (set_capital e i c).vault = e.vault := rfl
@[simp] theorem set_capital_insurance {c : Nat} :
    (set_capital e i c).insurance_fund = e.insurance_fund := rfl
@[simp] theorem set_capital_pnl_pos_tot {c : Nat} : (set_capital e i c).pnl_pos_tot = e.pnl_pos_tot :=
  rfl
@[simp] theorem set_capital_params {c : Nat} : (set_capital e i c).params = e.params := rfl
@[simp] theorem set_capital_current_slot {c : Nat} :
    (set_capital e i c).current_slot = e.current_slot := rfl
@[simp] theorem creditInsurance_vault {p : Nat} : (creditInsurance e p).vault = e.vault := rfl
@[simp] theorem creditInsurance_c_tot {p : Nat} : (creditInsurance e p).c_tot = e.c_tot := rfl
@[simp] theorem creditInsurance_acc {p j : Nat} : acc (creditInsurance e p) j = acc e j := rfl
theorem creditInsurance_balance {p : Nat} :
    (creditInsurance e p).insurance_fund.balance ≤ e.insurance_fund.balance + p :=
  u128_sat_add_le

/-- `pay_fee_debt_from_capital` keeps `ConsAt`: capital moves to insurance one for one. -/
theorem pay_fee_debt_consAt (h : ConsAt e i) : ConsAt (pay_fee_debt_from_capital e i) i := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · have hcap := h.cap
      have hc := h.cons
      have hct : e.c_tot < 2 ^ 128 := by have := h.vault; omega
      have hcl : (acc e i).capital < 2 ^ 128 := by omega
      have hpl : min (neg_i128_to_u128 (acc e i).fee_credits) (acc e i).capital ≤ (acc e i).capital :=
        Nat.min_le_right _ _
      generalize min (neg_i128_to_u128 (acc e i).fee_credits) (acc e i).capital = pay at *
      rw [u128_sat_sub_spec hcl]
      obtain ⟨s1, s2, s3⟩ := set_capital_spec (c := (acc e i).capital - pay) hcap (by omega) hct
      have hb := @creditInsurance_balance (set_capital e i ((acc e i).capital - pay)) pay
      constructor
      · simp only [modAcc_c_tot, modAcc_insurance_fund, modAcc_vault, creditInsurance_c_tot,
          creditInsurance_vault, set_capital_vault, set_capital_insurance] at hb ⊢
        omega
      · rw [acc_modAcc]
        simp only [modAcc_c_tot, creditInsurance_c_tot, creditInsurance_acc]
        split <;> exact s2
      · simpa using h.vault
    · exact h
  · exact h

theorem modAcc_consAt {f : Account → Account} (hf : ∀ a, (f a).capital = a.capital)
    (h : ConsAt e i) : ConsAt (modAcc e i f) i := by
  refine ⟨by simpa using h.cons, ?_, by simpa using h.vault⟩
  rw [acc_modAcc]; simp only [modAcc_c_tot]
  split
  · rw [hf]; exact h.cap
  · exact h.cap

theorem set_pnl_consAt {p : Int} (h : ConsAt e i) : ConsAt (set_pnl e i p) i :=
  ⟨by simpa using h.cons, by rw [set_pnl_capital]; simpa using h.cap, by simpa using h.vault⟩

theorem set_capital_down_consAt {c : Nat} (h : ConsAt e i) (hc : c ≤ (acc e i).capital) :
    ConsAt (set_capital e i c) i := by
  have hct : e.c_tot < 2 ^ 128 := by have := h.cons; have := h.vault; omega
  obtain ⟨s1, s2, _⟩ := set_capital_spec (c := c) h.cap (by have := h.cap; omega) hct
  exact ⟨by have := h.cons; simp only [set_capital_insurance, set_capital_vault]; omega, s2,
    by simpa using h.vault⟩

/-- `settleLossCore` keeps `ConsAt`: a loss only moves capital out of `c_tot`. -/
theorem lossPayStep_consAt (h : ConsAt e i) : ConsAt (lossPayStep e i) i := by
  unfold lossPayStep; dsimp only
  split
  · exact set_pnl_consAt (set_capital_down_consAt h (Nat.sub_le _ _))
  · exact h

/-- `settleLossCore` keeps `ConsAt`: a loss only moves capital out of `c_tot`. -/
theorem settleLossCore_consAt (h : ConsAt e i) : ConsAt (settleLossCore e i) i := by
  unfold settleLossCore; dsimp only
  have h1 := lossPayStep_consAt (i := i) h
  split
  · split
    · exact set_pnl_consAt h1
    · exact h1
  · exact h

theorem Local.u128_sat_sub_le {a b : Nat} : u128_sat_sub a b ≤ a := by
  unfold u128_sat_sub satU; split <;> (try split) <;> omega

theorem Local.mul_u128_le {a b : Nat} : mul_u128 a b ≤ a * b := by
  unfold mul_u128 u128_sat_mul satU; split <;> (try split) <;> omega

/-- The profit converted to capital is backed: `y = ⌊x·h_num/h_den⌋` never exceeds the residual
    `V − C_tot − I` when `x ≤ PNL_pos_tot`. -/
theorem haircut_y_le {x : Nat} (hc : e.c_tot + e.insurance_fund.balance ≤ e.vault)
    (hv : e.vault < 2 ^ 128) (hx : x ≤ e.pnl_pos_tot) (hp : 0 < e.pnl_pos_tot) :
    (if (haircut_ratio e).2 = 0 then x else mul_u128 x (haircut_ratio e).1 / (haircut_ratio e).2)
      ≤ e.vault - (e.c_tot + e.insurance_fund.balance) := by
  unfold haircut_ratio signed_residual
  have hne : e.pnl_pos_tot ≠ 0 := by omega
  rw [u128_sat_add_eq (by omega)]
  simp only [hne, ite_false, hc, ite_true]
  have hm := @mul_u128_le x (min (e.vault - (e.c_tot + e.insurance_fund.balance)) e.pnl_pos_tot)
  have hmul : x * min (e.vault - (e.c_tot + e.insurance_fund.balance)) e.pnl_pos_tot ≤
      e.pnl_pos_tot * (e.vault - (e.c_tot + e.insurance_fund.balance)) :=
    Nat.mul_le_mul hx (Nat.min_le_left _ _)
  exact Nat.div_le_of_le_mul (Nat.le_trans hm hmul)

/-- `warmupConvertCore` keeps `ConsAt` when the account's positive PnL is part of
    `PNL_pos_tot` (true when `pnl_pos_tot = Σ max(pnl, 0)`, which `check_conservation` checks). -/
theorem warmupConvertCore_consAt (h : ConsAt e i) (hp : posPart (acc e i).pnl ≤ e.pnl_pos_tot) :
    ConsAt (warmupConvertCore e i) i := by
  unfold warmupConvertCore; dsimp only
  split
  · rename_i hpos
    refine modAcc_consAt (fun _ => rfl) ?_
    refine modAcc_consAt (fun _ => rfl) ?_
    split
    · rename_i hx
      apply pay_fee_debt_consAt
      have hpp : (acc e i).pnl.toNat ≤ e.pnl_pos_tot := by
        unfold posPart at hp; simp [hpos] at hp; omega
      have hxle : min (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
          (warmup_cap_for e (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
            (acc e i).warmup_slope_per_step (u64_sat_sub e.current_slot
              (acc e i).warmup_started_at_slot)) ≤ e.pnl_pos_tot :=
        Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans u128_sat_sub_le hpp)
      have hy := haircut_y_le h.cons h.vault hxle (by omega)
      generalize (if (haircut_ratio e).2 = 0 then _ else _) = y at hy ⊢
      generalize (acc e i).pnl - _ = np
      have h1 := set_pnl_consAt (p := np) h
      have hct : e.c_tot < 2 ^ 128 := by have := h.cons; have := h.vault; omega
      have hcap := h.cap
      obtain ⟨s1, s2, s3⟩ := set_capital_spec (e := set_pnl e i np) (i := i)
        (c := add_u128 (acc (set_pnl e i np) i).capital y) h1.cap u128_sat_add_lt (by simpa using hct)
      have ha := @u128_sat_add_le (acc (set_pnl e i np) i).capital y
      rw [set_pnl_capital] at ha
      simp only [set_pnl_c_tot, set_pnl_capital] at s1
      refine ⟨?_, s2, by simpa using h.vault⟩
      simp only [set_capital_insurance, set_capital_vault, set_pnl_insurance, set_pnl_vault,
        set_pnl_capital, add_u128] at s1 ⊢
      have := h.cons
      omega
    · exact h
  · exact h

theorem set_capital_pnl {c : Nat} {j : Nat} : (acc (set_capital e i c) j).pnl = (acc e j).pnl := by
  unfold set_capital; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl

theorem satI_le_max {x : Int} : satI 128 x ≤ I128_MAX := by
  unfold satI I128_MAX; split <;> (try split) <;> omega

theorem posPart_lt {p : Int} (hp : p ≤ I128_MAX) : posPart p < 2 ^ 128 := by
  unfold posPart I128_MAX at *; split <;> omega

/-- Writing a PnL over a non-positive one keeps "the account's positive PnL is part of
    `PNL_pos_tot`". -/
theorem set_pnl_pp_of_nonpos {p : Int} (hold : (acc e i).pnl ≤ 0) (hp : p ≤ I128_MAX) :
    posPart (acc (set_pnl e i p) i).pnl ≤ (set_pnl e i p).pnl_pos_tot := by
  have h0 : posPart (acc e i).pnl = 0 := by unfold posPart; split <;> omega
  have hlt := posPart_lt hp
  unfold set_pnl; dsimp only
  rw [acc_modAcc, h0]
  simp only [modAcc_pnl_pos_tot]
  rw [u128_sat_sub_spec u128_sat_add_lt]
  have := @u128_sat_add_ge_left (posPart p) e.pnl_pos_tot hlt
  unfold u128_sat_add at this ⊢
  split
  · simp only [Nat.sub_zero]; rw [Int.add_comm]; exact this
  · change posPart (acc e i).pnl ≤ _; rw [h0]; exact Nat.zero_le _

theorem i128_sat_add_le_max {a b : Int} : i128_sat_add a b ≤ I128_MAX := satI_le_max

/-- After `settleLossCore`, the account's positive PnL is still part of `PNL_pos_tot`. -/
theorem settleLossCore_pp (hp : posPart (acc e i).pnl ≤ e.pnl_pos_tot) :
    posPart (acc (settleLossCore e i) i).pnl ≤ (settleLossCore e i).pnl_pos_tot := by
  unfold settleLossCore; dsimp only
  split
  · rename_i hneg
    have h1 : posPart (acc (lossPayStep e i) i).pnl ≤ (lossPayStep e i).pnl_pos_tot := by
      unfold lossPayStep; dsimp only
      split
      · exact set_pnl_pp_of_nonpos (by rw [set_capital_pnl]; omega) i128_sat_add_le_max
      · have : posPart (acc e i).pnl = 0 := by unfold posPart; split <;> omega
        omega
    split
    · rename_i hn
      have := set_pnl_pp_of_nonpos (e := lossPayStep e i) (i := i) (p := 0) (by omega)
        (by unfold I128_MAX; omega)
      exact this
    · exact h1
  · exact hp

end steps

/-- check_inflow success bounds -/
theorem Local.check_inflow_ok {e : RiskEngine} {amount ti tc cap : Nat} {u : Unit}
    (h : check_inflow e amount ti tc cap = .ok u) :
    e.vault + amount < 2 ^ 128 ∧ e.insurance_fund.balance + ti < 2 ^ 128 ∧
    e.insurance_fund.fee_revenue + ti < 2 ^ 128 ∧ e.c_tot + tc < 2 ^ 128 ∧ cap + tc < 2 ^ 128 := by
  simp [check_inflow, u128_checked_add, chkU, apply_ite Option.isSome] at h
  omega


theorem set_capital_up_consAt {E : RiskEngine} {i rem : Nat}
    (hs : E.c_tot + E.insurance_fund.balance + rem ≤ E.vault) (hcap : (acc E i).capital ≤ E.c_tot)
    (hv : E.vault < 2 ^ 128) :
    ConsAt (set_capital E i (add_u128 (acc E i).capital rem)) i := by
  have hct : E.c_tot < 2 ^ 128 := by omega
  obtain ⟨s1, s2, _⟩ := set_capital_spec (c := add_u128 (acc E i).capital rem) hcap u128_sat_add_lt hct
  have := @u128_sat_add_le (acc E i).capital rem
  unfold add_u128 at s1 s2 ⊢
  exact ⟨by simp only [set_capital_insurance, set_capital_vault]; omega, s2, by simpa using hv⟩

theorem depositFeeCore_spec {fps amount now_slot : Nat} {a a' : Account} {rem pay : Nat}
    (h : depositFeeCore fps a amount now_slot = (a', rem, pay)) :
    a'.capital = a.capital ∧ a'.pnl = a.pnl ∧ rem + pay = amount := by
  unfold depositFeeCore at h; dsimp only at h
  split at h <;> split at h <;> (simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h) <;>
    simp <;> omega

theorem settle_warmup_to_capital_eq {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : settle_warmup_to_capital M e i = .ok e') :
    e' = warmupConvertCore (settleLossCore e i) i := by
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  · cases h; rfl

/-- **Deposit keeps the vault solvent.** If the vault covers all capital plus insurance before a
    deposit, it still does after it, whatever fee debt, loss or matured profit the deposit
    settles; and the account's capital stays inside `c_tot`.
    Hypotheses: `hcap`, `hpp` — the account's
    capital and positive PnL are parts of `c_tot` and `pnl_pos_tot` (both hold when the
    aggregates equal their sums, which `check_conservation` checks and every setter maintains). -/
theorem deposit_consAt {M : Nat} {e e' : RiskEngine} {idx amount now_slot : Nat}
    (hc : Conserved e) (hcap : (acc e idx).capital ≤ e.c_tot)
    (hpp : posPart (acc e idx).pnl ≤ e.pnl_pos_tot)
    (h : deposit M e idx amount now_slot = .ok e') : ConsAt e' idx := by
  unfold deposit at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨u, hin, e2, hw, rfl⟩ := h
  have hb := check_inflow_ok hin
  rw [settle_warmup_to_capital_eq hw]
  apply pay_fee_debt_consAt
  generalize hd : depositFeeCore _ _ amount now_slot = d at *
  obtain ⟨a, rem, pay⟩ := d
  obtain ⟨hac, hap, hsum⟩ := depositFeeCore_spec hd
  dsimp only at hb ⊢
  have hA : ∀ (E : RiskEngine), E.accounts = e.accounts →
      (acc (setAcc E idx a) idx).capital = (acc e idx).capital ∧
      (acc (setAcc E idx a) idx).pnl = (acc e idx).pnl := by
    intro E hE
    rw [acc_setAcc]; split
    · exact ⟨hac, hap⟩
    · unfold acc; rw [hE]; exact ⟨rfl, rfl⟩
  obtain ⟨hA1, hA2⟩ := hA { e with current_slot := now_slot } rfl
  have hI := @creditInsurance_balance (setAcc { e with current_slot := now_slot } idx a) pay
  have hcons : e.c_tot + e.insurance_fund.balance ≤ e.vault := hc
  refine warmupConvertCore_consAt (settleLossCore_consAt (set_capital_up_consAt ?_ ?_ ?_))
    (settleLossCore_pp ?_)
  · simp only [creditInsurance_c_tot, setAcc_c_tot, creditInsurance_vault, setAcc_vault,
      add_u128, setAcc_insurance_fund] at hI ⊢
    rw [u128_sat_add_eq hb.1]
    omega
  · change (acc (setAcc _ idx a) idx).capital ≤ e.c_tot
    rw [hA1]; exact hcap
  · exact u128_sat_add_lt
  · rw [set_capital_pnl]
    change posPart (acc (setAcc _ idx a) idx).pnl ≤ e.pnl_pos_tot
    rw [hA2]; exact hpp

section vaultFrame
variable {e : RiskEngine} {i : Nat}
@[simp] theorem vault_pay_fee_debt : (pay_fee_debt_from_capital e i).vault = e.vault := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split <;> simp
  · rfl
@[simp] theorem vault_lossPayStep : (lossPayStep e i).vault = e.vault := by
  unfold lossPayStep; dsimp only
  split <;> simp
@[simp] theorem vault_settleLossCore : (settleLossCore e i).vault = e.vault := by
  unfold settleLossCore; dsimp only
  split
  · split <;> simp
  · rfl
@[simp] theorem vault_warmupConvertCore : (warmupConvertCore e i).vault = e.vault := by
  unfold warmupConvertCore; dsimp only
  split
  · split <;> simp
  · rfl
end vaultFrame

theorem settle_warmup_to_capital_vault {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : settle_warmup_to_capital M e i = .ok e') : e'.vault = e.vault := by
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  · cases h; simp

/-- **A deposit raises the vault by exactly the amount** (no saturation: `check_inflow` refuses
    an amount that would overflow it), whatever fee debt, loss or profit it settles. -/
theorem deposit_vault {M : Nat} {e e' : RiskEngine} {idx amount now_slot : Nat}
    (h : deposit M e idx amount now_slot = .ok e') : e'.vault = e.vault + amount := by
  unfold deposit at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨u, hin, e2, hw, rfl⟩ := h
  have hb := check_inflow_ok hin
  rw [vault_pay_fee_debt, settle_warmup_to_capital_vault hw]
  dsimp only at hb ⊢
  simp only [set_capital_vault, creditInsurance_vault, setAcc_vault, add_u128]
  exact u128_sat_add_eq hb.1


/-- `e'` has the same position in every slot as `e`, the same slab size and the same open-interest
    aggregate. -/
structure SamePos (e e' : RiskEngine) : Prop where
  pos : ∀ j, (acc e' j).position_size = (acc e j).position_size
  size : e'.accounts.size = e.accounts.size
  oi : e'.total_open_interest = e.total_open_interest

theorem SamePos.refl (e : RiskEngine) : SamePos e e := ⟨fun _ => rfl, rfl, rfl⟩
theorem SamePos.trans {a b c : RiskEngine} (h1 : SamePos a b) (h2 : SamePos b c) : SamePos a c :=
  ⟨fun j => (h2.pos j).trans (h1.pos j), h2.size.trans h1.size, h2.oi.trans h1.oi⟩
theorem SamePos.of_accounts {e e' : RiskEngine} (ha : e'.accounts = e.accounts)
    (ho : e'.total_open_interest = e.total_open_interest) : SamePos e e' :=
  ⟨fun j => by unfold acc; rw [ha], by rw [ha], ho⟩

section
variable {e : RiskEngine} {i : Nat}

theorem modAcc_samePos {f : Account → Account} (hf : ∀ a, (f a).position_size = a.position_size) :
    SamePos e (modAcc e i f) := by
  refine ⟨fun j => ?_, by simp, rfl⟩
  rw [acc_modAcc]; split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf _
  · rfl

theorem set_pnl_samePos {p : Int} : SamePos e (set_pnl e i p) := by
  refine ⟨fun j => ?_, by simp [set_pnl], rfl⟩
  unfold set_pnl; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl
theorem set_capital_samePos {c : Nat} : SamePos e (set_capital e i c) := by
  refine ⟨fun j => ?_, by simp [set_capital], rfl⟩
  unfold set_capital; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl
theorem creditInsurance_samePos {p : Nat} : SamePos e (creditInsurance e p) :=
  SamePos.of_accounts rfl rfl

theorem pay_fee_debt_samePos : SamePos e (pay_fee_debt_from_capital e i) := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · refine (set_capital_samePos.trans creditInsurance_samePos).trans (modAcc_samePos ?_)
      intro _; rfl
    · exact SamePos.refl _
  · exact SamePos.refl _

theorem lossPayStep_samePos : SamePos e (lossPayStep e i) := by
  unfold lossPayStep; dsimp only
  split
  · exact set_capital_samePos.trans set_pnl_samePos
  · exact SamePos.refl _

theorem settleLossCore_samePos : SamePos e (settleLossCore e i) := by
  unfold settleLossCore; dsimp only
  split
  · split
    · exact lossPayStep_samePos.trans set_pnl_samePos
    · exact lossPayStep_samePos
  · exact SamePos.refl _

theorem warmupConvertCore_samePos : SamePos e (warmupConvertCore e i) := by
  unfold warmupConvertCore; dsimp only
  split
  · refine SamePos.trans (SamePos.trans ?_ (modAcc_samePos ?_)) (modAcc_samePos ?_)
    rotate_left; (intro _; rfl); (intro _; rfl)
    split
    · exact (set_pnl_samePos.trans set_capital_samePos).trans pay_fee_debt_samePos
    · exact SamePos.refl _
  · exact SamePos.refl _

end

section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem update_warmup_slope_samePos (h : update_warmup_slope M e i = .ok e') : SamePos e e' := by
  unfold update_warmup_slope at h
  split at h
  · cases h
  · cases h; exact modAcc_samePos fun _ => rfl

theorem settle_loss_only_samePos (h : settle_loss_only M e i = .ok e') : SamePos e e' := by
  unfold settle_loss_only at h
  split at h
  · cases h
  · cases h; exact settleLossCore_samePos

theorem settle_warmup_to_capital_samePos (h : settle_warmup_to_capital M e i = .ok e') :
    SamePos e e' := by
  rw [settle_warmup_to_capital_eq h]
  exact settleLossCore_samePos.trans warmupConvertCore_samePos

theorem fundingPayStep_samePos {d : Int} (h : fundingPayStep e i d = .ok e') : SamePos e e' := by
  unfold fundingPayStep at h
  split at h
  · simp only [ex_bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at h)
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact set_pnl_samePos
    · obtain ⟨_, _, _, _, rfl⟩ := h; exact set_pnl_samePos
  · simp only [ex_pure_ok] at h; subst h; exact SamePos.refl _

theorem settle_account_funding_samePos (h : settle_account_funding e i = .ok e') :
    SamePos e e' := by
  unfold settle_account_funding at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, e1, h1, rfl⟩ := h
  refine (fundingPayStep_samePos h1).trans (modAcc_samePos ?_)
  intro _; rfl

theorem settle_mark_to_oracle_samePos {o : Nat} (h : settle_mark_to_oracle M e i o = .ok e') :
    SamePos e e' := by
  unfold settle_mark_to_oracle at h
  split at h
  · cases h
  split at h
  · cases h; refine modAcc_samePos ?_; intro _; rfl
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  refine set_pnl_samePos.trans (modAcc_samePos ?_)
  intro _; rfl

theorem touch_account_samePos (h : touch_account M e i = .ok e') : SamePos e e' := by
  unfold touch_account at h
  split at h
  · cases h
  · exact settle_account_funding_samePos h

end

section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem maintenanceFeeCharge_samePos {now dt : Nat} :
    SamePos e (maintenanceFeeCharge e i now dt).1 := by
  unfold maintenanceFeeCharge; dsimp only
  have h0 : SamePos e (modAcc e i fun a =>
      { a with last_fee_slot := now,
               fee_credits := i128_sat_sub a.fee_credits
                 (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) := by
    refine modAcc_samePos ?_; intro _; rfl
  split
  · dsimp only
    refine ((h0.trans set_capital_samePos).trans creditInsurance_samePos).trans (modAcc_samePos ?_)
    intro _; rfl
  · exact h0

theorem settle_maintenance_fee_samePos {now o paid : Nat}
    (h : settle_maintenance_fee M e i now o = .ok (e', paid)) : SamePos e e' := by
  unfold settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact SamePos.refl _
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have : e' = (maintenanceFeeCharge e i now (u64_sat_sub now (acc e i).last_fee_slot)).1 := by
      rw [h]
    rw [this]; exact maintenanceFeeCharge_samePos

theorem restartWarmupIf_samePos {b : Bool} (h : restartWarmupIf M e i b = .ok e') :
    SamePos e e' := by
  unfold restartWarmupIf at h
  split at h
  · exact update_warmup_slope_samePos h
  · cases h; exact SamePos.refl _

theorem tradeSettle_samePos {l u now o una lna : Nat}
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) : SamePos e e' := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  exact (touch_account_samePos h1).trans <| (touch_account_samePos h2).trans <|
    (settle_mark_to_oracle_samePos h3).trans <| (settle_mark_to_oracle_samePos h4).trans <|
    (restartWarmupIf_samePos h5).trans <| (restartWarmupIf_samePos h6).trans <|
    (settle_maintenance_fee_samePos h7).trans (settle_maintenance_fee_samePos h8)

theorem tradeAfter_samePos {l u una lna : Nat} {g : TradeLegs}
    (h : tradeAfter M e l u g una lna = .ok e') : SamePos e e' := by
  unfold tradeAfter at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  exact (restartWarmupIf_samePos h1).trans <| (restartWarmupIf_samePos h2).trans <|
    (settle_loss_only_samePos h3).trans <|
    (settle_loss_only_samePos h4).trans <| (settle_warmup_to_capital_samePos h5).trans <|
    (settle_warmup_to_capital_samePos h6).trans <| (update_warmup_slope_samePos h7).trans
    (update_warmup_slope_samePos h)

end

theorem okOr_ok {α : Type} {o : Option α} {err : RiskError} {a : α} :
    okOr o err = .ok a ↔ o = some a := by
  cases o <;> simp [okOr]

theorem i128_checked_add_some {a b c : Int} (h : i128_checked_add a b = some c) : c = a + b := by
  unfold i128_checked_add chkI at h; split at h
  · cases h; rfl
  · cases h

theorem i128_checked_sub_some {a b c : Int} (h : i128_checked_sub a b = some c) : c = a - b := by
  unfold i128_checked_sub chkI at h; split at h
  · cases h; rfl
  · cases h

/-- The legs of a fill: the user's position moves by exactly `+exec_size`, the LP's by exactly
    `−exec_size`, both end within `MAX_POSITION_ABS`, and the trade PnL is booked `+t` / `−t`. -/
theorem tradeLegs_ok {user lp : Account} {o p fee : Nat} {x : Int} {g : TradeLegs}
    (h : tradeLegs user lp o p fee x = .ok g) :
    g.new_user_position = user.position_size + x ∧ g.new_lp_position = lp.position_size - x ∧
    saturating_abs_i128 g.new_user_position ≤ (MAX_POSITION_ABS : Int) ∧
    saturating_abs_i128 g.new_lp_position ≤ (MAX_POSITION_ABS : Int) ∧
    g.new_user_pnl - user.pnl = -(g.new_lp_pnl - lp.pnl) := by
  unfold tradeLegs at h
  simp only [ex_bind_ok, okOr_ok] at h
  obtain ⟨nu, hnu, nl, hnl, h⟩ := h
  split at h
  · simp [ex_throw_bind_ok] at h
  rename_i hb
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, t, _, pu, hpu, pl, hpl, c, _, rfl⟩ := h
  have := i128_checked_add_some hnu
  have := i128_checked_sub_some hnl
  have := i128_checked_add_some hpu
  have := i128_checked_sub_some hpl
  simp only
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem deltaUpdate_ok {v o n r : Nat} (h : deltaUpdate v o n = .ok r) :
    (n > o → r = u128_sat_add v (n - o)) ∧ (¬ n > o → r + (o - n) = v) := by
  unfold deltaUpdate at h
  split at h
  · cases h; exact ⟨fun _ => rfl, fun h' => absurd ‹_› h'⟩
  · rw [okOr_ok] at h
    unfold u128_checked_sub chkU at h
    split at h
    · cases h; refine ⟨fun h' => absurd h' ‹_›, fun _ => ?_⟩; omega
    · cases h


theorem Local.is_used_lt {M : Nat} {e : RiskEngine} {i : Nat} (h : is_used M e i = true) : i < M := by
  unfold is_used at h; split at h
  · cases h
  · omega

theorem tradeChecks_ok {M : Nat} {e : RiskEngine} {l u now o : Nat} {size : Int}
    (h : tradeChecks M e l u now o size = .ok ()) :
    l < M ∧ u < M ∧ u ≠ l ∧ (acc e l).is_lp = true := by
  unfold tradeChecks at h
  obtain ⟨_, _, h⟩ := ex_bind_ok.mp h
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  simp only [not_or, Bool.not_eq_false] at h1 h2 h3
  refine ⟨is_used_lt h1.1, is_used_lt h1.2, fun hul => ?_, h2⟩
  subst hul
  simp [Account.is_lp, Account.is_user, AccountKind.as_u8] at h2 h3
  omega

@[simp] theorem setAcc_accounts_size {e : RiskEngine} {i : Nat} {a : Account} :
    (setAcc e i a).accounts.size = e.accounts.size := by simp [setAcc]

theorem acc_setAcc_self {e : RiskEngine} {i : Nat} {a : Account} (hi : i < e.accounts.size) :
    acc (setAcc e i a) i = a := by rw [acc_setAcc]; simp [hi]

theorem acc_setAcc_ne {e : RiskEngine} {i j : Nat} {a : Account} (hij : i ≠ j) :
    acc (setAcc e i a) j = acc e j := by rw [acc_setAcc]; simp [hij]

/-- After the commit the user's and LP's positions are the computed legs, every other slot keeps
    its position, and the open-interest aggregate moved by the delta of the two sides. -/
theorem tradeCommit_pos {e e' : RiskEngine} {l u o fee : Nat} {ou ol : Int} {g : TradeLegs}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (h : tradeCommit e l u o fee ou ol g = .ok e') :
    e'.accounts.size = e.accounts.size ∧
    (acc e' u).position_size = g.new_user_position ∧
    (acc e' l).position_size = g.new_lp_position ∧
    (∀ j, j ≠ u → j ≠ l → (acc e' j).position_size = (acc e j).position_size) ∧
    deltaUpdate e.total_open_interest
      ((saturating_abs_i128 ou).toNat + (saturating_abs_i128 ol).toNat)
      ((saturating_abs_i128 g.new_user_position).toNat +
        (saturating_abs_i128 g.new_lp_position).toNat) = .ok e'.total_open_interest := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨oi, hoi, net, _, sa, _, rfl⟩ := h
  refine ⟨by simp, ?_, ?_, ?_, by simpa using hoi⟩
  · show (acc (setAcc (setAcc e u _) l _) u).position_size = _
    rw [acc_setAcc_ne (Ne.symm hul), acc_setAcc_self hu]
  · show (acc (setAcc (setAcc e u _) l _) l).position_size = _
    rw [acc_setAcc_self (by simpa using hl)]
  · intro j hju hjl
    show (acc (setAcc (setAcc e u _) l _) j).position_size = _
    rw [acc_setAcc_ne (Ne.symm hjl), acc_setAcc_ne (Ne.symm hju)]

theorem validateExecution_ok {e : RiskEngine} {o : Nat} {size : Int} {x : TradeExecution}
    {b : Bool} (h : validateExecution e o size x = .ok b) :
    (b = false → x.size = 0) ∧
    (b = true → saturating_abs_i128 x.size ≤ saturating_abs_i128 size ∧ (0 < x.size ↔ 0 < size)) := by
  unfold validateExecution at h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := ex_bind_ok.mp h
  split at h
  · cases h; simp_all
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hs
  split at h
  · cases h
  cases h
  refine ⟨by simp, fun _ => ⟨by omega, ?_⟩⟩
  simp only [bne_iff_ne, ne_eq, Decidable.not_not, decide_eq_decide] at hs
  exact hs

/-- A filled trade's stage chain, unpacked: the engine after the clock advance and the checks,
    the settled engine, the legs and the committed engine. -/
theorem tradeFill_pos {M : Nat} {e e' : RiskEngine} {l u now o p : Nat} {x : Int}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (h : tradeFill M e l u now o p x = .ok e') :
    e'.accounts.size = e.accounts.size ∧
    (acc e' u).position_size = (acc e u).position_size + x ∧
    (acc e' l).position_size = (acc e l).position_size - x ∧
    (∀ j, j ≠ u → j ≠ l → (acc e' j).position_size = (acc e j).position_size) := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨e2, una, lna⟩, h2, fee, _, g, hg, _, _, e3, h3, h4⟩ := h
  have s2 := tradeSettle_samePos h2
  have s4 := tradeAfter_samePos h4
  obtain ⟨hgu, hgl, -, -, -⟩ := tradeLegs_ok hg
  obtain ⟨hz, h3u, h3l, h3o, -⟩ :=
    tradeCommit_pos hul (s2.size ▸ hu) (s2.size ▸ hl) h3
  refine ⟨by rw [s4.size, hz, s2.size], ?_, ?_, fun j hju hjl => ?_⟩
  · rw [s4.pos, h3u, hgu, s2.pos]
  · rw [s4.pos, h3l, hgl, s2.pos]
  · rw [s4.pos, h3o j hju hjl, s2.pos]

/-- **A trade is zero-sum in positions.** Whatever the matcher returns, a successful
    `execute_trade` moves the user's position by some `d` and the LP's by exactly `−d`, leaves every
    other account's position untouched, and `d` is never larger than the requested size nor in the
    opposite direction (`d = 0` is the matcher's no-fill).
    Hypothesis `hM`: part of `RiskEngine.WF` — the slab holds exactly `M` slots, fixed at
    initialisation. -/
theorem execute_trade_positions {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int}
    (hM : e.accounts.size = M)
    (h : execute_trade M matcher e l u now o size = .ok e') :
    ∃ d : Int, saturating_abs_i128 d ≤ saturating_abs_i128 size ∧ (d = 0 ∨ (0 < d ↔ 0 < size)) ∧
      (acc e' u).position_size = (acc e u).position_size + d ∧
      (acc e' l).position_size = (acc e l).position_size - d ∧
      ∀ j, j ≠ u → j ≠ l → (acc e' j).position_size = (acc e j).position_size := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, _, b, hb, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  obtain ⟨hl, hu, hul, _⟩ := tradeChecks_ok hc
  have hv := validateExecution_ok hb
  cases b with
  | false =>
    simp only [Bool.not_false, ite_true] at h
    cases h
    refine ⟨0, ?_, Or.inl rfl, by unfold acc; simp, by unfold acc; simp, fun _ _ _ => rfl⟩
    unfold saturating_abs_i128 I128_MIN I128_MAX
    split <;> split <;> omega
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    obtain ⟨hab, hsg⟩ := hv.2 rfl
    obtain ⟨-, hpu, hpl, hpo⟩ := tradeFill_pos hul (by simp; omega) (by simp; omega) h
    exact ⟨x.size, hab, Or.inr hsg, hpu, hpl, hpo⟩


/-- `f 0 + … + f (n − 1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

/-- The absolute position of slot `j` as `total_open_interest` counts it (`saturating_abs` then
    `as u128`). -/
def absPos (e : RiskEngine) (j : Nat) : Nat := (saturating_abs_i128 (acc e j).position_size).toNat

/-- The open-interest aggregate equals the sum of absolute positions over the `M` slots. -/
def OIExact (M : Nat) (e : RiskEngine) : Prop := e.total_open_interest = sumTo M (absPos e)

/-- Every slot's position is within `MAX_POSITION_ABS`. -/
def PosBounded (e : RiskEngine) : Prop :=
  ∀ j, saturating_abs_i128 (acc e j).position_size ≤ (MAX_POSITION_ABS : Int)

theorem sumTo_congr {n : Nat} {f g : Nat → Nat} (h : ∀ j, f j = g j) : sumTo n f = sumTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumTo, ih, h]

theorem sumTo_le {n B : Nat} {f : Nat → Nat} (h : ∀ j, f j ≤ B) : sumTo n f ≤ n * B := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, Nat.succ_mul]; have := h n; omega

theorem sumTo_two {n u l : Nat} {f g : Nat → Nat} (hul : u ≠ l)
    (h : ∀ j, j ≠ u → j ≠ l → f j = g j) :
    sumTo n g + (if u < n then f u else 0) + (if l < n then f l else 0) =
      sumTo n f + (if u < n then g u else 0) + (if l < n then g l else 0) := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    simp only [sumTo]
    by_cases hu : n = u
    · subst hu
      have hl' : (l < n + 1) = (l < n) := by apply propext; omega
      simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, hl'] at ih ⊢
      omega
    by_cases hl : n = l
    · subst hl
      have hu' : (u < n + 1) = (u < n) := by apply propext; omega
      simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, hu'] at ih ⊢
      omega
    have hu' : (u < n + 1) = (u < n) := by apply propext; omega
    have hl' : (l < n + 1) = (l < n) := by apply propext; omega
    simp only [hu', hl', h n hu hl]
    omega

theorem SamePos.oiExact {M : Nat} {e e' : RiskEngine} (hs : SamePos e e') (h : OIExact M e) :
    OIExact M e' := by
  unfold OIExact at *
  rw [hs.oi, h]
  exact sumTo_congr fun j => by unfold absPos; rw [hs.pos]

theorem SamePos.posBounded {e e' : RiskEngine} (hs : SamePos e e') (h : PosBounded e) :
    PosBounded e' := fun j => by rw [hs.pos]; exact h j

theorem tradeFill_oi {M : Nat} {e e' : RiskEngine} {l u now o p : Nat} {x : Int}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (h : tradeFill M e l u now o p x = .ok e') :
    deltaUpdate e.total_open_interest (absPos e u + absPos e l) (absPos e' u + absPos e' l) =
      .ok e'.total_open_interest ∧
    saturating_abs_i128 (acc e' u).position_size ≤ (MAX_POSITION_ABS : Int) ∧
    saturating_abs_i128 (acc e' l).position_size ≤ (MAX_POSITION_ABS : Int) := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨e2, una, lna⟩, h2, fee, _, g, hg, _, _, e3, h3, h4⟩ := h
  have s2 := tradeSettle_samePos h2
  have s4 := tradeAfter_samePos h4
  obtain ⟨-, -, hbu, hbl, -⟩ := tradeLegs_ok hg
  obtain ⟨-, h3u, h3l, -, hd⟩ := tradeCommit_pos hul (s2.size ▸ hu) (s2.size ▸ hl) h3
  unfold absPos
  rw [s4.pos, s4.pos, s4.oi, h3u, h3l, ← s2.oi]
  exact ⟨hd, hbu, hbl⟩

/-- **Open interest stays exact through a trade.** If `total_open_interest` equals the sum of
    absolute positions before `execute_trade`, it still does after it, and every position stays
    within `MAX_POSITION_ABS`.
    Hypotheses: `hM` (part of `RiskEngine.WF`: the slab has exactly `M` slots), `hMb` (`M` is one of
    the three compile-time `MAX_ACCOUNTS`, at most 4096), `hb` (every position within
    `MAX_POSITION_ABS`; preserved here, and every position write in the trade path checks it). -/
theorem execute_trade_oi {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (hM : e.accounts.size = M) (hMb : M ≤ MAX_ACCOUNTS_PROD)
    (hb : PosBounded e) (hoi : OIExact M e)
    (h : execute_trade M matcher e l u now o size = .ok e') : OIExact M e' ∧ PosBounded e' := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, _, b, _, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  have s1 : SamePos e { e with current_slot := now } := SamePos.of_accounts rfl rfl
  have hoi1 := s1.oiExact hoi
  have hb1 := s1.posBounded hb
  obtain ⟨hl, hu, hul, _⟩ := tradeChecks_ok hc
  cases b with
  | false =>
    simp only [Bool.not_false, ite_true] at h
    cases h
    exact ⟨hoi1, hb1⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    have hM1 : ({ e with current_slot := now } : RiskEngine).accounts.size = M := hM
    generalize { e with current_slot := now } = e1 at h hoi1 hb1 hM1
    obtain ⟨-, -, -, hpo⟩ := tradeFill_pos hul (by omega) (by omega) h
    obtain ⟨hd, hbu, hbl⟩ := tradeFill_oi hul (by omega) (by omega) h
    have hbe' : PosBounded e' := fun j => by
      by_cases hju : j = u
      · subst hju; exact hbu
      by_cases hjl : j = l
      · subst hjl; exact hbl
      rw [hpo j hju hjl]; exact hb1 j
    refine ⟨?_, hbe'⟩
    have htwo := sumTo_two (n := M) (f := absPos e1) (g := absPos e') hul
      (fun j hju hjl => by unfold absPos; rw [hpo j hju hjl])
    simp only [hu, hl, ite_true] at htwo
    have hle := sumTo_le (n := M) (f := absPos e') (B := MAX_POSITION_ABS)
      (fun j => by unfold absPos; have := hbe' j; omega)
    have hcap : M * MAX_POSITION_ABS < 2 ^ 128 := by
      have := Nat.mul_le_mul_right MAX_POSITION_ABS hMb
      unfold MAX_ACCOUNTS_PROD MAX_POSITION_ABS at *; omega
    unfold OIExact at hoi1 ⊢
    rw [hoi1] at hd
    obtain ⟨hinc, hdec⟩ := deltaUpdate_ok hd
    by_cases hgt : absPos e' u + absPos e' l > absPos e1 u + absPos e1 l
    · rw [hinc hgt, u128_sat_add_eq (by omega)]; omega
    · have := hdec hgt; omega

theorem setAcc_samePos {e : RiskEngine} {i : Nat} {a : Account}
    (ha : a.position_size = (acc e i).position_size) : SamePos e (setAcc e i a) := by
  refine ⟨fun j => ?_, by simp, rfl⟩
  rw [acc_setAcc]; split
  · rename_i hh; obtain ⟨rfl, _⟩ := hh; exact ha
  · rfl

theorem depositFeeCore_pos {f : Nat} {a : Account} {amt now : Nat} :
    (depositFeeCore f a amt now).1.position_size = a.position_size := by
  unfold depositFeeCore; dsimp only
  split <;> split <;> rfl

theorem slot_samePos {e : RiskEngine} {s : Nat} : SamePos e { e with current_slot := s } :=
  SamePos.of_accounts rfl rfl

theorem vault_samePos {e : RiskEngine} {v : Nat} : SamePos e { e with vault := v } :=
  SamePos.of_accounts rfl rfl

theorem touch_account_full_samePos {M : Nat} {e e' : RiskEngine} {i now o : Nat}
    (h : touch_account_full M e i now o = .ok e') : SamePos e e' := by
  unfold touch_account_full at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, ⟨e5, p5⟩, h5, e6, h6, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  have s : SamePos e (pay_fee_debt_from_capital e6 i) := by
    refine SamePos.trans ?_ pay_fee_debt_samePos
    refine SamePos.trans ?_ (settle_warmup_to_capital_samePos h6)
    refine SamePos.trans ?_ (settle_maintenance_fee_samePos h5)
    refine SamePos.trans ?_ (restartWarmupIf_samePos h4)
    refine SamePos.trans ?_ (settle_mark_to_oracle_samePos h3)
    exact slot_samePos.trans (touch_account_samePos h2)
  split at h
  · split at h
    · cases h
    · simp only [ex_pure_ok] at h; exact h ▸ s
  · simp only [ex_pure_ok] at h; exact h ▸ s

/-- **Deposits never move positions or open interest.** -/
theorem deposit_samePos {M : Nat} {e e' : RiskEngine} {idx amount now : Nat}
    (h : deposit M e idx amount now = .ok e') : SamePos e e' := by
  unfold deposit at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, e2, hw, rfl⟩ := h
  refine SamePos.trans ?_ pay_fee_debt_samePos
  refine SamePos.trans ?_ (settle_warmup_to_capital_samePos hw)
  refine SamePos.trans ?_ set_capital_samePos
  refine SamePos.trans ?_ vault_samePos
  refine SamePos.trans ?_ creditInsurance_samePos
  exact slot_samePos.trans (setAcc_samePos depositFeeCore_pos)

theorem withdrawCommit_samePos {e e' : RiskEngine} {idx amount o : Nat}
    (h : withdrawCommit e idx amount o = .ok e') : SamePos e e' := by
  unfold withdrawCommit at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact set_capital_samePos.trans vault_samePos

/-- **Withdrawals never move positions or open interest.** -/
theorem withdraw_samePos {M : Nat} {e e' : RiskEngine} {idx amount now o : Nat}
    (h : withdraw M e idx amount now o = .ok e') : SamePos e e' := by
  unfold withdraw at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok] at h
  obtain ⟨e2, h2, h⟩ := h
  exact slot_samePos.trans ((touch_account_full_samePos h2).trans (withdrawCommit_samePos h))

/-- **Insurance top-ups never move positions or open interest.** -/
theorem top_up_samePos {e e' : RiskEngine} {amount : Nat} {b : Bool}
    (h : top_up_insurance_fund e amount = .ok (e', b)) : SamePos e e' := by
  unfold top_up_insurance_fund at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨_, _, rfl, _⟩ := h
  exact SamePos.of_accounts rfl rfl

theorem advance_slot_samePos {e : RiskEngine} {s : Nat} : SamePos e (advance_slot e s) :=
  SamePos.of_accounts rfl rfl

/-- **Open interest is exact after every operation of this range.** If `total_open_interest`
    equals the sum of absolute positions (and positions are bounded) before any deposit,
    withdrawal, trade, loss settlement, warmup conversion, insurance top-up or slot advance, the
    same holds after it. Hypotheses as in `execute_trade_oi`. -/
theorem oi_exact_preserved {M : Nat} {e : RiskEngine} (hM : e.accounts.size = M)
    (hMb : M ≤ MAX_ACCOUNTS_PROD) (hb : PosBounded e) (hoi : OIExact M e) :
    (∀ idx amt now e', deposit M e idx amt now = .ok e' → OIExact M e' ∧ PosBounded e') ∧
    (∀ idx amt now o e', withdraw M e idx amt now o = .ok e' → OIExact M e' ∧ PosBounded e') ∧
    (∀ matcher l u now o size e', execute_trade M matcher e l u now o size = .ok e' →
      OIExact M e' ∧ PosBounded e') ∧
    (∀ idx e', settle_loss_only M e idx = .ok e' → OIExact M e' ∧ PosBounded e') ∧
    (∀ idx e', settle_warmup_to_capital M e idx = .ok e' → OIExact M e' ∧ PosBounded e') ∧
    (∀ amt e' b, top_up_insurance_fund e amt = .ok (e', b) → OIExact M e' ∧ PosBounded e') ∧
    (∀ s, OIExact M (advance_slot e s) ∧ PosBounded (advance_slot e s)) := by
  have k : ∀ {e'}, SamePos e e' → OIExact M e' ∧ PosBounded e' :=
    fun hs => ⟨hs.oiExact hoi, hs.posBounded hb⟩
  exact ⟨fun _ _ _ _ h => k (deposit_samePos h), fun _ _ _ _ _ h => k (withdraw_samePos h),
    fun _ _ _ _ _ _ _ h => execute_trade_oi hM hMb hb hoi h,
    fun _ _ h => k (settle_loss_only_samePos h), fun _ _ h => k (settle_warmup_to_capital_samePos h),
    fun _ _ _ h => k (top_up_samePos h), fun _ => k advance_slot_samePos⟩


section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem fundingPayStep_vault {d : Int} (h : fundingPayStep e i d = .ok e') : e'.vault = e.vault := by
  unfold fundingPayStep at h
  split at h
  · simp only [ex_bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at h)
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl
    · obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  · simp only [ex_pure_ok] at h; subst h; rfl

theorem touch_account_vault (h : touch_account M e i = .ok e') : e'.vault = e.vault := by
  unfold touch_account at h
  split at h
  · cases h
  · unfold settle_account_funding at h
    simp only [ex_bind_ok, ex_pure_ok] at h
    obtain ⟨_, _, e1, h1, rfl⟩ := h
    exact (modAcc_vault).trans (fundingPayStep_vault h1)

theorem settle_mark_to_oracle_vault {o : Nat} (h : settle_mark_to_oracle M e i o = .ok e') :
    e'.vault = e.vault := by
  unfold settle_mark_to_oracle at h
  split at h
  · cases h
  split at h
  · cases h; rfl
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  rfl

theorem update_warmup_slope_vault (h : update_warmup_slope M e i = .ok e') : e'.vault = e.vault := by
  unfold update_warmup_slope at h
  split at h
  · cases h
  · cases h; rfl

theorem restartWarmupIf_vault {b : Bool} (h : restartWarmupIf M e i b = .ok e') :
    e'.vault = e.vault := by
  unfold restartWarmupIf at h
  split at h
  · exact update_warmup_slope_vault h
  · cases h; rfl

theorem settle_maintenance_fee_vault {now o paid : Nat}
    (h : settle_maintenance_fee M e i now o = .ok (e', paid)) : e'.vault = e.vault := by
  unfold settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have : e' = (maintenanceFeeCharge e i now (u64_sat_sub now (acc e i).last_fee_slot)).1 := by
      rw [h]
    rw [this]; unfold maintenanceFeeCharge; dsimp only; split <;> rfl

theorem touch_account_full_vault {now o : Nat} (h : touch_account_full M e i now o = .ok e') :
    e'.vault = e.vault := by
  unfold touch_account_full at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, ⟨e5, p5⟩, h5, e6, h6, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  have s : (pay_fee_debt_from_capital e6 i).vault = e.vault := by
    rw [vault_pay_fee_debt, settle_warmup_to_capital_vault h6, settle_maintenance_fee_vault h5,
      restartWarmupIf_vault h4, settle_mark_to_oracle_vault h3, touch_account_vault h2]
  split at h
  · split at h
    · cases h
    · simp only [ex_pure_ok] at h; exact h ▸ s
  · simp only [ex_pure_ok] at h; exact h ▸ s
end

theorem acc_set_capital_self {e : RiskEngine} {i c : Nat} (hi : i < e.accounts.size) :
    acc (set_capital e i c) i = { acc e i with capital := c } := by
  unfold set_capital; dsimp only; rw [acc_modAcc]
  rw [ite_cond_eq_true _ _ (eq_true ⟨rfl, hi⟩)]; rfl

theorem withdrawCommit_ok {e e' : RiskEngine} {idx amount o : Nat}
    (hi : idx < e.accounts.size) (h : withdrawCommit e idx amount o = .ok e') :
    amount ≤ (acc e idx).capital ∧
    (acc e' idx).capital = sub_u128 (acc e idx).capital amount ∧
    e'.vault = sub_u128 e.vault amount ∧
    ((acc e idx).position_size ≠ 0 →
      mul_u128 (notionalAt (acc e idx).position_size o) e.params.initial_margin_bps / 10000 ≤
      withdrawEquityAfter e (sub_u128 (acc e idx).capital amount) (acc e idx).pnl
        (acc e idx).position_size (acc e idx).entry_price (acc e idx).fee_credits o) ∧
    ((acc e' idx).position_size ≠ 0 → is_above_maintenance_margin_mtm e' (acc e' idx) o = true) := by
  unfold withdrawCommit at h
  dsimp only at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  split at h
  · cases h
  rename_i h3
  cases h
  refine ⟨by omega, ?_, rfl, fun hp => by
    simp only [not_and, Nat.not_lt] at h2; exact h2 hp, fun hp => ?_⟩
  · show (acc (set_capital e idx _) idx).capital = _
    rw [acc_set_capital_self hi]
  · simp only [not_and, Bool.not_eq_true', Bool.not_eq_false] at h3
    exact h3 hp

/-- **A withdrawal pays out at most the settled capital, takes exactly that amount from the
    vault, and never leaves a position under margin.** After full settlement (`et`), the amount is
    at most the account's capital, the account's capital drops by exactly the amount, the vault
    drops by exactly the amount, the account had initial margin on the post-withdrawal equity, and
    any remaining position is strictly above maintenance margin.
    Hypotheses: `hM` and `hv` are parts of `RiskEngine.WF` (slab of `M` slots; `vault` is a
    `u128`). The capital equality is stated for a `u128` settled capital (the Rust field type). -/
theorem withdraw_spec {M : Nat} {e e' : RiskEngine} {idx amount now o : Nat}
    (hM : e.accounts.size = M) (hv : e.vault < 2 ^ 128)
    (h : withdraw M e idx amount now o = .ok e') :
    ∃ et, touch_account_full M { e with current_slot := now } idx now o = .ok et ∧
      amount ≤ (acc et idx).capital ∧
      ((acc et idx).capital < 2 ^ 128 → (acc e' idx).capital + amount = (acc et idx).capital) ∧
      e'.vault = e.vault - amount ∧
      ((acc et idx).position_size ≠ 0 →
        mul_u128 (notionalAt (acc et idx).position_size o) et.params.initial_margin_bps / 10000 ≤
        withdrawEquityAfter et (sub_u128 (acc et idx).capital amount) (acc et idx).pnl
          (acc et idx).position_size (acc et idx).entry_price (acc et idx).fee_credits o) ∧
      ((acc e' idx).position_size ≠ 0 →
        is_above_maintenance_margin_mtm e' (acc e' idx) o = true) := by
  unfold withdraw at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · simp [ex_throw_bind_ok] at h
  rename_i hu
  simp only [ex_bind_ok] at h
  obtain ⟨et, ht, h⟩ := h
  have hi : idx < et.accounts.size := by
    rw [(touch_account_full_samePos ht).size]
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hu
    have := is_used_lt (by simpa using hu); show idx < e.accounts.size; omega
  obtain ⟨ha, hc, hvv, him, hmm⟩ := withdrawCommit_ok hi h
  refine ⟨et, ht, ha, fun hc' => ?_, ?_, him, hmm⟩
  · rw [hc, sub_u128, u128_sat_sub_spec hc']; omega
  · rw [hvv, sub_u128, touch_account_full_vault ht, u128_sat_sub_spec hv]


theorem settle_loss_only_vault {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : settle_loss_only M e i = .ok e') : e'.vault = e.vault := by
  unfold settle_loss_only at h
  split at h
  · cases h
  · cases h; simp

theorem tradeSettle_vault {M : Nat} {e e' : RiskEngine} {l u now o una lna : Nat}
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) : e'.vault = e.vault := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  rw [← he, settle_maintenance_fee_vault h8, settle_maintenance_fee_vault h7, restartWarmupIf_vault h6,
    restartWarmupIf_vault h5, settle_mark_to_oracle_vault h4, settle_mark_to_oracle_vault h3,
    touch_account_vault h2, touch_account_vault h1]

theorem tradeAfter_vault {M : Nat} {e e' : RiskEngine} {l u una lna : Nat} {g : TradeLegs}
    (h : tradeAfter M e l u g una lna = .ok e') : e'.vault = e.vault := by
  unfold tradeAfter at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  rw [update_warmup_slope_vault h, update_warmup_slope_vault h7, settle_warmup_to_capital_vault h6,
    settle_warmup_to_capital_vault h5, settle_loss_only_vault h4, settle_loss_only_vault h3,
    restartWarmupIf_vault h2, restartWarmupIf_vault h1]

/-- The commit moves the fee only from the user's capital into insurance: the vault is
    untouched, insurance balance and fee revenue each grow by the fee, the user's capital becomes
    the post-fee leg, and every other account's capital is unchanged. -/
theorem tradeCommit_money {e e' : RiskEngine} {l u o fee : Nat} {ou ol : Int} {g : TradeLegs}
    (hul : u ≠ l) (hu : u < e.accounts.size)
    (h : tradeCommit e l u o fee ou ol g = .ok e') :
    e'.vault = e.vault ∧
    e'.insurance_fund.balance = add_u128 e.insurance_fund.balance fee ∧
    e'.insurance_fund.fee_revenue = add_u128 e.insurance_fund.fee_revenue fee ∧
    (acc e' u).capital = g.new_user_capital ∧
    (∀ j, j ≠ u → (acc e' j).capital = (acc e j).capital) := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨oi, _, net, _, sa, _, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, ?_, fun j hju => ?_⟩
  · show (acc (setAcc (setAcc e u _) l _) u).capital = _
    rw [acc_setAcc_ne (Ne.symm hul), acc_setAcc_self hu]
  · show (acc (setAcc (setAcc e u _) l _) j).capital = _
    rw [acc_setAcc]
    split
    · rename_i hh; obtain ⟨rfl, _⟩ := hh; rfl
    · rw [acc_setAcc_ne (Ne.symm hju)]

theorem tradeLegs_capital {user lp : Account} {o p fee : Nat} {x : Int} {g : TradeLegs}
    (h : tradeLegs user lp o p fee x = .ok g) : g.new_user_capital + fee = user.capital := by
  unfold tradeLegs at h
  simp only [ex_bind_ok, okOr_ok] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, c, hc, rfl⟩ := h
  unfold u128_checked_sub chkU at hc
  split at hc
  · cases hc; simp only; omega
  · cases hc

/-- **Trading never moves money into or out of the vault.** A successful `execute_trade`
    (fill or no-fill) leaves `vault` exactly as it was; fees and PnL are only re-attributed inside
    it. -/
theorem execute_trade_vault {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (hM : e.accounts.size = M)
    (h : execute_trade M matcher e l u now o size = .ok e') : e'.vault = e.vault := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, _, b, _, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  obtain ⟨hl, hu, hul, _⟩ := tradeChecks_ok hc
  cases b with
  | false => simp only [Bool.not_false, ite_true] at h; cases h; rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    unfold tradeFill at h
    simp only [ex_bind_ok] at h
    obtain ⟨⟨e2, una, lna⟩, h2, fee, _, g, hg, _, _, e3, h3, h4⟩ := h
    have s2 := tradeSettle_samePos h2
    rw [tradeAfter_vault h4, (tradeCommit_money hul (by rw [s2.size]; exact hM ▸ hu) h3).1,
      tradeSettle_vault h2]

/-- **The trading fee goes only to insurance.** In a filled trade, between settlement (`es`) and
    the post-trade settlement (`ec` → `e'`), the commit takes exactly `fee` from the user's
    capital, adds exactly `fee` to the insurance balance and to fee revenue, and leaves the vault
    and every other account's capital unchanged. -/
theorem tradeFill_fee {M : Nat} {e e' : RiskEngine} {l u now o p : Nat} {x : Int}
    (hul : u ≠ l) (hu : u < e.accounts.size) (h : tradeFill M e l u now o p x = .ok e') :
    ∃ es una lna fee g ec, tradeSettle M e l u now o = .ok (es, una, lna) ∧
      tradeFee es.params.trading_fee_bps p x = .ok fee ∧
      tradeCommit es l u o fee (acc e u).position_size (acc e l).position_size g = .ok ec ∧
      tradeAfter M ec l u g una lna = .ok e' ∧
      ec.vault = es.vault ∧
      ec.insurance_fund.balance = add_u128 es.insurance_fund.balance fee ∧
      ec.insurance_fund.fee_revenue = add_u128 es.insurance_fund.fee_revenue fee ∧
      (acc ec u).capital + fee = (acc es u).capital ∧
      (∀ j, j ≠ u → (acc ec j).capital = (acc es j).capital) := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨es, una, lna⟩, h2, fee, hf, g, hg, _, _, ec, h3, h4⟩ := h
  have s2 := tradeSettle_samePos h2
  obtain ⟨hv, hb, hr, hcu, hco⟩ := tradeCommit_money hul (by rw [s2.size]; exact hu) h3
  refine ⟨es, una, lna, fee, g, ec, h2, hf, h3, h4, hv, hb, hr, ?_, hco⟩
  rw [hcu]; exact tradeLegs_capital hg

/-- The haircut the post-trade margin check uses (`colada.rs:3186–3209`). -/
def tradeHaircutOf (e : RiskEngine) (user lp : Account) (g : TradeLegs) : Nat × Nat :=
  projectedHaircut e (projectPnlPosTot e.pnl_pos_tot (posPart user.pnl) (posPart g.new_user_pnl)
    (posPart lp.pnl) (posPart g.new_lp_pnl))

/-- **The trade's margin refusal is exactly the margin condition.** The post-trade margin step
    accepts if and only if each side that still holds a position has equity (on the projected
    haircut, net of fee debt) strictly above its required margin — initial margin
    (`initial_margin_bps`) when the trade grows or flips that side's position, maintenance margin
    otherwise — and when it refuses, the error is `Undercollateralized`. -/
theorem tradeMarginChecks_iff {e : RiskEngine} {user lp : Account} {o : Nat} {g : TradeLegs} :
    (tradeMarginChecks e user lp o g = .ok () ↔
      (g.new_user_position ≠ 0 →
        tradeMarginRequired e.params user.position_size g.new_user_position o <
          tradeSideEquity (tradeHaircutOf e user lp g) g.new_user_capital g.new_user_pnl
            user.fee_credits) ∧
      (g.new_lp_position ≠ 0 →
        tradeMarginRequired e.params lp.position_size g.new_lp_position o <
          tradeSideEquity (tradeHaircutOf e user lp g) lp.capital g.new_lp_pnl lp.fee_credits)) ∧
    (tradeMarginChecks e user lp o g = .ok () ∨
      tradeMarginChecks e user lp o g = .error .Undercollateralized) := by
  unfold tradeMarginChecks tradeHaircutOf
  dsimp only
  generalize projectedHaircut e _ = H
  by_cases h1 : g.new_user_position ≠ 0 <;> by_cases h2 : g.new_lp_position ≠ 0 <;>
  by_cases h3 : tradeSideEquity H g.new_user_capital g.new_user_pnl user.fee_credits ≤
      tradeMarginRequired e.params user.position_size g.new_user_position o <;>
  by_cases h4 : tradeSideEquity H lp.capital g.new_lp_pnl lp.fee_credits ≤
      tradeMarginRequired e.params lp.position_size g.new_lp_position o <;>
  simp only [h1, h2, h3, h4, ne_eq, not_false_eq_true, ite_true, ite_false,
    bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure] <;>
  simp_all <;> omega

/-- **An insurance top-up credits exactly the amount to both vault and insurance and touches
    nothing else that holds money.** Capital, `c_tot`, PnL and fee revenue are unchanged; the flag
    is whether insurance now strictly exceeds the risk-reduction threshold; the vault still covers
    capital plus insurance if it did before. -/
theorem top_up_spec {e e' : RiskEngine} {amount : Nat} {b : Bool}
    (h : top_up_insurance_fund e amount = .ok (e', b)) :
    e'.vault = e.vault + amount ∧
    e'.insurance_fund.balance = e.insurance_fund.balance + amount ∧
    e'.insurance_fund.fee_revenue = e.insurance_fund.fee_revenue ∧
    e'.accounts = e.accounts ∧ e'.c_tot = e.c_tot ∧ e'.pnl_pos_tot = e.pnl_pos_tot ∧
    b = decide (e'.insurance_fund.balance > e.params.risk_reduction_threshold) ∧
    (Conserved e → Conserved e') := by
  unfold top_up_insurance_fund at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨_, hin, rfl, rfl⟩ := h
  have hb := check_inflow_ok hin
  simp only [add_u128, u128_sat_add_eq hb.1, u128_sat_add_eq hb.2.1, true_and]
  intro hc
  unfold Conserved at *; dsimp only; omega


/-- **A top-up keeps the engine well-formed.** Every field stays inside its Rust integer type and
    the slab shape is unchanged. -/
theorem top_up_wf {M : Nat} {e e' : RiskEngine} {amount : Nat} {b : Bool}
    (hw : RiskEngine.WF M e) (h : top_up_insurance_fund e amount = .ok (e', b)) :
    RiskEngine.WF M e' := by
  unfold top_up_insurance_fund at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨_, hin, rfl, rfl⟩ := h
  have hb := check_inflow_ok hin
  obtain ⟨h1, ⟨h2a, h2b⟩, rest⟩ := hw
  refine ⟨?_, ⟨?_, h2b⟩, rest⟩
  · show add_u128 e.vault amount < 2 ^ 128
    rw [add_u128, u128_sat_add_eq hb.1]; exact hb.1
  · show add_u128 e.insurance_fund.balance amount < 2 ^ 128
    rw [add_u128, u128_sat_add_eq hb.2.1]; exact hb.2.1

/-- **Advancing the clock keeps the engine well-formed** (the slot saturates at `u64::MAX`). -/
theorem advance_slot_wf {M : Nat} {e : RiskEngine} {s : Nat} (hw : RiskEngine.WF M e) :
    RiskEngine.WF M (advance_slot e s) := by
  obtain ⟨h1, h2, h3, _, rest⟩ := hw
  refine ⟨h1, h2, h3, ?_, rest⟩
  show u64_sat_add e.current_slot s < 2 ^ 64
  unfold u64_sat_add satU; split <;> (try split) <;> omega


/-- The account's positive PnL is part of `pnl_pos_tot` and its PnL fits `i128` from above. -/
structure PPAt (e : RiskEngine) (i : Nat) : Prop where
  pp : posPart (acc e i).pnl ≤ e.pnl_pos_tot
  max : (acc e i).pnl ≤ I128_MAX

theorem chkI_le_max {x c : Int} (h : chkI 128 x = some c) : c ≤ I128_MAX := by
  unfold chkI at h; split at h
  · cases h; unfold I128_MAX; omega
  · cases h

theorem posPart_le_max {p : Int} (hp : p ≤ I128_MAX) : posPart p < 2 ^ 127 := by
  unfold posPart I128_MAX at *; split <;> omega

theorem ppt_after_set {ppt np op : Nat} (hop : op ≤ ppt) (hnp : np < 2 ^ 127) (hop' : op < 2 ^ 127) :
    np ≤ u128_sat_sub (u128_sat_add ppt np) op := by
  have hlt : u128_sat_add ppt np < 2 ^ 128 := u128_sat_add_lt
  rw [u128_sat_sub_spec hlt]
  unfold u128_sat_add satU
  split
  · omega
  · split <;> omega

section
variable {e : RiskEngine} {i : Nat}

theorem modAcc_ppAt {f : Account → Account} (hf : ∀ a, (f a).pnl = a.pnl) (h : PPAt e i) :
    PPAt (modAcc e i f) i := by
  have hq : (acc (modAcc e i f) i).pnl = (acc e i).pnl := by
    rw [acc_modAcc]; split
    · exact hf _
    · rfl
  exact ⟨by rw [hq]; simpa using h.pp, by rw [hq]; exact h.max⟩

theorem set_capital_ppAt {c : Nat} (h : PPAt e i) : PPAt (set_capital e i c) i :=
  ⟨by rw [set_capital_pnl]; simpa using h.pp, by rw [set_capital_pnl]; exact h.max⟩

theorem creditInsurance_ppAt {p : Nat} (h : PPAt e i) : PPAt (creditInsurance e p) i :=
  ⟨h.pp, h.max⟩

theorem set_pnl_ppAt {p : Int} (h : PPAt e i) (hp : p ≤ I128_MAX) : PPAt (set_pnl e i p) i := by
  have hold := h.pp
  have hmo := h.max
  unfold set_pnl; dsimp only
  generalize hX : u128_sat_sub (u128_sat_add e.pnl_pos_tot (posPart p)) (posPart (acc e i).pnl) = X
  have hX' : posPart p ≤ X := by
    subst hX
    exact ppt_after_set hold (posPart_le_max hp) (posPart_le_max hmo)
  constructor
  · simp only [modAcc_pnl_pos_tot]
    rw [acc_modAcc]; split
    · exact hX'
    · rename_i hn
      have hi : ¬ i < e.accounts.size := fun hi => hn ⟨rfl, hi⟩
      show posPart (acc e i).pnl ≤ X
      rw [acc_oob hi]; simp [empty_account, posPart]
  · rw [acc_modAcc]; split
    · exact hp
    · exact hmo

/-- Moving `pay ≤ capital` from an account's capital into insurance keeps `ConsAt`. -/
theorem moveToIns_consAt {pay : Nat} (h : ConsAt e i) (hp : pay ≤ (acc e i).capital) :
    ConsAt (creditInsurance (set_capital e i (u128_sat_sub (acc e i).capital pay)) pay) i := by
  have hcap := h.cap
  have hc := h.cons
  have hct : e.c_tot < 2 ^ 128 := by have := h.vault; omega
  have hcl : (acc e i).capital < 2 ^ 128 := by omega
  rw [u128_sat_sub_spec hcl]
  obtain ⟨s1, s2, s3⟩ := set_capital_spec (c := (acc e i).capital - pay) hcap (by omega) hct
  have hb := @creditInsurance_balance (set_capital e i ((acc e i).capital - pay)) pay
  refine ⟨?_, ?_, by simpa using h.vault⟩
  · simp only [creditInsurance_c_tot, creditInsurance_vault, set_capital_vault,
      set_capital_insurance] at hb ⊢
    omega
  · exact s2

/-- Combined step invariant for the settlement path. -/
structure CP (e : RiskEngine) (i : Nat) : Prop where
  cons : ConsAt e i
  pp : PPAt e i

variable {M : Nat} {e' : RiskEngine}

theorem fundingPayStep_cp {d : Int} (h : CP e i) (hs : fundingPayStep e i d = .ok e') : CP e' i := by
  unfold fundingPayStep at hs
  split at hs
  · simp only [ex_bind_ok] at hs
    obtain ⟨_, _, hs⟩ := hs
    split at hs
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at hs)
    · obtain ⟨_, _, _, _, np, hnp, rfl⟩ := hs
      have hnp := okOr_ok.mp hnp
      unfold i128_checked_sub at hnp
      exact ⟨set_pnl_consAt h.cons, set_pnl_ppAt h.pp (chkI_le_max hnp)⟩
    · obtain ⟨_, _, np, hnp, rfl⟩ := hs
      have hnp := okOr_ok.mp hnp
      unfold i128_checked_sub at hnp
      exact ⟨set_pnl_consAt h.cons, set_pnl_ppAt h.pp (chkI_le_max hnp)⟩
  · simp only [ex_pure_ok] at hs; subst hs; exact h

theorem touch_account_cp (h : CP e i) (hs : touch_account M e i = .ok e') : CP e' i := by
  unfold touch_account at hs
  split at hs
  · cases hs
  unfold settle_account_funding at hs
  simp only [ex_bind_ok, ex_pure_ok] at hs
  obtain ⟨_, _, e1, h1, rfl⟩ := hs
  have h1' := fundingPayStep_cp h h1
  exact ⟨modAcc_consAt (fun _ => rfl) h1'.cons, modAcc_ppAt (fun _ => rfl) h1'.pp⟩

theorem settle_mark_to_oracle_cp {o : Nat} (h : CP e i) (hs : settle_mark_to_oracle M e i o = .ok e') :
    CP e' i := by
  unfold settle_mark_to_oracle at hs
  split at hs
  · cases hs
  split at hs
  · cases hs; exact ⟨modAcc_consAt (fun _ => rfl) h.cons, modAcc_ppAt (fun _ => rfl) h.pp⟩
  simp only [ex_bind_ok, ex_pure_ok, okOr_ok] at hs
  obtain ⟨_, _, np, hnp, rfl⟩ := hs
  unfold i128_checked_add at hnp
  exact ⟨modAcc_consAt (fun _ => rfl) (set_pnl_consAt h.cons),
    modAcc_ppAt (fun _ => rfl) (set_pnl_ppAt h.pp (chkI_le_max hnp))⟩

theorem restartWarmupIf_cp {b : Bool} (h : CP e i) (hs : restartWarmupIf M e i b = .ok e') :
    CP e' i := by
  unfold restartWarmupIf at hs
  split at hs
  · unfold update_warmup_slope at hs
    split at hs
    · cases hs
    · cases hs; exact ⟨modAcc_consAt (fun _ => rfl) h.cons, modAcc_ppAt (fun _ => rfl) h.pp⟩
  · cases hs; exact h

theorem maintenanceFeeCharge_cp {now dt : Nat} (h : CP e i) :
    CP (maintenanceFeeCharge e i now dt).1 i := by
  unfold maintenanceFeeCharge; dsimp only
  generalize hE : (modAcc e i fun a =>
      { a with last_fee_slot := now,
               fee_credits := i128_sat_sub a.fee_credits
                 (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) = E
  have h0 : CP E i := by
    subst hE; exact ⟨modAcc_consAt (fun _ => rfl) h.cons, modAcc_ppAt (fun _ => rfl) h.pp⟩
  split
  · dsimp only
    exact ⟨modAcc_consAt (fun _ => rfl) (moveToIns_consAt h0.cons (Nat.min_le_right _ _)),
      modAcc_ppAt (fun _ => rfl) (creditInsurance_ppAt (set_capital_ppAt h0.pp))⟩
  · exact h0

theorem settle_maintenance_fee_cp {now o paid : Nat} (h : CP e i)
    (hs : settle_maintenance_fee M e i now o = .ok (e', paid)) : CP e' i := by
  unfold settle_maintenance_fee at hs
  split at hs
  · cases hs
  dsimp only at hs
  split at hs
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hs; rw [← hs.1]; exact h
  split at hs
  · cases hs
  · simp only [Except.ok.injEq] at hs
    have : e' = (maintenanceFeeCharge e i now (u64_sat_sub now (acc e i).last_fee_slot)).1 := by
      rw [hs]
    rw [this]; exact maintenanceFeeCharge_cp h
end

theorem touch_account_full_consAt {M : Nat} {e e' : RiskEngine} {i now o : Nat} (h : CP e i)
    (hs : touch_account_full M e i now o = .ok e') : ConsAt e' i := by
  unfold touch_account_full at hs
  simp only [ex_bind_ok] at hs
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, ⟨e5, p5⟩, h5, e6, h6, hs⟩ := hs
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  have c1 : CP { e with current_slot := now } i :=
    ⟨⟨h.cons.cons, h.cons.cap, h.cons.vault⟩, ⟨h.pp.pp, h.pp.max⟩⟩
  have c5 := settle_maintenance_fee_cp (restartWarmupIf_cp (settle_mark_to_oracle_cp
    (touch_account_cp c1 h2) h3) h4) h5
  have c6 : ConsAt e6 i := by
    rw [settle_warmup_to_capital_eq h6]
    exact warmupConvertCore_consAt (settleLossCore_consAt c5.cons) (settleLossCore_pp c5.pp.pp)
  have s := pay_fee_debt_consAt (i := i) c6
  split at hs
  · split at hs
    · cases hs
    · simp only [ex_pure_ok] at hs; exact hs ▸ s
  · simp only [ex_pure_ok] at hs; exact hs ▸ s

theorem withdrawCommit_conserved {e e' : RiskEngine} {idx amount o : Nat} (h : ConsAt e idx)
    (hs : withdrawCommit e idx amount o = .ok e') : Conserved e' := by
  unfold withdrawCommit at hs
  dsimp only at hs
  split at hs
  · cases hs
  rename_i hlt
  split at hs
  · cases hs
  split at hs
  · cases hs
  cases hs
  have hcap := h.cap
  have hc := h.cons
  have hv := h.vault
  have hct : e.c_tot < 2 ^ 128 := by omega
  have hcl : (acc e idx).capital < 2 ^ 128 := by omega
  obtain ⟨s1, _, _⟩ := set_capital_spec (c := sub_u128 (acc e idx).capital amount) hcap
    (by rw [sub_u128, u128_sat_sub_spec hcl]; omega) hct
  rw [sub_u128, u128_sat_sub_spec hcl] at s1
  unfold Conserved
  dsimp only
  simp only [sub_u128, set_capital_vault, set_capital_insurance]
  rw [u128_sat_sub_spec hv, u128_sat_sub_spec hcl]
  omega

/-- **A withdrawal keeps the vault solvent.** If the vault covers all capital plus insurance before
    a withdrawal, it still does after it, whatever funding, mark, maintenance fee, loss or matured
    profit the withdrawal settles first.
    Hypotheses: `hc` — conservation with the account's capital inside `c_tot` and a `u128` vault
    (`check_conservation` and `RiskEngine.WF`); `hp` — the account's positive PnL is part of
    `pnl_pos_tot` and its PnL fits `i128` (`set_pnl` maintains the first, `Account.WF` the
    second). -/
theorem withdraw_conserved {M : Nat} {e e' : RiskEngine} {idx amount now o : Nat}
    (hc : ConsAt e idx) (hp : PPAt e idx) (h : withdraw M e idx amount now o = .ok e') :
    Conserved e' := by
  unfold withdraw at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok] at h
  obtain ⟨e2, h2, h⟩ := h
  have c1 : CP { e with current_slot := now } idx :=
    ⟨⟨hc.cons, hc.cap, hc.vault⟩, ⟨hp.pp, hp.max⟩⟩
  exact withdrawCommit_conserved (touch_account_full_consAt c1 h2) h


/-- **Settling a loss keeps the vault solvent.** A loss only moves capital out (to cover negative
    PnL), so the vault still covers capital plus insurance. Hypothesis `hc` as in
    `withdraw_conserved`. -/
theorem settle_loss_only_conserved {M : Nat} {e e' : RiskEngine} {idx : Nat} (hc : ConsAt e idx)
    (h : settle_loss_only M e idx = .ok e') : ConsAt e' idx := by
  unfold settle_loss_only at h
  split at h
  · cases h
  · cases h; exact settleLossCore_consAt hc

/-- **Converting matured profit keeps the vault solvent.** Profit enters capital only up to the
    haircut share of the vault's surplus, so the vault still covers capital plus insurance.
    Hypotheses: `hc` as in `withdraw_conserved`; `hp` — the account's positive PnL is part of
    `pnl_pos_tot` (`set_pnl` maintains it). -/
theorem settle_warmup_to_capital_conserved {M : Nat} {e e' : RiskEngine} {idx : Nat}
    (hc : ConsAt e idx) (hp : posPart (acc e idx).pnl ≤ e.pnl_pos_tot)
    (h : settle_warmup_to_capital M e idx = .ok e') : ConsAt e' idx := by
  rw [settle_warmup_to_capital_eq h]
  exact warmupConvertCore_consAt (settleLossCore_consAt hc) (settleLossCore_pp hp)


end ColadaEngine.Percolator
