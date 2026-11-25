/-
  Clauses of the engine's written specification (`percolator/spec.md`) that had no theorem on
  the executable model, stated against the model definitions the trace replay runs
  (`Percolator/Utilities.lean`, `Percolator/Trading.lean`, `Percolator/Accounts.lean`).
  The clause map is `docs/SPEC_MAP_SB.md`.
-/
import ColadaEngine.Percolator.Accounts
import ColadaEngine.Percolator.Trading
import ColadaEngine.Percolator.Fees

namespace ColadaEngine.Percolator.SpecMapSB
open ColadaEngine.Percolator
set_option autoImplicit false

/-! ## Small arithmetic facts about the saturating helpers -/

theorem mul_u128_le_mul (a b : Nat) : mul_u128 a b ≤ a * b := by
  unfold mul_u128 u128_sat_mul satU; split <;> (try split) <;> omega

theorem chk_add_some {a b c : Nat} (h : u128_checked_add a b = some c) : c = a + b := by
  unfold u128_checked_add chkU at h
  split at h
  · cases h; omega
  · cases h

theorem mul_u128_eq (a b : Nat) (h : a * b < 2 ^ 128) : mul_u128 a b = a * b := by
  unfold mul_u128 u128_sat_mul satU; split <;> (try split) <;> omega

theorem mul_u128_pos (a b : Nat) (h : 0 < a * b) : 0 < mul_u128 a b := by
  unfold mul_u128 u128_sat_mul satU; split <;> (try split) <;> omega

theorem u128_sat_add_le_max (a b : Nat) : u128_sat_add a b ≤ 2 ^ 128 - 1 := by
  unfold u128_sat_add satU; split <;> (try split) <;> omega

theorem u128_sat_sub_eq (a b : Nat) (h : a ≤ 2 ^ 128 - 1) : u128_sat_sub a b = a - b := by
  unfold u128_sat_sub satU; split <;> (try split) <;> omega

/-! ## §8.1 Trading fee: ceiling division (`colada.rs:3128–3137`) -/

/-- §8.1 "`fee = ceil(notional * trading_fee_bps / 10_000)`": the fee the engine charges is the
    exact ceiling of `notional · bps / 10⁴`, so a trader never pays less than the fee rate and
    at most one atomic unit more. `hfit`: `notional · bps` fits `u128` (with `bps ≤ 10⁴`
    enforced by `sanitize_params`, `colada.rs:661`, and `notional ≤ u64::MAX · MAX_POSITION_ABS
    / 10⁶`, this always holds; above it the Rust saturates and `checked_add` returns
    `Overflow`, so no fee is charged at all). -/
theorem tradeFee_is_ceiling {bps p fee : Nat} {s : Int} (h : tradeFee bps p s = .ok fee)
    (hfit : notionalAt s p * bps < 2 ^ 128) :
    notionalAt s p * bps ≤ fee * 10000 ∧ fee * 10000 < notionalAt s p * bps + 10000 := by
  unfold tradeFee at h
  by_cases hc : notionalAt s p > 0 ∧ bps > 0
  · rw [if_pos hc] at h
    rw [mul_u128_eq _ _ hfit] at h
    cases hv : u128_checked_add (notionalAt s p * bps) 9999 with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h
      change Except.ok (v / 10000) = Except.ok fee at h
      cases h
      have := chk_add_some hv
      omega
  · rw [if_neg hc] at h
    change Except.ok 0 = Except.ok fee at h
    cases h
    have : notionalAt s p * bps = 0 := by
      rcases Nat.eq_zero_or_pos (notionalAt s p) with h0 | h0
      · simp [h0]
      · have : bps = 0 := by omega
        simp [this]
    omega

/-- §8.1 "If `trading_fee_bps > 0` and `notional > 0`, then `fee ≥ 1`": every real trade at a
    nonzero fee rate pays at least one atomic unit, whatever the sizes (no fit hypothesis). -/
theorem tradeFee_at_least_one {bps p fee : Nat} {s : Int} (h : tradeFee bps p s = .ok fee)
    (hb : 0 < bps) (hn : 0 < notionalAt s p) : 1 ≤ fee := by
  unfold tradeFee at h
  rw [if_pos ⟨hn, hb⟩] at h
  have hm := mul_u128_pos (notionalAt s p) bps (Nat.mul_pos hn hb)
  cases hv : u128_checked_add (mul_u128 (notionalAt s p) bps) 9999 with
  | none => rw [hv] at h; cases h
  | some v =>
    rw [hv] at h
    change Except.ok (v / 10000) = Except.ok fee at h
    cases h
    have := chk_add_some hv
    omega

/-- §8.1 "If `trading_fee_bps == 0`, then `fee = 0`": fee-free mode charges nothing. -/
theorem tradeFee_zero_rate (p : Nat) (s : Int) : tradeFee 0 p s = .ok 0 := by
  unfold tradeFee; rw [if_neg (by omega)]; rfl

/-! ## §3.3 Fee credits in margin equity (`colada.rs:2892–2916`) -/

/-- §3.3 "Positive `fee_credits_i` MUST NOT increase margin equity": the mark-to-market equity
    every margin check reads is the same for any nonnegative fee credit as for none, so prepaid
    credits never let a trader open or keep more exposure. -/
theorem equity_mtm_credits_ignored (e : RiskEngine) (a : Account) (o : Nat) (fc : Int)
    (hfc : 0 ≤ fc) :
    account_equity_mtm_at_oracle e { a with fee_credits := fc } o =
      account_equity_mtm_at_oracle e { a with fee_credits := 0 } o := by
  cases hm : Local.mark_pnl_for_position a.position_size a.entry_price o with
  | error _ => simp only [account_equity_mtm_at_oracle, hm]
  | ok mark => simp only [account_equity_mtm_at_oracle, hm, Int.not_lt.mpr hfc, Int.lt_irrefl, ite_false]

/-- §3.3 "Negative `fee_credits_i` (fee debt) MUST reduce margin equity" and §8.2 "Fee debt MUST
    reduce margin equity via `Eq_mtm_net_i`": with a debt `D`, the equity is exactly the
    debt-free equity minus `D`, floored at 0 — every unit of unpaid maintenance fee lowers the
    equity used by the margin and liquidation checks one for one. -/
theorem equity_mtm_debt_subtracted (e : RiskEngine) (a : Account) (o : Nat) (fc : Int)
    (hfc : fc < 0) :
    account_equity_mtm_at_oracle e { a with fee_credits := fc } o =
      account_equity_mtm_at_oracle e { a with fee_credits := 0 } o - neg_i128_to_u128 fc := by
  cases hm : Local.mark_pnl_for_position a.position_size a.entry_price o with
  | error _ => simp only [account_equity_mtm_at_oracle, hm, Nat.zero_sub]
  | ok mark =>
    simp only [account_equity_mtm_at_oracle, hm, hfc, ite_true, Int.lt_irrefl, ite_false]
    rw [u128_sat_sub_eq _ _ (u128_sat_add_le_max _ _), u128_sat_sub_eq _ _ (u128_sat_add_le_max _ _)]
    omega

/-! ## §5.3–5.4 Warmup cap (`colada.rs:720`) -/

/-- §5.3/§5.4 and security goal §0.2 (profits time-gated by warmup): before the warmup period
    `T` has elapsed, the profit that may convert to principal after `elapsed` slots is at most
    the pro-rata share `AvailGross · elapsed / T` when the slope is the one `update_warmup_slope`
    installs (`floor(AvailGross / T)`, `colada.rs:2367`). An oracle spike therefore cannot be
    turned into principal faster than linearly over `T`. `hT`: `T > 0`, guaranteed by
    `sanitize_params` (`colada.rs:666`). -/
theorem warmup_cap_prorata (e : RiskEngine) (A elapsed : Nat)
    (hT : 0 < e.params.warmup_period_slots) (hel : elapsed < e.params.warmup_period_slots) :
    Local.warmup_cap_for e A (A / e.params.warmup_period_slots) elapsed *
        e.params.warmup_period_slots ≤ A * elapsed := by
  generalize hTT : e.params.warmup_period_slots = T at *
  unfold Local.warmup_cap_for
  rw [hTT]
  by_cases hA : A = 0
  · simp [hA]
  · rw [if_neg hA, if_neg (by omega)]
    have h1 : min A (mul_u128 (A / T) elapsed) ≤ A / T * elapsed :=
      Nat.le_trans (Nat.min_le_right _ _) (mul_u128_le_mul _ _)
    have h2 : A / T * elapsed * T ≤ A * elapsed := by
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self A T)
    exact Nat.le_trans (Nat.mul_le_mul_right _ h1) h2

/-- §5.3 cap once the warmup period is over: after `T` slots the whole available gross profit
    may convert, whatever the (floored) slope. This is the statement the code satisfies for
    `elapsed ≥ T`. -/
theorem warmup_cap_after_period (e : RiskEngine) (A slope elapsed : Nat)
    (hel : e.params.warmup_period_slots ≤ elapsed) :
    Local.warmup_cap_for e A slope elapsed = A := by
  unfold Local.warmup_cap_for
  by_cases hA : A = 0
  · simp [hA]
  · rw [if_neg hA, if_pos (Or.inr hel)]

/-- §5.3 before the period ends: the cap is `min(AvailGross, slope · elapsed)` (the product
    saturating at `u128::MAX`), the formula of the clause. `hT`: `T > 0` (`sanitize_params`). -/
theorem warmup_cap_before_period (e : RiskEngine) (A slope elapsed : Nat)
    (hT : 0 < e.params.warmup_period_slots) (hel : elapsed < e.params.warmup_period_slots) :
    Local.warmup_cap_for e A slope elapsed = min A (mul_u128 slope elapsed) := by
  unfold Local.warmup_cap_for
  by_cases hA : A = 0
  · simp [hA]
  · rw [if_neg hA, if_neg (by omega)]

/-! ## §9.1 / §9.1.1 Which margin a trade must meet (`colada.rs:3280–3297`) -/

/-- §9.1.1 (2) "position crosses zero" ⇒ risk-increasing: a trade that flips a long into a short
    (or back) is held to the initial margin even when the new position is smaller. -/
theorem flip_requires_initial_margin (p : RiskParams) (old new : Int) (o : Nat)
    (hflip : (old > 0 ∧ new < 0) ∨ (old < 0 ∧ new > 0)) :
    tradeMarginRequired p old new o = mul_u128 (notionalAt new o) p.initial_margin_bps / 10000 := by
  unfold tradeMarginRequired tradeRiskIncreasing
  simp [hflip]

/-- §9.1.1 (1) "`|new_pos| > |old_pos|`" ⇒ risk-increasing: a trade that grows the absolute
    position is held to the initial margin. -/
theorem grow_requires_initial_margin (p : RiskParams) (old new : Int) (o : Nat)
    (hgrow : saturating_abs_i128 new > saturating_abs_i128 old) :
    tradeMarginRequired p old new o = mul_u128 (notionalAt new o) p.initial_margin_bps / 10000 := by
  unfold tradeMarginRequired tradeRiskIncreasing
  simp [hgrow]

/-- §9.1.1 / §12.9 "risk-reducing trades only require maintenance margin": a trade that neither
    grows the absolute position nor crosses zero is held to the maintenance margin only. -/
theorem reduce_requires_maintenance_margin (p : RiskParams) (old new : Int) (o : Nat)
    (hle : saturating_abs_i128 new ≤ saturating_abs_i128 old)
    (hnoflip : ¬ ((old > 0 ∧ new < 0) ∨ (old < 0 ∧ new > 0))) :
    tradeMarginRequired p old new o =
      mul_u128 (notionalAt new o) p.maintenance_margin_bps / 10000 := by
  unfold tradeMarginRequired tradeRiskIncreasing
  have : ¬ saturating_abs_i128 new > saturating_abs_i128 old := by omega
  simp only [decide_eq_true_eq] at *
  simp [this, hnoflip]

/-! ## §10.1 step 1 and §2.2 monotonic slots (`colada.rs:711`) -/

/-- §10.1 step 1 "Require `now_slot ≥ current_slot`, then set `current_slot = now_slot`": the
    engine clock is set exactly when the new slot is not earlier, and an earlier slot is refused
    with `Unauthorized`, so warmup and fees can never be replayed by going back in time. -/
theorem set_current_slot_monotonic_spec (e : RiskEngine) (now : Nat) :
    (e.current_slot ≤ now → Local.set_current_slot_monotonic e now = .ok { e with current_slot := now }) ∧
    (now < e.current_slot → Local.set_current_slot_monotonic e now = .error .Unauthorized) := by
  unfold Local.set_current_slot_monotonic
  constructor
  · intro h; rw [if_neg (by omega)]
  · intro h; rw [if_pos h]

/-! ## §2.1 Reserved PnL (`colada.rs:1407`) -/

/-- §2.1 "`R_i` ... MUST satisfy `0 ≤ R_i ≤ max(PNL_i, 0)`", at the only place the engine writes
    `reserved_pnl`: `set_reserved_pnl` succeeds only with a reservation no larger than the account's
    positive PnL, leaves the PnL unchanged, and stores exactly the requested amount. `hsz`: the slot
    is inside the slab (`accounts.size = MAX_ACCOUNTS` for every engine built by `new` /
    `init_in_place`, and the Rust checks `idx < MAX_ACCOUNTS`). -/
theorem set_reserved_pnl_bounded {M : Nat} {e e' : RiskEngine} {idx r : Nat}
    (hsz : idx < e.accounts.size) (h : set_reserved_pnl M e idx r = .ok e') :
    (acct e' idx).reserved_pnl = r ∧ r ≤ clamp_pos_i128 (acct e' idx).pnl ∧
      (acct e' idx).pnl = (acct e idx).pnl := by
  unfold set_reserved_pnl at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hr
      cases h
      have hget : acct (setAcct e idx { acct e idx with reserved_pnl := r }) idx =
          { acct e idx with reserved_pnl := r } := by
        simp [acct, setAcct, hsz]
      rw [hget]
      refine ⟨rfl, ?_, rfl⟩
      show r ≤ clamp_pos_i128 (acct e idx).pnl
      omega

/-! ## §1.3 Overflow fail-safe in margin equity (`colada.rs:2898–2901`) -/

/-- §1.3 "overflow MUST return an error (or use a documented fail-safe that is conservative for
    solvency, e.g., treat equity as 0 for margin checks)": when the mark PnL of a position cannot be
    computed, the equity every margin check reads is 0, so the account is never treated as healthy
    on an overflowing price or position. -/
theorem equity_mtm_overflow_is_zero (e : RiskEngine) (a : Account) (o : Nat) (err : RiskError)
    (hm : Local.mark_pnl_for_position a.position_size a.entry_price o = .error err) :
    account_equity_mtm_at_oracle e a o = 0 := by
  simp only [account_equity_mtm_at_oracle, hm]

/-- §9.2 "liquidatable when ... `Eq_mtm_net_i ≤ MM_req`" with the §1.3 fail-safe: an account whose
    mark PnL overflows fails every margin check (maintenance, initial, liquidation target). -/
theorem overflow_not_above_margin (e : RiskEngine) (a : Account) (o bps : Nat) (err : RiskError)
    (hm : Local.mark_pnl_for_position a.position_size a.entry_price o = .error err) :
    is_above_margin_bps_mtm e a o bps = false := by
  unfold is_above_margin_bps_mtm
  rw [equity_mtm_overflow_is_zero e a o err hm]
  simp

/-- §1.2 "`notional = |pos| * price / 1e6` (computed in `u128` with saturation)": below
    `u128::MAX` the notional the margin and fee code use is exactly `floor(|pos| · price / 10⁶)`.
    `hpos`: `pos ≠ i128::MIN` (every position is bounded by `MAX_POSITION_ABS`, checked in
    `execute_trade`, colada.rs:3160). -/
theorem notionalAt_exact (pos : Int) (price : Nat) (hpos : pos ≠ I128_MIN)
    (hfit : pos.natAbs * price < 2 ^ 128) :
    notionalAt pos price = pos.natAbs * price / 1000000 := by
  unfold notionalAt saturating_abs_i128
  rw [if_neg hpos]
  simp only [Int.toNat_natCast]
  rw [mul_u128_eq _ _ hfit]

end ColadaEngine.Percolator.SpecMapSB
