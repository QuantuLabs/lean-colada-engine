/-
  `percolator/tests/kani.rs` harnesses 50–98 (lines 2489–4820), restated for every engine state,
  every `MAX_ACCOUNTS` and every value, about the executable model.
-/
import ColadaEngine.Percolator.Vault
import ColadaEngine.Percolator.Proofs.Accounts

namespace ColadaEngine.Percolator

/-! ## Helpers -/

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem except_bind_error {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {err : ε}
    (h : x = .error err) : (x >>= f) = .error err := by
  subst h; rfl

theorem u128_sat_sub_add {a b : Nat} (ha : a ≤ U128_MAX) (hb : b ≤ a) :
    u128_sat_sub a b + b = a := by
  rw [u128_sat_sub_eq ha]; omega

/-- Clearing the fee credits of slot `idx` keeps its PnL, capital and position. -/
theorem acct_clear_fee_credits (e : RiskEngine) (idx : Nat) :
    (acct (setAcct e idx { acct e idx with fee_credits := 0 }) idx).pnl = (acct e idx).pnl ∧
    (acct (setAcct e idx { acct e idx with fee_credits := 0 }) idx).capital = (acct e idx).capital ∧
    (acct (setAcct e idx { acct e idx with fee_credits := 0 }) idx).position_size =
      (acct e idx).position_size := by
  by_cases hi : idx < e.accounts.size
  · rw [acct_setAcct_self _ _ _ hi]; exact ⟨rfl, rfl, rfl⟩
  · have hs : setAcct e idx { acct e idx with fee_credits := 0 } = e := by
      unfold setAcct
      rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hi)]
    rw [hs]; exact ⟨rfl, rfl, rfl⟩

/-- Zeroing a slot's capital lowers `c_tot` by exactly the old capital (saturating). -/
theorem set_capital_zero_c_tot (e : RiskEngine) (idx : Nat) :
    (set_capital e idx 0).c_tot = u128_sat_sub e.c_tot (acct e idx).capital := by
  unfold set_capital
  dsimp only
  split
  · rename_i h0
    have h0' : (acct e idx).capital = 0 := by omega
    show u128_sat_add e.c_tot (0 - (acct e idx).capital) = u128_sat_sub e.c_tot (acct e idx).capital
    rw [h0']
    simp [u128_sat_add, u128_sat_sub]
  · rfl

/-! ## Harness 54 `proof_set_risk_reduction_threshold_updates` (kani.rs:2624) -/

/-- The admin threshold setter stores exactly the new threshold and changes nothing else:
    setting the old value back restores the engine bit for bit, so no balance, account or other
    parameter can move. -/
theorem set_risk_reduction_threshold_frame (e : RiskEngine) (t : Nat) :
    (set_risk_reduction_threshold e t).params.risk_reduction_threshold = t ∧
    set_risk_reduction_threshold (set_risk_reduction_threshold e t)
      e.params.risk_reduction_threshold = e := by
  exact ⟨rfl, rfl⟩

/-- The setter keeps the engine well formed for every `u128` threshold (`U128` argument in Rust;
    the Kani bound `new_threshold < u128::MAX / 2` is dropped). -/
theorem set_risk_reduction_threshold_wf {M : Nat} {e : RiskEngine} {t : Nat}
    (he : e.WF M) (ht : InU 128 t) : (set_risk_reduction_threshold e t).WF M := by
  obtain ⟨h1, h2, ⟨p1, p2, p3, p4, p5, p6, p7, _, p9, p10, p11, p12, p13, p14, p15⟩, hr⟩ := he
  exact ⟨h1, h2, ⟨p1, p2, p3, p4, p5, p6, p7, ht, p9, p10, p11, p12, p13, p14, p15⟩, hr⟩

/-! ## Harness 50 `proof_stale_crank_blocks_execute_trade` (kani.rs:2489) -/

/-- A trade can never execute once the crank is stale: whatever the state, accounts, matcher,
    oracle price and size, `execute_trade` returns `Unauthorized` when
    `now_slot − last_crank_slot` (saturating) exceeds the staleness window. -/
theorem execute_trade_stale_crank (M : Nat) (matcher : MatchingEngine) (e : RiskEngine)
    (lp_idx user_idx now_slot oracle_price : Nat) (size : Int)
    (hs : u64_sat_sub now_slot e.last_crank_slot > e.max_crank_staleness_slots) :
    execute_trade M matcher e lp_idx user_idx now_slot oracle_price size = .error .Unauthorized := by
  unfold execute_trade
  by_cases hn : now_slot < e.current_slot
  · have : Local.set_current_slot_monotonic e now_slot = .error .Unauthorized := by
      unfold Local.set_current_slot_monotonic; simp [hn]
    rw [except_bind_error this]
  · have h1 : Local.set_current_slot_monotonic e now_slot = .ok { e with current_slot := now_slot } := by
      unfold Local.set_current_slot_monotonic; simp [hn]
    have h2 : tradeChecks M { e with current_slot := now_slot } lp_idx user_idx now_slot
        oracle_price size = .error .Unauthorized := by
      unfold tradeChecks
      apply except_bind_error
      unfold Local.require_fresh_crank; simp [hs]
    rw [h1]; show (tradeChecks _ _ _ _ _ _ _ >>= _) = _
    rw [except_bind_error h2]

/-! ## Harnesses 51–53: `close_account` (kani.rs:2515, 2543, 2593) -/

section Close
variable {M : Nat} {touch : RiskEngine → Nat → Nat → Nat → Result RiskEngine}

/-- Closing an account pays out exactly its capital after full settlement, and only when that
    settlement left it flat with PnL exactly zero; the payout never exceeds the vault, the vault
    and the capital total `c_tot` both drop by exactly the payout and insurance is untouched, so
    `vault − c_tot − insurance` is conserved. Holds for EVERY settlement function
    `touch_account_full`. -/
theorem close_account_ok {e e' : RiskEngine} {idx now_slot oracle_price cap : Nat}
    (h : close_account M touch e idx now_slot oracle_price = .ok (e', cap)) :
    ∃ e1 e2, set_current_slot_monotonic e now_slot = .ok e1 ∧ idx < M ∧ is_used M e1 idx = true ∧
      touch e1 idx now_slot oracle_price = .ok e2 ∧
      (acct e2 idx).position_size = 0 ∧ (acct e2 idx).pnl = 0 ∧ cap = (acct e2 idx).capital ∧
      cap ≤ e2.vault ∧ e'.vault = u128_sat_sub e2.vault cap ∧
      e'.c_tot = u128_sat_sub e2.c_tot cap ∧ e'.insurance_fund = e2.insurance_fund := by
  unfold close_account at h
  split at h
  · cases h
  rename_i e1 h1
  split at h
  · cases h
  rename_i hu
  split at h
  · cases h
  rename_i e2 h2
  split at h
  · cases h
  rename_i hpos
  have hnu : idx < M ∧ is_used M e1 idx = true := by
    simp only [not_or, Bool.not_eq_true', Bool.not_eq_false] at hu
    exact ⟨Nat.lt_of_not_le hu.1, hu.2⟩
  have hq : (acct e2 idx).position_size = 0 := Classical.not_not.mp hpos
  dsimp only at h
  by_cases hneg : (acct e2 idx).fee_credits < 0
  · obtain ⟨hp, hc, -⟩ := acct_clear_fee_credits e2 idx
    rw [if_pos hneg] at h
    rw [hp, hc] at h
    split at h
    · cases h
    rename_i hp1
    split at h
    · cases h
    rename_i hp2
    split at h
    · cases h
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨e1, e2, h1, hnu.1, hnu.2, h2, hq, by omega, rfl, Nat.le_of_not_lt hv, rfl, ?_, rfl⟩
    show (set_capital _ idx 0).c_tot = _
    rw [set_capital_zero_c_tot]
    exact congrArg (u128_sat_sub e2.c_tot) hc
  · rw [if_neg hneg] at h
    split at h
    · cases h
    rename_i hp1
    split at h
    · cases h
    rename_i hp2
    split at h
    · cases h
    rename_i hv
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e1, e2, h1, hnu.1, hnu.2, h2, hq, by omega, rfl, Nat.le_of_not_lt hv, rfl,
      set_capital_zero_c_tot _ idx, rfl⟩

/-- The checks of `close_account` up to and including the open-position check pass. -/
theorem close_account_prefix {e e1 e2 : RiskEngine} {idx now_slot oracle_price : Nat}
    (h1 : set_current_slot_monotonic e now_slot = .ok e1) (hM : idx < M)
    (hu : is_used M e1 idx = true) (h2 : touch e1 idx now_slot oracle_price = .ok e2)
    (hpos : (acct e2 idx).position_size = 0) :
    close_account M touch e idx now_slot oracle_price =
      (let e := if (acct e2 idx).fee_credits < 0 then
            setAcct e2 idx { acct e2 idx with fee_credits := 0 } else e2
       let account := acct e idx
       if account.pnl > 0 then .error .PnlNotWarmedUp
       else if account.pnl < 0 then .error .Undercollateralized
       else
         let capital := account.capital
         if capital > e.vault then .error .InsufficientBalance
         else
           let e := { e with vault := u128_sat_sub e.vault capital }
           let e := set_capital e idx 0
           let e := free_slot e idx
           .ok (e, capital)) := by
  unfold close_account
  rw [h1]
  dsimp only
  rw [if_neg (by simp [hu]; omega), h2]
  dsimp only
  rw [if_neg (by simp [hpos])]

/-- Positive PnL can never be cashed out by closing: once the clock, slot and settlement checks
    pass and the settled account is flat, a strictly positive settled PnL is refused with
    `PnlNotWarmedUp` (it must go through warmup first). -/
theorem close_account_rejects_positive_pnl {e e1 e2 : RiskEngine} {idx now_slot oracle_price : Nat}
    (h1 : set_current_slot_monotonic e now_slot = .ok e1) (hM : idx < M)
    (hu : is_used M e1 idx = true) (h2 : touch e1 idx now_slot oracle_price = .ok e2)
    (hpos : (acct e2 idx).position_size = 0) (hp : (acct e2 idx).pnl > 0) :
    close_account M touch e idx now_slot oracle_price = .error .PnlNotWarmedUp := by
  rw [close_account_prefix h1 hM hu h2 hpos]
  dsimp only
  by_cases hneg : (acct e2 idx).fee_credits < 0
  · obtain ⟨hp', -, -⟩ := acct_clear_fee_credits e2 idx
    rw [if_pos hneg, hp', if_pos hp]
  · rw [if_neg hneg, if_pos hp]

/-- A settled, flat account with negative PnL is refused with `Undercollateralized` by
    `close_account` itself: harness 53's `Ok(0)` therefore depends entirely on the settlement
    (`touch_account_full`) writing the negative PnL off before this check. -/
theorem close_account_rejects_negative_pnl {e e1 e2 : RiskEngine} {idx now_slot oracle_price : Nat}
    (h1 : set_current_slot_monotonic e now_slot = .ok e1) (hM : idx < M)
    (hu : is_used M e1 idx = true) (h2 : touch e1 idx now_slot oracle_price = .ok e2)
    (hpos : (acct e2 idx).position_size = 0) (hp : (acct e2 idx).pnl < 0) :
    close_account M touch e idx now_slot oracle_price = .error .Undercollateralized := by
  rw [close_account_prefix h1 hM hu h2 hpos]
  dsimp only
  have hn : ¬ (acct e2 idx).pnl > 0 := by omega
  by_cases hneg : (acct e2 idx).fee_credits < 0
  · obtain ⟨hp', -, -⟩ := acct_clear_fee_credits e2 idx
    rw [if_pos hneg, hp', if_neg hn, if_pos hp]
  · rw [if_neg hneg, if_neg hn, if_pos hp]

end Close

/-! ## Harness 93 `proof_top_up_insurance_preserves_inv` (kani.rs:4564) -/

/-- An insurance top-up adds exactly `amount` to the vault and to the insurance balance and
    nothing else (accounts, capital and PnL totals untouched): no account balance moves and
    `vault − insurance` is conserved. It succeeds exactly when both sums fit in `u128`. -/
theorem top_up_insurance_fund_ok {e e' : RiskEngine} {amount : Nat} {b : Bool}
    (h : top_up_insurance_fund e amount = .ok (e', b)) :
    e'.vault = e.vault + amount ∧ e'.insurance_fund.balance = e.insurance_fund.balance + amount ∧
    e'.insurance_fund.fee_revenue = e.insurance_fund.fee_revenue ∧
    e'.accounts = e.accounts ∧ e'.c_tot = e.c_tot ∧ e'.pnl_pos_tot = e.pnl_pos_tot ∧
    e'.used = e.used ∧ e'.params = e.params ∧
    b = decide (e.insurance_fund.balance + amount > e.params.risk_reduction_threshold) := by
  unfold top_up_insurance_fund at h
  obtain ⟨u, hc, h⟩ := except_bind_ok h
  obtain ⟨hv, hi, -, -, -⟩ := check_inflow_ok hc
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [add_u128, u128_sat_add_eq hv, u128_sat_add_eq hi]

/-! ## Harnesses 74–75: `withdraw` margin (kani.rs:3731, 3798) -/

/-- The initial-margin test `withdraw` applies to a position at the oracle price: the
    post-withdrawal mark-to-market equity (pre-withdrawal haircut, minus fee debt) is not below
    `notional · initial_margin_bps / 10000`. -/
def withdrawImOk (e2 : RiskEngine) (idx amount oracle_price : Nat) : Prop :=
  ¬ withdrawEquityAfter e2 (sub_u128 (Local.acc e2 idx).capital amount) (Local.acc e2 idx).pnl
      (Local.acc e2 idx).position_size (Local.acc e2 idx).entry_price
      (Local.acc e2 idx).fee_credits oracle_price <
    mul_u128 (notionalAt (Local.acc e2 idx).position_size oracle_price)
      e2.params.initial_margin_bps / 10000

/-- Every successful withdrawal: passed the clock, crank-freshness, sweep and slot checks; pays
    out no more than the settled capital; takes exactly `amount` out of the vault (saturating);
    if the settled account holds a position, leaves it at or above initial margin at the oracle
    price; and if the account still holds a position afterwards, leaves it strictly above
    maintenance margin at the oracle price. For every state, every `MAX_ACCOUNTS`, every value:
    Kani's ranges on capital, position, prices and amount are all dropped. -/
theorem withdraw_ok {M : Nat} {e e' : RiskEngine} {idx amount now_slot oracle_price : Nat}
    (h : withdraw M e idx amount now_slot oracle_price = .ok e') :
    ∃ e1 e2, Local.set_current_slot_monotonic e now_slot = .ok e1 ∧
      ¬ (oracle_price = 0 ∨ oracle_price > MAX_ORACLE_PRICE) ∧
      Local.require_fresh_crank e1 now_slot = .ok () ∧
      Local.require_recent_full_sweep e1 now_slot = .ok () ∧
      Local.is_used M e1 idx = true ∧
      Local.touch_account_full M e1 idx now_slot oracle_price = .ok e2 ∧
      amount ≤ (Local.acc e2 idx).capital ∧
      e'.vault = sub_u128 e2.vault amount ∧
      ((Local.acc e2 idx).position_size ≠ 0 → withdrawImOk e2 idx amount oracle_price) ∧
      ((Local.acc e' idx).position_size ≠ 0 →
        is_above_maintenance_margin_mtm e' (Local.acc e' idx) oracle_price = true) := by
  unfold withdraw at h
  obtain ⟨e1, h1, h⟩ := except_bind_ok h
  change (if _ then _ else _) = _ at h
  split at h
  · cases h
  rename_i hor
  obtain ⟨u1, hf, h⟩ := except_bind_ok h
  obtain ⟨u2, hs, h⟩ := except_bind_ok h
  change (if _ then _ else _) = _ at h
  split at h
  · cases h
  rename_i hu
  have hu' : Local.is_used M e1 idx = true := by simpa using hu
  obtain ⟨e2, h2, h⟩ := except_bind_ok h
  unfold withdrawCommit at h
  dsimp only at h
  split at h
  · cases h
  rename_i hcap
  have hcap' : amount ≤ (Local.acc e2 idx).capital := Nat.le_of_not_lt hcap
  split at h
  · cases h
  rename_i him
  split at h
  · cases h
  rename_i hmm
  cases h
  refine ⟨e1, e2, h1, hor, hf, hs, hu', h2, hcap', rfl, fun hp => fun hlt => him ⟨hp, hlt⟩, ?_⟩
  intro hp
  apply Classical.byContradiction
  intro hb
  exact hmm ⟨hp, by simpa using hb⟩

/-- No withdrawal can complete that leaves a position below initial margin at the oracle price:
    if the settled account (the state `touch_account_full` returns, which is a function of the
    pre-state) holds a position and the post-withdrawal equity is below initial margin, the
    withdrawal is refused, whatever the amount, prices and state. -/
theorem withdraw_rejects_below_initial_margin {M : Nat} {e e1 e2 : RiskEngine}
    {idx amount now_slot oracle_price : Nat}
    (h1 : Local.set_current_slot_monotonic e now_slot = .ok e1)
    (h2 : Local.touch_account_full M e1 idx now_slot oracle_price = .ok e2)
    (hp : (Local.acc e2 idx).position_size ≠ 0) (him : ¬ withdrawImOk e2 idx amount oracle_price) :
    ∀ e', withdraw M e idx amount now_slot oracle_price ≠ .ok e' := by
  intro e' h
  obtain ⟨e1', e2', h1', -, -, -, -, h2', -, -, hIM, -⟩ := withdraw_ok h
  rw [h1] at h1'; cases h1'
  rw [h2] at h2'; cases h2'
  exact him (hIM hp)

/-! ## Loss settlement helpers -/

theorem wrapI_le_nat (x : Nat) : wrapI 128 x ≤ x := by
  unfold wrapI wrapU
  have hm : ((x : Int) % ((2 ^ 128 : Nat) : Int)).toNat ≤ x := by
    rw [← Int.natCast_emod, Int.toNat_natCast]; exact Nat.mod_le _ _
  dsimp only
  split <;> omega

theorem satI_nonpos {x : Int} (hx : x ≤ 0) : satI 128 x ≤ 0 := by
  rcases satI_cases x with ⟨h, -⟩ | h
  · omega
  · rw [h]; unfold I128_MIN; omega

theorem neg_i128_to_u128_le {v : Int} (hv : I128_MIN ≤ v) (hneg : v < 0) :
    (neg_i128_to_u128 v : Int) ≤ -v ∧ 0 < neg_i128_to_u128 v := by
  unfold neg_i128_to_u128
  split
  · rename_i h; subst h; unfold I128_MAX I128_MIN; decide
  · rename_i h
    unfold i128_as_u128 wrapU
    have hlt : -v < ((2 ^ 128 : Nat) : Int) := by
      have : (I128_MIN : Int) = -((2 ^ 128 : Nat) : Int) / 2 := by unfold I128_MIN; decide
      omega
    rw [Int.emod_eq_of_lt (by omega) hlt]
    omega

namespace Local
theorem acc_modAcc_self (e : RiskEngine) (i : Nat) (f : Account → Account) (h : i < e.accounts.size) :
    acc (modAcc e i f) i = f (acc e i) := by
  unfold modAcc setAcc acc; simp [h]

theorem size_modAcc (e : RiskEngine) (i : Nat) (f : Account → Account) :
    (modAcc e i f).accounts.size = e.accounts.size := by
  unfold modAcc setAcc; simp

theorem acc_set_capital (e : RiskEngine) (i c : Nat) (h : i < e.accounts.size) :
    acc (set_capital e i c) i = { acc e i with capital := c } := acc_modAcc_self _ i _ h

theorem acc_set_pnl (e : RiskEngine) (i : Nat) (p : Int) (h : i < e.accounts.size) :
    acc (set_pnl e i p) i = { acc e i with pnl := p } := acc_modAcc_self _ i _ h

theorem size_set_capital (e : RiskEngine) (i c : Nat) :
    (set_capital e i c).accounts.size = e.accounts.size := size_modAcc _ _ _

theorem size_set_pnl (e : RiskEngine) (i : Nat) (p : Int) :
    (set_pnl e i p).accounts.size = e.accounts.size := size_modAcc _ _ _
end Local

/-! ## Harness 88 `proof_settle_warmup_negative_pnl_immediate` (kani.rs:4368) -/

/-- A loss is settled against capital at once: after `settleLossCore` the account's PnL is
    exactly zero, its capital has dropped by exactly `min(loss, capital)`, and whatever capital
    could not cover is written off. In particular capital strictly falls whenever there was a
    loss and some capital (harness 88's N1 boundary and non-vacuity assertion), for every
    capital and every loss down to `i128::MIN`. -/
theorem settleLossCore_negative (e : RiskEngine) (idx : Nat) (hi : idx < e.accounts.size)
    (hmin : I128_MIN ≤ (Local.acc e idx).pnl) (hneg : (Local.acc e idx).pnl < 0) :
    (Local.acc (settleLossCore e idx) idx).pnl = 0 ∧
    (Local.acc (settleLossCore e idx) idx).capital =
      (Local.acc e idx).capital - min (neg_i128_to_u128 (Local.acc e idx).pnl) (Local.acc e idx).capital := by
  obtain ⟨hle, hpos⟩ := neg_i128_to_u128_le hmin hneg
  unfold settleLossCore lossPayStep
  dsimp only
  rw [if_pos hneg]
  by_cases hpay : min (neg_i128_to_u128 (Local.acc e idx).pnl) (Local.acc e idx).capital > 0
  · rw [if_pos hpay]
    have hs1 := Local.size_set_capital e idx
      ((Local.acc e idx).capital - min (neg_i128_to_u128 (Local.acc e idx).pnl) (Local.acc e idx).capital)
    have hA := Local.acc_set_pnl (Local.set_capital e idx
      ((Local.acc e idx).capital - min (neg_i128_to_u128 (Local.acc e idx).pnl) (Local.acc e idx).capital))
      idx (i128_sat_add (Local.acc e idx).pnl
        (u128_as_i128 (min (neg_i128_to_u128 (Local.acc e idx).pnl) (Local.acc e idx).capital)))
      (by rw [hs1]; exact hi)
    rw [Local.acc_set_capital _ _ _ hi] at hA
    have hY : i128_sat_add (Local.acc e idx).pnl
        (u128_as_i128 (min (neg_i128_to_u128 (Local.acc e idx).pnl) (Local.acc e idx).capital)) ≤ 0 := by
      apply satI_nonpos
      have := wrapI_le_nat (min (neg_i128_to_u128 (Local.acc e idx).pnl) (Local.acc e idx).capital)
      unfold u128_as_i128
      have hm := Nat.min_le_left (neg_i128_to_u128 (Local.acc e idx).pnl) (Local.acc e idx).capital
      omega
    split
    · rename_i hl
      rw [Local.acc_set_pnl _ _ _ (by rw [Local.size_set_pnl, hs1]; exact hi), hA]
      exact ⟨rfl, rfl⟩
    · rename_i hl
      rw [hA] at hl ⊢
      exact ⟨by simp only at hl ⊢; omega, rfl⟩
  · rw [if_neg hpay]
    have hz : min (neg_i128_to_u128 (Local.acc e idx).pnl) (Local.acc e idx).capital = 0 := by omega
    rw [if_pos hneg, Local.acc_set_pnl _ _ _ hi, hz]
    exact ⟨rfl, by simp⟩

/-- Settlement with no loss leaves the engine untouched. -/
theorem settleLossCore_nonneg (e : RiskEngine) (idx : Nat) (h : ¬ (Local.acc e idx).pnl < 0) :
    settleLossCore e idx = e := by
  unfold settleLossCore; dsimp only; rw [if_neg h]

/-- `settle_warmup_to_capital` on an account with a loss: the loss is paid from capital at once
    (capital falls by `min(loss, capital)`), the PnL ends exactly at zero, and no profit
    conversion can follow in the same call (there is none left to convert). -/
theorem settle_warmup_to_capital_negative {M : Nat} {e e' : RiskEngine} {idx : Nat}
    (hi : idx < e.accounts.size) (hmin : I128_MIN ≤ (Local.acc e idx).pnl)
    (hneg : (Local.acc e idx).pnl < 0) (h : settle_warmup_to_capital M e idx = .ok e') :
    (Local.acc e' idx).pnl = 0 ∧
    (Local.acc e' idx).capital =
      (Local.acc e idx).capital - min (neg_i128_to_u128 (Local.acc e idx).pnl) (Local.acc e idx).capital := by
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  cases h
  obtain ⟨hp, hc⟩ := settleLossCore_negative e idx hi hmin hneg
  have hw : warmupConvertCore (settleLossCore e idx) idx = settleLossCore e idx := by
    unfold warmupConvertCore; dsimp only; rw [if_neg (by omega)]
  rw [hw]
  exact ⟨hp, hc⟩

/-! ## Value-carrying fields under the maintenance-fee charge -/


/-- The three fields that decide whether a slot still holds value (besides capital and credits). -/
def keepsValueFields (a b : Account) : Prop :=
  a.pnl = b.pnl ∧ a.position_size = b.position_size ∧ a.reserved_pnl = b.reserved_pnl

theorem acct_setAcct_keeps (e : RiskEngine) (idx : Nat) (a : Account)
    (ha : keepsValueFields a (acct e idx)) : keepsValueFields (acct (setAcct e idx a) idx) (acct e idx) := by
  by_cases hi : idx < e.accounts.size
  · rw [acct_setAcct_self _ _ _ hi]; exact ha
  · have hs : setAcct e idx a = e := by
      unfold setAcct
      rw [Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hi)]
    rw [hs]; exact ⟨rfl, rfl, rfl⟩

theorem keeps_trans {a b c : Account} (h1 : keepsValueFields a b) (h2 : keepsValueFields b c) :
    keepsValueFields a c := by
  obtain ⟨h1, h2', h3⟩ := h1; obtain ⟨g1, g2, g3⟩ := h2
  exact ⟨h1.trans g1, h2'.trans g2, h3.trans g3⟩

theorem keeps_refl (a : Account) : keepsValueFields a a := ⟨rfl, rfl, rfl⟩

theorem keeps_fee (e : RiskEngine) (idx : Nat) (x : Int) :
    keepsValueFields (acct (setAcct e idx { acct e idx with fee_credits := x }) idx) (acct e idx) :=
  acct_setAcct_keeps _ _ _ ⟨rfl, rfl, rfl⟩

theorem keeps_lfs (e : RiskEngine) (idx s : Nat) :
    keepsValueFields (acct (setAcct e idx { acct e idx with last_fee_slot := s }) idx) (acct e idx) :=
  acct_setAcct_keeps _ _ _ ⟨rfl, rfl, rfl⟩

theorem keeps_set_capital (e : RiskEngine) (idx c : Nat) :
    keepsValueFields (acct (set_capital e idx c) idx) (acct e idx) := by
  unfold set_capital
  exact acct_setAcct_keeps _ _ _ ⟨rfl, rfl, rfl⟩

/-- The maintenance-fee charge moves only fee credits, capital, the fee clock and insurance: the
    account's PnL, position and reserved PnL are untouched. -/
theorem charge_maintenance_fee_keeps (e : RiskEngine) (idx now_slot dt : Nat) :
    keepsValueFields (acct (charge_maintenance_fee e idx now_slot dt).1 idx) (acct e idx) := by
  unfold charge_maintenance_fee
  dsimp only
  split
  · exact keeps_trans (keeps_fee _ _ _) (keeps_trans (keeps_set_capital _ _ _)
      (keeps_trans (keeps_fee _ _ _) (keeps_lfs _ _ _)))
  · exact keeps_trans (keeps_fee _ _ _) (keeps_lfs _ _ _)

/-- The crank's best-effort fee settlement keeps PnL, position and reserved PnL. -/
theorem fee_ok_keeps {M : Nat} {e e' : RiskEngine} {idx now_slot p : Nat}
    (hr : settle_maintenance_fee_best_effort_for_crank M e idx now_slot = .ok (e', p)) :
    keepsValueFields (acct e' idx) (acct e idx) := by
  unfold settle_maintenance_fee_best_effort_for_crank at hr
  split at hr
  · cases hr
  dsimp only at hr
  split at hr
  · have := congrArg Prod.fst (Except.ok.inj hr)
    simp only at this
    subst this; exact keeps_refl _
  · have := congrArg Prod.fst (Except.ok.inj hr)
    simp only at this
    rw [← this]; exact charge_maintenance_fee_keeps _ _ _ _

/-! ## Harnesses 69, 71, 73: `garbage_collect_dust` (kani.rs:3456, 3548, 3671) -/

/-- Garbage collection never queues a slot that holds an open position, reserved PnL or positive
    PnL in the state it inspects: whatever the fee settlement does first, such a slot is left
    alone, so GC can never confiscate a profit, a reservation or a position. -/
theorem gc_visit_not_queued (M : Nat) (e : RiskEngine) (idx : Nat)
    (hv : (acct e idx).position_size ≠ 0 ∨ (acct e idx).reserved_pnl ≠ 0 ∨ (acct e idx).pnl > 0) :
    (gc_visit M e idx).2 = false := by
  unfold gc_visit swallowState
  dsimp only
  split
  · rfl
  split
  · rfl
  cases hr : settle_maintenance_fee_best_effort_for_crank M e idx e.current_slot with
  | error err =>
    dsimp only
    rw [if_pos (by omega)]
  | ok r =>
    obtain ⟨e1, p⟩ := r
    obtain ⟨hp, hq, hrr⟩ := fee_ok_keeps hr
    dsimp only
    rw [if_pos (by rw [hp, hq, hrr]; omega)]

/-- A queued slot is, at the moment GC decides (after charging its fees), a used non-LP slot with
    no capital, no position, no reserved PnL, no positive PnL and no prepaid fee credits: GC
    frees only true dust (harness 71's full dust predicate). -/
theorem gc_visit_queued (M : Nat) (e : RiskEngine) (idx : Nat) (h : (gc_visit M e idx).2 = true) :
    e.used.getD (idx >>> 6) 0 &&& u64_bit (idx &&& 63) ≠ 0 ∧ (acct e idx).is_lp = false ∧
    ∃ e1, keepsValueFields (acct e1 idx) (acct e idx) ∧
      (acct e1 idx).position_size = 0 ∧ (acct e1 idx).capital = 0 ∧
      (acct e1 idx).reserved_pnl = 0 ∧ ¬ (acct e1 idx).pnl > 0 ∧ ¬ (acct e1 idx).fee_credits > 0 := by
  unfold gc_visit swallowState at h
  dsimp only at h
  split at h
  · cases h
  rename_i hu
  split at h
  · cases h
  rename_i hl
  refine ⟨hu, by simpa using hl, ?_⟩
  revert h
  cases hr : settle_maintenance_fee_best_effort_for_crank M e idx e.current_slot with
  | error err =>
    intro h
    dsimp only at h
    split at h
    · cases h
    rename_i hd
    simp only [not_or, Ne, Classical.not_not] at hd
    obtain ⟨h1, h2, h3, h4, h5⟩ := hd
    exact ⟨e, keeps_refl _, h1, h2, h3, h4, h5⟩
  | ok r =>
    obtain ⟨e1, p⟩ := r
    intro h
    dsimp only at h
    split at h
    · cases h
    rename_i hd
    simp only [not_or, Ne, Classical.not_not] at hd
    obtain ⟨h1, h2, h3, h4, h5⟩ := hd
    exact ⟨e1, fee_ok_keeps hr, h1, h2, h3, h4, h5⟩

/-! ## Harnesses 92–93: conservation `vault ≥ c_tot + insurance` (`inv_accounting`) -/

/-- An insurance top-up changes exactly two numbers, the vault and the insurance balance, each by
    `amount`; every other field of the engine (accounts, bitmap, free list, aggregates,
    parameters, fee revenue) is bit-for-bit unchanged. So every part of `canonical_inv` that does
    not read the vault or the insurance balance (structural, aggregates, per-account) is
    preserved trivially. -/
theorem top_up_insurance_fund_frame {e e' : RiskEngine} {amount : Nat} {b : Bool}
    (h : top_up_insurance_fund e amount = .ok (e', b)) :
    e' = { e with vault := e.vault + amount,
                  insurance_fund := { e.insurance_fund with
                    balance := e.insurance_fund.balance + amount } } := by
  unfold top_up_insurance_fund at h
  obtain ⟨u, hc, h⟩ := except_bind_ok h
  obtain ⟨hv, hi, -, -, -⟩ := check_inflow_ok hc
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [add_u128, u128_sat_add_eq hv, u128_sat_add_eq hi]

/-- A top-up keeps the vault covering capital plus insurance (`inv_accounting`), so with the
    frame above it preserves the whole `canonical_inv` (harness 93), for every amount that fits. -/
theorem top_up_insurance_fund_conservation {e e' : RiskEngine} {amount : Nat} {b : Bool}
    (hC : Conservation e) (h : top_up_insurance_fund e amount = .ok (e', b)) : Conservation e' := by
  rw [top_up_insurance_fund_frame h]
  unfold Conservation at hC ⊢
  dsimp only
  omega

/-- Closing an account keeps the vault covering capital plus insurance: the payout leaves the
    vault and `c_tot` together. Preconditions on the settled state `e2` (the state
    `touch_account_full` returns): it is conserved (the settlement's own obligation), its vault and
    `c_tot` are `u128` values (`RiskEngine.WF`), and the closed slot's capital is part of `c_tot`
    (`c_tot = Σ capital` over used slots, `AggregatesExact`, and the slot is used). -/
theorem close_account_conservation {M : Nat}
    {touch : RiskEngine → Nat → Nat → Nat → Result RiskEngine}
    {e e' : RiskEngine} {idx now_slot oracle_price cap : Nat}
    (h : close_account M touch e idx now_slot oracle_price = .ok (e', cap))
    (hC : ∀ e1 e2, set_current_slot_monotonic e now_slot = .ok e1 →
      touch e1 idx now_slot oracle_price = .ok e2 →
      Conservation e2 ∧ e2.vault ≤ U128_MAX ∧ e2.c_tot ≤ U128_MAX ∧ (acct e2 idx).capital ≤ e2.c_tot) :
    Conservation e' := by
  obtain ⟨e1, e2, h1, -, -, h2, -, -, rfl, -, hv, hc, hi⟩ := close_account_ok h
  obtain ⟨hC2, hvm, hcm, hcap⟩ := hC e1 e2 h1 h2
  unfold Conservation at hC2 ⊢
  rw [hv, hc, hi, u128_sat_sub_eq hvm, u128_sat_sub_eq hcm]
  omega

/-! ## Harness 85 `proof_close_account_structural_integrity` (kani.rs:4220) -/

/-- A successful close returns the slot to the head of the free list and lowers the used count by
    exactly one (saturating `u16`), relative to the settled state; with wt/g's
    `close_account_spec` (slab invariant kept, slot no longer used) this is harness 85 for every
    state. -/
theorem close_account_free_head {M : Nat}
    {touch : RiskEngine → Nat → Nat → Nat → Result RiskEngine}
    {e e' : RiskEngine} {idx now_slot oracle_price cap : Nat}
    (h : close_account M touch e idx now_slot oracle_price = .ok (e', cap)) :
    ∃ e1 e2, set_current_slot_monotonic e now_slot = .ok e1 ∧
      touch e1 idx now_slot oracle_price = .ok e2 ∧
      e'.free_head = idx ∧ e'.num_used_accounts = u16_sat_sub e2.num_used_accounts 1 := by
  unfold close_account at h
  split at h
  · cases h
  rename_i e1 h1
  split at h
  · cases h
  split at h
  · cases h
  rename_i e2 h2
  split at h
  · cases h
  dsimp only at h
  by_cases hneg : (acct e2 idx).fee_credits < 0
  · rw [if_pos hneg] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e1, e2, h1, h2, rfl, rfl⟩
  · rw [if_neg hneg] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e1, e2, h1, h2, rfl, rfl⟩

end ColadaEngine.Percolator
