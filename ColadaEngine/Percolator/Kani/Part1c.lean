/-
  Kani harnesses 1–49 (part c): equity, deposits, withdrawals and insurance over the
  `Utilities`/`Trading`/`Vault` model.
-/
import ColadaEngine.Percolator.Kani.Part1a
import ColadaEngine.Percolator.Vault

namespace ColadaEngine.Percolator.Kani.Part1
open ColadaEngine.Percolator
set_option autoImplicit false



/-! ## Harnesses 8–9 `i8_equity_with_positive_pnl` / `i8_equity_with_negative_pnl` -/

theorem neg_i128_to_u128_of_neg {v : Int} (hv : InI 128 v) (hneg : v < 0) :
    (neg_i128_to_u128 v : Int) = -v := by
  unfold neg_i128_to_u128 i128_as_u128 wrapU I128_MIN I128_MAX InI at *
  simp only [Nat.add_one_sub_one] at hv
  split
  · omega
  · have h1 : (0 : Int) ≤ -v := by omega
    have h2 : -v < ((2 ^ 128 : Nat) : Int) := by
      have : ((2 ^ 128 : Nat) : Int) = 2 * 2 ^ 127 := by norm_cast
      omega
    rw [Int.emod_eq_of_lt h1 h2]
    omega

/-- Realised equity is exactly `capital + pnl`, floored at 0 and capped at `u128::MAX`, for every
    `u128` capital and every `i128` PnL: a loss is charged in full against capital and a profit is
    credited in full. `hc`/`hp`: the field widths (`Account.WF`). -/
theorem account_equity_exact (a : Account) (hc : InU 128 a.capital) (hp : InI 128 a.pnl) :
    account_equity a = satU 128 (a.capital + a.pnl) := by
  unfold account_equity
  split
  · rename_i h
    unfold u128_sat_add
    congr 1
    omega
  · rename_i h
    unfold u128_sat_sub
    congr 1
    have := neg_i128_to_u128_of_neg hp (by omega)
    omega

/-- Positive PnL: equity is `capital + pnl`, saturating (Kani's expected value, all values). -/
theorem i8_equity_with_positive_pnl (a : Account) (hc : InU 128 a.capital) (hp : InI 128 a.pnl)
    (hpos : 0 < a.pnl) : account_equity a = u128_sat_add a.capital a.pnl.toNat := by
  rw [account_equity_exact a hc hp]; unfold u128_sat_add; congr 1; omega

/-- Negative PnL: equity is `max(0, capital + pnl)` (a `u128` cannot overflow here). -/
theorem i8_equity_with_negative_pnl (a : Account) (hc : InU 128 a.capital) (hp : InI 128 a.pnl)
    (hneg : a.pnl < 0) : (account_equity a : Int) = max 0 (a.capital + a.pnl) := by
  rw [account_equity_exact a hc hp]
  unfold satU InU at *
  generalize (2 : Nat) ^ 128 = N at *
  split <;> (try split) <;> omega

/-! ## Harnesses 48–49: crank freshness gates -/

/-- `require_fresh_crank` refuses (with `Unauthorized`) exactly when more than
    `max_crank_staleness_slots` slots have passed since the last crank. `hn`/`hl`: both slots are
    `u64` (the Rust types), so the saturating gap is the real gap. -/
theorem require_fresh_crank_gates_stale (e : RiskEngine) (now : Nat)
    (hn : InU 64 now) (hl : InU 64 e.last_crank_slot) :
    Local.require_fresh_crank e now =
      if now > e.last_crank_slot + e.max_crank_staleness_slots then .error .Unauthorized
      else .ok () := by
  unfold Local.require_fresh_crank u64_sat_sub satU InU at *
  generalize (2 : Nat) ^ 64 = N at *
  by_cases h : now > e.last_crank_slot + e.max_crank_staleness_slots
  · rw [if_pos h, if_pos]; split <;> (try split) <;> omega
  · rw [if_neg h, if_neg]; split <;> (try split) <;> omega

/-- No withdrawal can go through while the crank is stale: `withdraw` returns `Unauthorized`
    before touching any balance. Kept hypotheses: `hslot` the clock does not run backwards (else
    the earlier `set_current_slot_monotonic` refuses, also with `Unauthorized`), `hor` a valid
    oracle price (else the earlier oracle check refuses with `Overflow`); `hn`/`hl` `u64` slots. -/
theorem stale_crank_blocks_withdraw (M : Nat) (e : RiskEngine) (idx amount now oracle : Nat)
    (hslot : e.current_slot ≤ now) (hor : 0 < oracle ∧ oracle ≤ MAX_ORACLE_PRICE)
    (hn : InU 64 now) (hl : InU 64 e.last_crank_slot)
    (hstale : now > e.last_crank_slot + e.max_crank_staleness_slots) :
    withdraw M e idx amount now oracle = .error .Unauthorized := by
  have hg := require_fresh_crank_gates_stale { e with current_slot := now } now hn hl
  simp only [hstale, if_true] at hg
  unfold withdraw
  have hs : Local.set_current_slot_monotonic e now = .ok { e with current_slot := now } := by
    unfold Local.set_current_slot_monotonic; rw [if_neg (by omega)]
  have ho : ¬ (oracle = 0 ∨ oracle > MAX_ORACLE_PRICE) := by omega
  simp only [hs, ho, hg, bind, Except.bind, if_false, pure, Except.pure]

/-! ## Harness 32 `fast_valid_preserved_by_top_up_insurance_fund` -/

theorem add_u128_of_checked {a b : Nat} (h : (u128_checked_add a b).isSome = true) :
    add_u128 a b = a + b := by
  unfold u128_checked_add chkU at h
  unfold add_u128 u128_sat_add satU
  generalize (2 : Nat) ^ 128 = N at *
  split at h
  · split <;> (try split) <;> omega
  · simp at h

theorem check_inflow_fields {e : RiskEngine} {a ti tc cap : Nat}
    (hc : Local.check_inflow e a ti tc cap = .ok ()) :
    (u128_checked_add e.vault a).isSome = true ∧
      (u128_checked_add e.insurance_fund.balance ti).isSome = true ∧
      (u128_checked_add e.c_tot tc).isSome = true ∧ (u128_checked_add cap tc).isSome = true := by
  unfold Local.check_inflow at hc
  dsimp only at hc
  split at hc
  · rename_i hok
    simp only [Bool.and_eq_true] at hok
    exact ⟨hok.1.1.1.1, hok.1.1.1.2, hok.1.2, hok.2⟩
  · cases hc

theorem top_up_fields (e e' : RiskEngine) (amount : Nat) (b : Bool)
    (h : top_up_insurance_fund e amount = .ok (e', b)) :
    Local.check_inflow e amount amount 0 0 = .ok () ∧
    e'.vault = add_u128 e.vault amount ∧
    e'.insurance_fund.balance = add_u128 e.insurance_fund.balance amount ∧ e'.c_tot = e.c_tot := by
  unfold top_up_insurance_fund at h
  cases hc : Local.check_inflow e amount amount 0 0 with
  | error err => rw [hc] at h; cases h
  | ok u =>
    rw [hc] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    have h1 := h.1
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> rw [← h1]

/-- Topping up insurance keeps the vault covering capital plus insurance
    (`c_tot + insurance ≤ vault`, the conservation inequality of `Aggregates.lean`) and leaves the
    surplus `vault − (c_tot + insurance)` unchanged: the top-up creates no claim the vault cannot
    pay. No hypothesis beyond conservation before the call: `check_inflow` refuses every overflow. -/
theorem top_up_preserves_conservation (e e' : RiskEngine) (amount : Nat) (b : Bool)
    (hcons : e.c_tot + e.insurance_fund.balance ≤ e.vault)
    (h : top_up_insurance_fund e amount = .ok (e', b)) :
    e'.c_tot + e'.insurance_fund.balance ≤ e'.vault ∧
      e'.vault - (e'.c_tot + e'.insurance_fund.balance)
        = e.vault - (e.c_tot + e.insurance_fund.balance) := by
  obtain ⟨hc, hv, hi, ht⟩ := top_up_fields e e' amount b h
  obtain ⟨cv, ci, -, -⟩ := check_inflow_fields hc
  rw [hv, hi, ht, add_u128_of_checked cv, add_u128_of_checked ci]
  omega

/-! ## Frames: who a deposit or withdrawal can touch -/

/-- `e'` differs from `e` at most in account `i` and in fields other than the vault. -/
def Fr (i : Nat) (e e' : RiskEngine) : Prop :=
  e'.vault = e.vault ∧ ∀ j, j ≠ i → Local.acc e' j = Local.acc e j

theorem Fr.rfl' {i : Nat} {e : RiskEngine} : Fr i e e := ⟨rfl, fun _ _ => rfl⟩

theorem Fr.trans {i : Nat} {a b c : RiskEngine} (h1 : Fr i a b) (h2 : Fr i b c) : Fr i a c :=
  ⟨h2.1.trans h1.1, fun j hj => (h2.2 j hj).trans (h1.2 j hj)⟩

theorem Fr.ite {i : Nat} {e x y : RiskEngine} (c : Prop) [Decidable c] (hx : Fr i e x)
    (hy : Fr i e y) : Fr i e (if c then x else y) := by
  split <;> assumption

theorem Fr.accs {i : Nat} {e e' : RiskEngine} (hv : e'.vault = e.vault)
    (ha : e'.accounts = e.accounts) : Fr i e e' :=
  ⟨hv, fun j _ => by unfold Local.acc; rw [ha]⟩

theorem fr_setAcc (e : RiskEngine) (i : Nat) (a : Account) : Fr i e (Local.setAcc e i a) :=
  ⟨rfl, fun j hj => by
    unfold Local.acc Local.setAcc
    simp only [Array.getElem?_setIfInBounds_ne (Ne.symm hj)]⟩

theorem fr_modAcc (e : RiskEngine) (i : Nat) (f : Account → Account) :
    Fr i e (Local.modAcc e i f) := fr_setAcc _ _ _

theorem fr_set_capital (e : RiskEngine) (i c : Nat) : Fr i e (Local.set_capital e i c) :=
  Fr.trans (Fr.accs rfl rfl) (fr_modAcc _ _ _)

theorem fr_set_pnl (e : RiskEngine) (i : Nat) (p : Int) : Fr i e (Local.set_pnl e i p) :=
  Fr.trans (Fr.accs rfl rfl) (fr_modAcc _ _ _)

theorem fr_credit (e : RiskEngine) (i p : Nat) : Fr i e (Local.creditInsurance e p) :=
  Fr.accs rfl rfl

theorem fr_pay_fee_debt (e : RiskEngine) (i : Nat) :
    Fr i e (Local.pay_fee_debt_from_capital e i) := by
  unfold Local.pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · exact (fr_set_capital _ _ _).trans ((fr_credit _ i _).trans (fr_modAcc _ _ _))
    · exact Fr.rfl'
  · exact Fr.rfl'

theorem fr_settleLoss (e : RiskEngine) (i : Nat) : Fr i e (settleLossCore e i) := by
  unfold settleLossCore
  dsimp only
  split
  · have key : ∀ x, Fr i e x → Fr i e (if (Local.acc x i).pnl < 0 then Local.set_pnl x i 0 else x) :=
      fun x hx => Fr.ite _ (hx.trans (fr_set_pnl _ _ _)) hx
    apply key
    exact Fr.ite _ ((fr_set_capital _ _ _).trans (fr_set_pnl _ _ _)) Fr.rfl'
  · exact Fr.rfl'

theorem fr_warmupConvert (e : RiskEngine) (i : Nat) : Fr i e (warmupConvertCore e i) := by
  unfold warmupConvertCore
  dsimp only
  split
  · refine Fr.trans ?_ (fr_modAcc _ _ _)
    refine Fr.trans ?_ (fr_modAcc _ _ _)
    split
    · exact (fr_set_pnl _ _ _).trans ((fr_set_capital _ _ _).trans (fr_pay_fee_debt _ _))
    · exact Fr.rfl'
  · exact Fr.rfl'

theorem fr_settle_warmup {M i : Nat} {e e' : RiskEngine}
    (h : settle_warmup_to_capital M e i = .ok e') : Fr i e e' := by
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  · cases h; exact (fr_settleLoss _ _).trans (fr_warmupConvert _ _)


theorem slot_frame {e e1 : RiskEngine} {now : Nat}
    (h : Local.set_current_slot_monotonic e now = .ok e1) :
    e1 = { e with current_slot := now } := by
  unfold Local.set_current_slot_monotonic at h
  split at h
  · cases h
  · exact (Except.ok.inj h).symm

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact absurd h (by intro h'; cases h')
  | ok a => exact ⟨a, rfl, h⟩
/-- Harnesses 6 `i7_user_isolation_deposit` and 23
    `fast_frame_deposit_only_mutates_one_account_vault_and_warmup`, for every engine, slot and
    amount: a successful deposit adds exactly `amount` to the vault (the inflow check guarantees no
    saturation) and leaves every other account, in particular its capital and PnL, bit-for-bit
    unchanged. No user's deposit can move another user's money. (Kani's third claim, "insurance
    unchanged", holds only because its parameters set the maintenance fee to 0; with a fee, the
    deposit first pays accrued fee debt into insurance, by design: see the scope file.) -/
theorem deposit_frame {M : Nat} {e e' : RiskEngine} {idx amount now : Nat}
    (h : deposit M e idx amount now = .ok e') :
    Local.check_inflow { e with current_slot := now } amount amount amount
        (Local.acc e idx).capital = .ok () ∧
      e'.vault = e.vault + amount ∧ ∀ j, j ≠ idx → Local.acc e' j = Local.acc e j := by
  unfold deposit at h
  obtain ⟨e1, hs, h⟩ := bind_ok h
  have he1 := slot_frame hs
  subst he1
  dsimp only at h
  cases hU : Local.is_used M { e with current_slot := now } idx
  · rw [if_pos (by simp [hU])] at h
    obtain ⟨u, hu, -⟩ := bind_ok h
    cases hu
  · rw [if_neg (by simp [hU])] at h
    obtain ⟨u2, hci, h⟩ := bind_ok h
    obtain ⟨e6, hsw, h⟩ := bind_ok h
    have he' : e' = Local.pay_fee_debt_from_capital e6 idx := (Except.ok.inj h).symm
    subst he'
    have f6 := (fr_settle_warmup hsw).trans (fr_pay_fee_debt e6 idx)
    have f5 := (fr_set_capital _ idx _).trans f6
    refine ⟨hci, ?_, fun j hj => ?_⟩
    · rw [f5.1]
      obtain ⟨cv, -, -, -⟩ := check_inflow_fields hci
      exact (add_u128_of_checked cv)
    · rw [f5.2 j hj]
      unfold Local.acc Local.creditInsurance Local.setAcc
      simp only [Array.getElem?_setIfInBounds_ne (Ne.symm hj)]
/-! ### Settlement steps touch only their own account -/

theorem pure_ok {α : Type} {a b : α} (h : (pure a : Result α) = .ok b) : a = b := Except.ok.inj h

theorem fr_fundingPay {e e' : RiskEngine} {i : Nat} {df : Int}
    (h : Local.fundingPayStep e i df = .ok e') : Fr i e e' := by
  unfold Local.fundingPayStep at h
  split at h
  · obtain ⟨raw, -, h⟩ := bind_ok h
    have fin : ∀ p : Int, (do
        let new_pnl ← Local.okOr (i128_checked_sub (Local.acc e i).pnl p) RiskError.Overflow
        pure (Local.set_pnl e i new_pnl) : Result RiskEngine) = .ok e' → Fr i e e' := by
      intro p hp
      obtain ⟨np, -, hp⟩ := bind_ok hp
      rw [← pure_ok hp]; exact fr_set_pnl _ _ _
    dsimp only at h
    split at h
    · obtain ⟨r, -, h⟩ := bind_ok h
      obtain ⟨p, -, h⟩ := bind_ok h
      exact fin p h
    · obtain ⟨p, -, h⟩ := bind_ok h
      exact fin p h
  · rw [← pure_ok h]; exact Fr.rfl'

theorem fr_funding {e e' : RiskEngine} {i : Nat} (h : Local.settle_account_funding e i = .ok e') :
    Fr i e e' := by
  unfold Local.settle_account_funding at h
  obtain ⟨df, -, h⟩ := bind_ok h
  obtain ⟨e2, h2, h⟩ := bind_ok h
  rw [← pure_ok h]
  exact (fr_fundingPay h2).trans (fr_modAcc _ _ _)

theorem fr_touch {M i : Nat} {e e' : RiskEngine} (h : Local.touch_account M e i = .ok e') :
    Fr i e e' := by
  unfold Local.touch_account at h
  split at h
  · cases h
  · exact fr_funding h

theorem fr_mark {M i p : Nat} {e e' : RiskEngine} (h : Local.settle_mark_to_oracle M e i p = .ok e') :
    Fr i e e' := by
  unfold Local.settle_mark_to_oracle at h
  split at h
  · cases h
  · split at h
    · cases h; exact fr_modAcc _ _ _
    · obtain ⟨m, -, h⟩ := bind_ok h
      obtain ⟨np, -, h⟩ := bind_ok h
      rw [← pure_ok h]; exact (fr_set_pnl _ _ _).trans (fr_modAcc _ _ _)

theorem fr_slope {M i : Nat} {e e' : RiskEngine} (h : Local.update_warmup_slope M e i = .ok e') :
    Fr i e e' := by
  unfold Local.update_warmup_slope at h
  split at h
  · cases h
  · rw [← Except.ok.inj h]; exact fr_modAcc _ _ _

theorem fr_restart {M i : Nat} {g : Bool} {e e' : RiskEngine}
    (h : Local.restartWarmupIf M e i g = .ok e') : Fr i e e' := by
  unfold Local.restartWarmupIf at h
  split at h
  · exact fr_slope h
  · cases h; exact Fr.rfl'

theorem fr_feeCharge (e : RiskEngine) (i now dt : Nat) :
    Fr i e (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge
  dsimp only
  split
  · exact (fr_modAcc _ _ _).trans ((fr_set_capital _ _ _).trans ((fr_credit _ i _).trans (fr_modAcc _ _ _)))
  · exact fr_modAcc _ _ _

theorem fr_maint {M i now p : Nat} {e e' : RiskEngine} {paid : Nat}
    (h : Local.settle_maintenance_fee M e i now p = .ok (e', paid)) : Fr i e e' := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h; exact Fr.rfl'
    · split at h
      · cases h
      · rw [show e' = _ from (congrArg Prod.fst (Except.ok.inj h)).symm]
        exact fr_feeCharge _ _ _ _

theorem tail_shape {α : Type} {X r : α} {c : Prop} [Decidable c] {d : Bool} {err : RiskError}
    (h : (if c then (if d = true then (do (throw err : Result Unit); pure X) else pure X)
      else pure X) = (.ok r : Result α)) : X = r := by
  split at h
  · split at h
    · cases h
    · exact pure_ok h
  · exact pure_ok h

theorem fr_slot {e e1 : RiskEngine} {i now : Nat}
    (h : Local.set_current_slot_monotonic e now = .ok e1) : Fr i e e1 := by
  rw [slot_frame h]; exact Fr.accs rfl rfl

theorem fr_touch_full {M i now p : Nat} {e e' : RiskEngine}
    (h : Local.touch_account_full M e i now p = .ok e') : Fr i e e' := by
  unfold Local.touch_account_full at h
  obtain ⟨e1, h1, h⟩ := bind_ok h
  obtain ⟨e2, h2, h⟩ := bind_ok h
  obtain ⟨e3, h3, h⟩ := bind_ok h
  obtain ⟨e4, h4, h⟩ := bind_ok h
  obtain ⟨⟨e5, paid⟩, h5, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨e6, h6, h⟩ := bind_ok h
  try dsimp only at h
  have hx := tail_shape h
  rw [← hx]
  exact (fr_slot h1).trans ((fr_touch h2).trans ((fr_mark h3).trans ((fr_restart h4).trans
    ((fr_maint h5).trans ((fr_settle_warmup h6).trans (fr_pay_fee_debt _ _))))))

theorem jp_if {β : Type} {c : Prop} [Decidable c] {err : RiskError} {jp : Unit → Result β} {r : β}
    (h : (if c then (throw err >>= jp) else jp ()) = .ok r) : ¬c ∧ jp () = .ok r := by
  split at h
  · cases h
  · exact ⟨by assumption, h⟩

theorem jp_if2 {β : Type} {c : Prop} [Decidable c] {d : Prop} [Decidable d] {err : RiskError}
    {jp : Unit → Result β} {r : β}
    (h : (if c then (if d then (throw err >>= jp) else jp ()) else jp ()) = .ok r) :
    jp () = .ok r := by
  split at h
  · exact (jp_if h).2
  · exact h

/-- The commit stage of `withdraw` (`colada.rs:2793–2855`) on the touched engine. -/
theorem withdrawCommit_ok {e e' : RiskEngine} {idx amount p : Nat}
    (h : withdrawCommit e idx amount p = .ok e') :
    amount ≤ (Local.acc e idx).capital ∧
      e' = { Local.set_capital e idx (sub_u128 (Local.acc e idx).capital amount) with
              vault := sub_u128 (Local.set_capital e idx
                (sub_u128 (Local.acc e idx).capital amount)).vault amount } ∧
      ((Local.acc e idx).position_size ≠ 0 →
        mul_u128 (notionalAt (Local.acc e idx).position_size p) e.params.initial_margin_bps / 10000
          ≤ withdrawEquityAfter e (sub_u128 (Local.acc e idx).capital amount) (Local.acc e idx).pnl
              (Local.acc e idx).position_size (Local.acc e idx).entry_price
              (Local.acc e idx).fee_credits p) ∧
      ((Local.acc e' idx).position_size ≠ 0 →
        is_above_maintenance_margin_mtm e' (Local.acc e' idx) p = true) := by
  unfold withdrawCommit at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hcap
    split at h
    · cases h
    · rename_i him
      split at h
      · cases h
      · rename_i hmm
        cases h
        refine ⟨by omega, rfl, fun hp => ?_, fun hp => ?_⟩
        · exact Nat.le_of_not_lt (fun hl => him ⟨hp, hl⟩)
        · cases hb : is_above_maintenance_margin_mtm _ _ p
          · exact absurd ⟨hp, by simp [hb]⟩ hmm
          · rfl

/-- Harnesses 7 `i7_user_isolation_withdrawal`, 10 `withdrawal_requires_sufficient_balance` and
    24 `fast_frame_withdraw_only_mutates_one_account_vault_and_warmup`, for every engine, slot,
    oracle price and amount. A successful withdrawal (1) ran the full settlement of the account
    first, (2) paid out no more than the capital the account holds AFTER that settlement, (3) took
    exactly `amount` out of the vault (saturating, as the Rust `sub_u128`), and (4) left every
    other account, in particular its capital and PnL, bit-for-bit unchanged. No one can withdraw
    more than their settled capital, and no one's withdrawal moves another account's money. -/
theorem withdraw_frame {M : Nat} {e e' : RiskEngine} {idx amount now p : Nat}
    (h : withdraw M e idx amount now p = .ok e') :
    ∃ e2, Local.touch_account_full M { e with current_slot := now } idx now p = .ok e2 ∧
      amount ≤ (Local.acc e2 idx).capital ∧
      e'.vault = sub_u128 e.vault amount ∧
      ∀ j, j ≠ idx → Local.acc e' j = Local.acc e j := by
  unfold withdraw at h
  obtain ⟨e1, h1, h⟩ := bind_ok h
  have he1 := slot_frame h1
  subst he1
  obtain ⟨-, h⟩ := jp_if h
  obtain ⟨u, -, h⟩ := bind_ok h
  obtain ⟨u, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := jp_if h
  obtain ⟨e2, h2, h⟩ := bind_ok h
  obtain ⟨hcap, he', -, -⟩ := withdrawCommit_ok h
  subst he'
  have F2 : Fr idx e e2 := (Fr.accs (i := idx) (e := e) (e' := { e with current_slot := now }) rfl rfl).trans
    (fr_touch_full h2)
  have F3 := F2.trans (fr_set_capital e2 idx (sub_u128 (Local.acc e2 idx).capital amount))
  refine ⟨e2, h2, by omega, ?_, fun j hj => ?_⟩
  · show sub_u128 _ amount = _
    rw [F3.1]
  · rw [← F3.2 j hj]; rfl
end ColadaEngine.Percolator.Kani.Part1
