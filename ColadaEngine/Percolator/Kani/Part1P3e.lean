/-
  Kani harnesses 1–49, lane P3: harness 25 `fast_frame_execute_trade_only_mutates_two_accounts`
  (`kani.rs:1502`), insurance clause, over the trading model of wt/i.
-/
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.Kani.Part1P3
open ColadaEngine.Percolator ColadaEngine.Percolator.Local
set_option autoImplicit false

/-- The insurance balance is at least `b0` and is a `u128`. -/
def InsUp (b0 : Nat) (e : RiskEngine) : Prop :=
  b0 ≤ e.insurance_fund.balance ∧ e.insurance_fund.balance < 2 ^ 128

section
variable {b0 i : Nat} {e : RiskEngine}

/-- Helper: this step never lowers insurance. -/
theorem I_modAcc {f : Account → Account} (h : InsUp b0 e) : InsUp b0 (modAcc e i f) := h
/-- Helper: this step never lowers insurance. -/
theorem I_set_pnl {p : Int} (h : InsUp b0 e) : InsUp b0 (set_pnl e i p) := h
/-- Helper: this step never lowers insurance. -/
theorem I_set_capital {c : Nat} (h : InsUp b0 e) : InsUp b0 (set_capital e i c) := h
/-- Helper: this step never lowers insurance. -/
theorem I_credit {p : Nat} (h : InsUp b0 e) : InsUp b0 (creditInsurance e p) :=
  ⟨Nat.le_trans h.1 (u128_sat_add_ge_left h.2), u128_sat_add_lt⟩

/-- Helper: this step never lowers insurance. -/
theorem I_pay_fee_debt (h : InsUp b0 e) : InsUp b0 (pay_fee_debt_from_capital e i) := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · exact I_modAcc (I_credit (I_set_capital h))
    · exact h
  · exact h

/-- Helper: this step never lowers insurance. -/
theorem I_lossPay (h : InsUp b0 e) : InsUp b0 (lossPayStep e i) := by
  unfold lossPayStep; dsimp only
  split
  · exact I_set_pnl (I_set_capital h)
  · exact h

/-- Helper: this step never lowers insurance. -/
theorem I_settleLoss (h : InsUp b0 e) : InsUp b0 (settleLossCore e i) := by
  unfold settleLossCore; dsimp only
  split
  · split
    · exact I_set_pnl (I_lossPay h)
    · exact I_lossPay h
  · exact h

/-- Helper: this step never lowers insurance. -/
theorem I_convert (h : InsUp b0 e) : InsUp b0 (warmupConvertCore e i) := by
  unfold warmupConvertCore; dsimp only
  split
  · refine I_modAcc (I_modAcc ?_)
    split
    · exact I_pay_fee_debt (I_set_capital (I_set_pnl h))
    · exact h
  · exact h
end

section
variable {b0 i M : Nat} {e e' : RiskEngine}

/-- Helper: this step never lowers insurance. -/
theorem I_fundingPay {d : Int} (h : InsUp b0 e) (hs : fundingPayStep e i d = .ok e') : InsUp b0 e' := by
  unfold fundingPayStep at hs
  split at hs
  · simp only [ex_bind_ok] at hs
    obtain ⟨_, _, hs⟩ := hs
    split at hs
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at hs)
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact I_set_pnl h
    · obtain ⟨_, _, _, _, rfl⟩ := hs; exact I_set_pnl h
  · simp only [ex_pure_ok] at hs; subst hs; exact h

/-- Helper: this step never lowers insurance. -/
theorem I_touch (h : InsUp b0 e) (hs : touch_account M e i = .ok e') : InsUp b0 e' := by
  unfold touch_account at hs
  split at hs
  · cases hs
  · unfold settle_account_funding at hs
    simp only [ex_bind_ok, ex_pure_ok] at hs
    obtain ⟨_, _, e1, h1, rfl⟩ := hs
    exact I_modAcc (I_fundingPay h h1)

/-- Helper: this step never lowers insurance. -/
theorem I_mark {o : Nat} (h : InsUp b0 e) (hs : settle_mark_to_oracle M e i o = .ok e') : InsUp b0 e' := by
  unfold settle_mark_to_oracle at hs
  split at hs
  · cases hs
  split at hs
  · cases hs; exact I_modAcc h
  simp only [ex_bind_ok, ex_pure_ok] at hs
  obtain ⟨_, _, _, _, rfl⟩ := hs
  exact I_modAcc (I_set_pnl h)

/-- Helper: this step never lowers insurance. -/
theorem I_slope (h : InsUp b0 e) (hs : update_warmup_slope M e i = .ok e') : InsUp b0 e' := by
  unfold update_warmup_slope at hs
  split at hs
  · cases hs
  · cases hs; exact I_modAcc h

/-- Helper: this step never lowers insurance. -/
theorem I_restart {b : Bool} (h : InsUp b0 e) (hs : restartWarmupIf M e i b = .ok e') : InsUp b0 e' := by
  unfold restartWarmupIf at hs
  split at hs
  · exact I_slope h hs
  · cases hs; exact h

/-- Helper: this step never lowers insurance. -/
theorem I_maint {now o p : Nat} (h : InsUp b0 e) (hs : settle_maintenance_fee M e i now o = .ok (e', p)) :
    InsUp b0 e' := by
  unfold settle_maintenance_fee at hs
  split at hs
  · cases hs
  dsimp only at hs
  split at hs
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hs; rw [← hs.1]; exact h
  split at hs
  · cases hs
  · simp only [Except.ok.injEq] at hs
    have he : e' = (maintenanceFeeCharge e i now (u64_sat_sub now (acc e i).last_fee_slot)).1 := by
      rw [hs]
    rw [he]
    unfold maintenanceFeeCharge; dsimp only
    split
    · exact I_modAcc (I_credit (I_set_capital (I_modAcc h)))
    · exact I_modAcc h

/-- Helper: this step never lowers insurance. -/
theorem I_loss_only (h : InsUp b0 e) (hs : settle_loss_only M e i = .ok e') : InsUp b0 e' := by
  unfold settle_loss_only at hs
  split at hs
  · cases hs
  · cases hs; exact I_settleLoss h

/-- Helper: this step never lowers insurance. -/
theorem I_warmup (h : InsUp b0 e) (hs : settle_warmup_to_capital M e i = .ok e') : InsUp b0 e' := by
  rw [settle_warmup_to_capital_eq hs]
  exact I_convert (I_settleLoss h)
end

section
variable {b0 M : Nat} {e e' : RiskEngine}

/-- Helper: this step never lowers insurance. -/
theorem I_tradeSettle {l u now o una lna : Nat} (h : InsUp b0 e)
    (hs : tradeSettle M e l u now o = .ok (e', una, lna)) : InsUp b0 e' := by
  unfold tradeSettle at hs
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at hs
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := hs
  subst he
  exact I_maint (I_maint (I_restart (I_restart (I_mark (I_mark (I_touch (I_touch h h1) h2) h3) h4) h5) h6) h7) h8

/-- Helper: this step never lowers insurance. -/
theorem I_tradeAfter {l u una lna : Nat} {g : TradeLegs} (h : InsUp b0 e)
    (hs : tradeAfter M e l u g una lna = .ok e') : InsUp b0 e' := by
  unfold tradeAfter at hs
  simp only [ex_bind_ok] at hs
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, hs⟩ := hs
  exact I_slope (I_slope (I_warmup (I_warmup (I_loss_only (I_loss_only (I_restart (I_restart h h1) h2) h3) h4) h5) h6) h7) hs

/-- Helper: this step never lowers insurance. -/
theorem I_tradeCommit {l u o fee : Nat} {ou ol : Int} {g : TradeLegs} (h : InsUp b0 e)
    (hs : tradeCommit e l u o fee ou ol g = .ok e') : InsUp b0 e' := by
  unfold tradeCommit at hs
  simp only [ex_bind_ok, ex_pure_ok] at hs
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hs
  exact ⟨Nat.le_trans h.1 (u128_sat_add_ge_left h.2), u128_sat_add_lt⟩
end

/-- Harness 25, insurance clause (`kani.rs:1550`), for every engine, size, oracle and matcher: a
    successful `execute_trade` (`colada.rs:2978`) never lowers the insurance balance. Fees and
    fee-debt sweeps only add to it (saturating), and no step of the trade pays out of it.
    Hypothesis `hb`: the balance is a `u128` (its Rust type, `RiskEngine.WF`). -/
theorem execute_trade_insurance_up {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (hb : e.insurance_fund.balance < 2 ^ 128)
    (h : execute_trade M matcher e l u now o size = .ok e') :
    e.insurance_fund.balance ≤ e'.insurance_fund.balance := by
  have h0 : InsUp e.insurance_fund.balance e := ⟨Nat.le_refl _, hb⟩
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, _, b, _, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  cases b with
  | false => simp only [Bool.not_false, ite_true] at h; cases h; exact Nat.le_refl _
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    unfold tradeFill at h
    simp only [ex_bind_ok] at h
    obtain ⟨⟨e2, una, lna⟩, h2, fee, _, g, hg, _, _, e3, h3, h4⟩ := h
    have h0' : InsUp e.insurance_fund.balance { e with current_slot := now } := h0
    exact (I_tradeAfter (I_tradeCommit (I_tradeSettle h0' h2) h3) h4).1

end ColadaEngine.Percolator.Kani.Part1P3
