/-
  Kani harnesses 1–49, lane P3: harness 25 `fast_frame_execute_trade_only_mutates_two_accounts`
  (`kani.rs:1502`) and harness 2 `fast_i2_withdraw_preserves_conservation` (`kani.rs:625`), over the trading model of wt/i (`Trading.lean`, `Proofs/Trading.lean`).
-/
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.Kani.Part1P3
open ColadaEngine.Percolator ColadaEngine.Percolator.Local
set_option autoImplicit false

/-- Every account outside `P` is the same in `e'` as in `e`. -/
def Fr (P : Nat → Prop) (e e' : RiskEngine) : Prop := ∀ j, ¬ P j → acc e' j = acc e j

/-- Helper. -/
theorem Fr.refl (P : Nat → Prop) (e : RiskEngine) : Fr P e e := fun _ _ => rfl
/-- Helper. -/
theorem Fr.trans {P : Nat → Prop} {a b c : RiskEngine} (h1 : Fr P a b) (h2 : Fr P b c) : Fr P a c :=
  fun j hj => (h2 j hj).trans (h1 j hj)

section
variable {P : Nat → Prop} {e : RiskEngine} {i : Nat}

/-- Helper: writes only the slot it is given. -/
theorem modAcc_fr {f : Account → Account} (hi : P i) : Fr P e (modAcc e i f) := by
  intro j hj
  rw [acc_modAcc]; split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact absurd hi hj
  · rfl

/-- Helper: writes only the slot it is given. -/
theorem set_pnl_fr {p : Int} (hi : P i) : Fr P e (set_pnl e i p) := by
  intro j hj
  unfold set_pnl; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, _⟩ := hb; exact absurd hi hj
  · simp only [hb, ite_false]; rfl

/-- Helper: writes only the slot it is given. -/
theorem set_capital_fr {c : Nat} (hi : P i) : Fr P e (set_capital e i c) := by
  intro j hj
  unfold set_capital; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, _⟩ := hb; exact absurd hi hj
  · simp only [hb, ite_false]; rfl

/-- Helper: writes only the slot it is given. -/
theorem creditInsurance_fr {p : Nat} : Fr P e (creditInsurance e p) := fun _ _ => rfl

/-- Helper: writes only the slot it is given. -/
theorem pay_fee_debt_fr (hi : P i) : Fr P e (pay_fee_debt_from_capital e i) := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · exact ((set_capital_fr hi).trans creditInsurance_fr).trans (modAcc_fr hi)
    · exact Fr.refl _ _
  · exact Fr.refl _ _

/-- Helper: writes only the slot it is given. -/
theorem lossPayStep_fr (hi : P i) : Fr P e (lossPayStep e i) := by
  unfold lossPayStep; dsimp only
  split
  · exact (set_capital_fr hi).trans (set_pnl_fr hi)
  · exact Fr.refl _ _

/-- Helper: writes only the slot it is given. -/
theorem settleLossCore_fr (hi : P i) : Fr P e (settleLossCore e i) := by
  unfold settleLossCore; dsimp only
  split
  · split
    · exact (lossPayStep_fr hi).trans (set_pnl_fr hi)
    · exact lossPayStep_fr hi
  · exact Fr.refl _ _

/-- Helper: writes only the slot it is given. -/
theorem warmupConvertCore_fr (hi : P i) : Fr P e (warmupConvertCore e i) := by
  unfold warmupConvertCore; dsimp only
  split
  · refine Fr.trans (Fr.trans ?_ (modAcc_fr hi)) (modAcc_fr hi)
    split
    · exact ((set_pnl_fr hi).trans (set_capital_fr hi)).trans (pay_fee_debt_fr hi)
    · exact Fr.refl _ _
  · exact Fr.refl _ _
end

section
variable {P : Nat → Prop} {M : Nat} {e e' : RiskEngine} {i : Nat}

/-- Helper: writes only the slot it is given. -/
theorem update_warmup_slope_fr (hi : P i) (h : update_warmup_slope M e i = .ok e') : Fr P e e' := by
  unfold update_warmup_slope at h
  split at h
  · cases h
  · cases h; exact modAcc_fr hi

/-- Helper: writes only the slot it is given. -/
theorem settle_loss_only_fr (hi : P i) (h : settle_loss_only M e i = .ok e') : Fr P e e' := by
  unfold settle_loss_only at h
  split at h
  · cases h
  · cases h; exact settleLossCore_fr hi

/-- Helper: writes only the slot it is given. -/
theorem settle_warmup_to_capital_fr (hi : P i) (h : settle_warmup_to_capital M e i = .ok e') :
    Fr P e e' := by
  rw [settle_warmup_to_capital_eq h]
  exact (settleLossCore_fr hi).trans (warmupConvertCore_fr hi)

/-- Helper: writes only the slot it is given. -/
theorem fundingPayStep_fr {d : Int} (hi : P i) (h : fundingPayStep e i d = .ok e') : Fr P e e' := by
  unfold fundingPayStep at h
  split at h
  · simp only [ex_bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at h)
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact set_pnl_fr hi
    · obtain ⟨_, _, _, _, rfl⟩ := h; exact set_pnl_fr hi
  · simp only [ex_pure_ok] at h; subst h; exact Fr.refl _ _

/-- Helper: writes only the slot it is given. -/
theorem settle_account_funding_fr (hi : P i) (h : settle_account_funding e i = .ok e') : Fr P e e' := by
  unfold settle_account_funding at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, e1, h1, rfl⟩ := h
  exact (fundingPayStep_fr hi h1).trans (modAcc_fr hi)

/-- Helper: writes only the slot it is given. -/
theorem settle_mark_to_oracle_fr {o : Nat} (hi : P i) (h : settle_mark_to_oracle M e i o = .ok e') :
    Fr P e e' := by
  unfold settle_mark_to_oracle at h
  split at h
  · cases h
  split at h
  · cases h; exact modAcc_fr hi
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact (set_pnl_fr hi).trans (modAcc_fr hi)

/-- Helper: writes only the slot it is given. -/
theorem touch_account_fr (hi : P i) (h : touch_account M e i = .ok e') : Fr P e e' := by
  unfold touch_account at h
  split at h
  · cases h
  · exact settle_account_funding_fr hi h

/-- Helper: writes only the slot it is given. -/
theorem maintenanceFeeCharge_fr {now dt : Nat} (hi : P i) :
    Fr P e (maintenanceFeeCharge e i now dt).1 := by
  unfold maintenanceFeeCharge; dsimp only
  split
  · dsimp only
    exact (((modAcc_fr hi).trans (set_capital_fr hi)).trans creditInsurance_fr).trans (modAcc_fr hi)
  · exact modAcc_fr hi

/-- Helper: writes only the slot it is given. -/
theorem settle_maintenance_fee_fr {now o paid : Nat} (hi : P i)
    (h : settle_maintenance_fee M e i now o = .ok (e', paid)) : Fr P e e' := by
  unfold settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact Fr.refl _ _
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have : e' = (maintenanceFeeCharge e i now (u64_sat_sub now (acc e i).last_fee_slot)).1 := by
      rw [h]
    rw [this]; exact maintenanceFeeCharge_fr hi

/-- Helper: writes only the slot it is given. -/
theorem restartWarmupIf_fr {b : Bool} (hi : P i) (h : restartWarmupIf M e i b = .ok e') : Fr P e e' := by
  unfold restartWarmupIf at h
  split at h
  · exact update_warmup_slope_fr hi h
  · cases h; exact Fr.refl _ _
end

section
variable {M : Nat} {e e' : RiskEngine}

/-- The pre-trade settlement (`colada.rs:3076–3105`) writes only the user and LP slots. -/
theorem tradeSettle_fr {l u now o una lna : Nat}
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) : Fr (fun j => j = u ∨ j = l) e e' := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  have hu : (fun j => j = u ∨ j = l) u := Or.inl rfl
  have hl : (fun j => j = u ∨ j = l) l := Or.inr rfl
  exact (touch_account_fr hu h1).trans <| (touch_account_fr hl h2).trans <|
    (settle_mark_to_oracle_fr hu h3).trans <| (settle_mark_to_oracle_fr hl h4).trans <|
    (restartWarmupIf_fr hu h5).trans <| (restartWarmupIf_fr hl h6).trans <|
    (settle_maintenance_fee_fr hu h7).trans (settle_maintenance_fee_fr hl h8)

/-- The post-trade settlement (`colada.rs:3418–3449`) writes only the user and LP slots. -/
theorem tradeAfter_fr {l u una lna : Nat} {g : TradeLegs}
    (h : tradeAfter M e l u g una lna = .ok e') : Fr (fun j => j = u ∨ j = l) e e' := by
  unfold tradeAfter at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  have hu : (fun j => j = u ∨ j = l) u := Or.inl rfl
  have hl : (fun j => j = u ∨ j = l) l := Or.inr rfl
  exact (restartWarmupIf_fr hu h1).trans <| (restartWarmupIf_fr hl h2).trans <|
    (settle_loss_only_fr hu h3).trans <|
    (settle_loss_only_fr hl h4).trans <| (settle_warmup_to_capital_fr hu h5).trans <|
    (settle_warmup_to_capital_fr hl h6).trans <| (update_warmup_slope_fr hu h7).trans
    (update_warmup_slope_fr hl h)

/-- The commit of a fill (`colada.rs:3290–3340`) writes only the user and LP slots. -/
theorem tradeCommit_fr {l u o fee : Nat} {ou ol : Int} {g : TradeLegs}
    (h : tradeCommit e l u o fee ou ol g = .ok e') : Fr (fun j => j = u ∨ j = l) e e' := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  intro j hj
  simp only [not_or] at hj
  show acc (setAcc (setAcc e u _) l _) j = acc e j
  rw [acc_setAcc, acc_setAcc]
  simp only [Ne.symm hj.1, Ne.symm hj.2, false_and, ite_false]
end

/-- Harness 25 `fast_frame_execute_trade_only_mutates_two_accounts` (`kani.rs:1502`), for every
    engine, every slab size, every size, oracle and matcher: a successful `execute_trade`
    (`colada.rs:2978`), fill or no fill, leaves every account other than the user and the LP
    exactly as it was (all fields, not only capital, PnL and position), and leaves the vault
    unchanged. A trade can never touch a third party's money. Hypothesis `hM`: the slab has
    `MAX_ACCOUNTS` slots (the account array is a fixed `[Account; MAX_ACCOUNTS]` in the Rust). -/
theorem execute_trade_frame {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (hM : e.accounts.size = M)
    (h : execute_trade M matcher e l u now o size = .ok e') :
    (∀ j, j ≠ u → j ≠ l → acc e' j = acc e j) ∧ e'.vault = e.vault := by
  refine ⟨?_, execute_trade_vault hM h⟩
  intro j hju hjl
  have hj : ¬ (j = u ∨ j = l) := by simp only [not_or]; exact ⟨hju, hjl⟩
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, _, b, _, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  cases b with
  | false => simp only [Bool.not_false, ite_true] at h; cases h; rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    unfold tradeFill at h
    simp only [ex_bind_ok] at h
    obtain ⟨⟨e2, una, lna⟩, h2, fee, _, g, hg, _, _, e3, h3, h4⟩ := h
    rw [tradeAfter_fr h4 j hj, tradeCommit_fr h3 j hj, tradeSettle_fr h2 j hj]
    rfl

/-- Harness 2 `fast_i2_withdraw_preserves_conservation` (`kani.rs:625`), for every engine, every
    account, amount, slot and oracle, including open positions, funding, PnL and fee debt (Kani has a
    fresh flat account and amounts below 10^4): after a successful `withdraw` (`colada.rs:2747`)
    the vault still covers all capital plus insurance, so the Rust solvency flag
    `signed_residual(vault, c_tot, insurance).0` (`colada.rs:959`, what Kani's
    `conservation_fast_no_funding` reads) is `true`. No withdrawal can take out money owed to
    others. The core is wt/i `withdraw_conserved`. Hypotheses, both maintained invariants:
    `hc` the vault covers capital plus insurance before, the account's capital is part of
    `c_tot` (`check_conservation`: `c_tot = Σ capital`) and the vault is a `u128`; `hp` the
    account's positive PnL is part of `pnl_pos_tot` and its PnL fits `i128` (`set_pnl` keeps
    the first, `Account` types the second). -/
theorem withdraw_keeps_solvent {M : Nat} {e e' : RiskEngine} {idx amount now o : Nat}
    (hc : ConsAt e idx) (hp : PPAt e idx) (h : withdraw M e idx amount now o = .ok e') :
    (signed_residual e'.vault e'.c_tot e'.insurance_fund.balance).1 = true := by
  have hC := withdraw_conserved hc hp h
  unfold Conserved at hC
  unfold signed_residual
  have := @u128_sat_add_le e'.c_tot e'.insurance_fund.balance
  rw [if_pos (by omega)]

end ColadaEngine.Percolator.Kani.Part1P3
