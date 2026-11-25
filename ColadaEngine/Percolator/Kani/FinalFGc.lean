/-
  Conservation of `execute_trade` (`colada.rs:2978`), the part shared by Kani harnesses 122,
  125, 126 and 145–147: the settle phase (`tradeSettle`) and the commit (`tradeCommit`) keep
  `c_tot + insurance ≤ vault` and keep BOTH traded accounts' capital inside `c_tot`. About
  wt/i's model (`Percolator/Trading.lean`, `Local` copies). See `docs/scope/fg.md`.
-/
import ColadaEngine.Percolator.Kani.Part3R5

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator ColadaEngine.Percolator.Local

/-! ## A step that moves money only through one account -/

/-- From `e` to `e'` money moves only through account `i`: the vault and every other account's
    capital are unchanged, `i`'s capital does not grow, what insurance gains `i`'s capital
    loses (at least), and `c_tot` moves by exactly `i`'s capital change. -/
structure MStep (i : Nat) (e e' : RiskEngine) : Prop where
  vault : e'.vault = e.vault
  size : e'.accounts.size = e.accounts.size
  others : ∀ j, j ≠ i → (acc e' j).capital = (acc e j).capital
  cap : (acc e' i).capital ≤ (acc e i).capital
  ins : e'.insurance_fund.balance + (acc e' i).capital ≤
    e.insurance_fund.balance + (acc e i).capital
  ctot : (acc e i).capital ≤ e.c_tot → e.c_tot < 2 ^ 128 →
    e'.c_tot + (acc e i).capital = e.c_tot + (acc e' i).capital

theorem MStep.refl (i : Nat) (e : RiskEngine) : MStep i e e :=
  ⟨rfl, rfl, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

theorem MStep.trans {i : Nat} {a b c : RiskEngine} (h1 : MStep i a b) (h2 : MStep i b c) :
    MStep i a c := by
  refine ⟨h2.vault.trans h1.vault, h2.size.trans h1.size,
    fun j hj => (h2.others j hj).trans (h1.others j hj), Nat.le_trans h2.cap h1.cap,
    Nat.le_trans h2.ins h1.ins, fun hc ht => ?_⟩
  have e1 := h1.ctot hc ht
  have := h1.cap
  have e2 := h2.ctot (by omega) (by omega)
  omega

/-- A step that moves no money at all. -/
theorem MStep.frame {i : Nat} {e e' : RiskEngine} (hv : e'.vault = e.vault)
    (hs : e'.accounts.size = e.accounts.size) (hc : e'.c_tot = e.c_tot)
    (hi : e'.insurance_fund.balance = e.insurance_fund.balance)
    (hcap : ∀ j, (acc e' j).capital = (acc e j).capital) : MStep i e e' :=
  ⟨hv, hs, fun j _ => hcap j, Nat.le_of_eq (hcap i), Nat.le_of_eq (by rw [hi, hcap i]),
    fun _ _ => by rw [hc, hcap i]⟩

section steps
variable {M : Nat} {e e' : RiskEngine} {i k : Nat}

theorem ms_set_pnl {p : Int} : MStep k e (set_pnl e i p) :=
  MStep.frame rfl set_pnl_accounts_size rfl rfl (fun _ => set_pnl_capital)

theorem ms_modAcc {f : Account → Account} (hf : ∀ a, (f a).capital = a.capital) :
    MStep k e (modAcc e i f) :=
  MStep.frame rfl modAcc_accounts_size rfl rfl (fun j => by
    rw [acc_modAcc]
    split
    · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf _
    · rfl)

theorem ms_set_capital_down {c : Nat} (hi : i < e.accounts.size) (hc : c ≤ (acc e i).capital) :
    MStep i e (set_capital e i c) := by
  have hself : (acc (set_capital e i c) i).capital = c := by rw [acc_set_capital_self hi]
  refine ⟨rfl, ?_, fun j hj => ?_, by rw [hself]; exact hc,
    by rw [hself, set_capital_insurance]; omega, fun hle hlt => ?_⟩
  · unfold set_capital; exact modAcc_accounts_size
  · unfold set_capital; dsimp only; rw [acc_modAcc, if_neg (fun h => hj h.1.symm)]; rfl
  · rw [hself]; unfold set_capital; dsimp only; rw [modAcc_c_tot]; dsimp only
    split
    · rename_i hge
      have : c = (acc e i).capital := by omega
      subst this
      rw [Nat.sub_self, Local.u128_sat_add_eq (by omega)]; omega
    · rw [u128_sat_sub_spec hlt]; omega

/-- Moving `pay ≤ capital` from account `i`'s capital into the insurance fund. -/
theorem ms_capPay {pay : Nat} (hi : i < e.accounts.size) (hp : pay ≤ (acc e i).capital) :
    MStep i e (creditInsurance (set_capital e i (u128_sat_sub (acc e i).capital pay)) pay) := by
  have h1 := ms_set_capital_down (c := u128_sat_sub (acc e i).capital pay) hi Local.u128_sat_sub_le
  have hself : (acc (set_capital e i (u128_sat_sub (acc e i).capital pay)) i).capital =
      u128_sat_sub (acc e i).capital pay := by rw [acc_set_capital_self hi]
  have hsub : u128_sat_sub (acc e i).capital pay + pay ≤ (acc e i).capital := by
    unfold u128_sat_sub satU; split <;> (try split) <;> omega
  have hb := creditInsurance_balance (e := set_capital e i (u128_sat_sub (acc e i).capital pay))
    (p := pay)
  refine ⟨h1.vault, h1.size, h1.others, h1.cap, ?_, h1.ctot⟩
  rw [creditInsurance_acc, hself]
  rw [set_capital_insurance] at hb
  omega

theorem ms_pay_fee_debt (hi : i < e.accounts.size) : MStep i e (pay_fee_debt_from_capital e i) := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · exact (ms_capPay hi (Nat.min_le_right _ _)).trans (ms_modAcc fun _ => rfl)
    · exact MStep.refl _ _
  · exact MStep.refl _ _

theorem fundingPayStep_ms {d : Int} (hs : fundingPayStep e i d = .ok e') : MStep k e e' := by
  unfold fundingPayStep at hs
  split at hs
  · simp only [ex_bind_ok] at hs
    obtain ⟨_, _, hs⟩ := hs
    split at hs
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at hs)
    · obtain ⟨_, _, _, _, np, _, rfl⟩ := hs; exact ms_set_pnl
    · obtain ⟨_, _, np, _, rfl⟩ := hs; exact ms_set_pnl
  · simp only [ex_pure_ok] at hs; subst hs; exact MStep.refl _ _

theorem touch_account_ms (hs : touch_account M e i = .ok e') : MStep k e e' := by
  unfold touch_account at hs
  split at hs
  · cases hs
  unfold settle_account_funding at hs
  simp only [ex_bind_ok, ex_pure_ok] at hs
  obtain ⟨_, _, e1, h1, rfl⟩ := hs
  exact (fundingPayStep_ms h1).trans (ms_modAcc fun _ => rfl)

theorem settle_mark_to_oracle_ms {o : Nat} (hs : settle_mark_to_oracle M e i o = .ok e') :
    MStep k e e' := by
  unfold settle_mark_to_oracle at hs
  split at hs
  · cases hs
  split at hs
  · cases hs; exact ms_modAcc fun _ => rfl
  simp only [ex_bind_ok, ex_pure_ok, okOr_ok] at hs
  obtain ⟨_, _, np, _, rfl⟩ := hs
  exact ms_set_pnl.trans (ms_modAcc fun _ => rfl)

theorem update_warmup_slope_ms (hs : update_warmup_slope M e i = .ok e') : MStep k e e' := by
  unfold update_warmup_slope at hs
  split at hs
  · cases hs
  · cases hs; exact ms_modAcc fun _ => rfl

theorem restartWarmupIf_ms {b : Bool} (hs : restartWarmupIf M e i b = .ok e') : MStep k e e' := by
  unfold restartWarmupIf at hs
  split at hs
  · exact update_warmup_slope_ms hs
  · cases hs; exact MStep.refl _ _

theorem maintenanceFeeCharge_ms {now dt : Nat} (hi : i < e.accounts.size) :
    MStep i e (maintenanceFeeCharge e i now dt).1 := by
  unfold maintenanceFeeCharge; dsimp only
  generalize hE : (modAcc e i fun a =>
      { a with last_fee_slot := now,
               fee_credits := i128_sat_sub a.fee_credits
                 (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) = E
  have h0 : MStep i e E := by subst hE; exact ms_modAcc fun _ => rfl
  have hiE : i < E.accounts.size := by rw [h0.size]; exact hi
  split
  · dsimp only
    refine h0.trans ((ms_capPay
      (pay := min (neg_i128_to_u128 (acc E i).fee_credits) (acc E i).capital) hiE
      (Nat.min_le_right _ _)).trans ?_)
    exact ms_modAcc fun _ => rfl
  · exact h0

theorem settle_maintenance_fee_ms {now o paid : Nat} (hi : i < e.accounts.size)
    (hs : settle_maintenance_fee M e i now o = .ok (e', paid)) : MStep i e e' := by
  unfold settle_maintenance_fee at hs
  split at hs
  · cases hs
  dsimp only at hs
  split at hs
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hs; rw [← hs.1]; exact MStep.refl _ _
  split at hs
  · cases hs
  · simp only [Except.ok.injEq] at hs
    have : e' = (maintenanceFeeCharge e i now (u64_sat_sub now (acc e i).last_fee_slot)).1 := by
      rw [hs]
    rw [this]; exact maintenanceFeeCharge_ms hi

theorem lossPayStep_ms (hi : i < e.accounts.size) : MStep i e (lossPayStep e i) := by
  unfold lossPayStep; dsimp only
  split
  · exact (ms_set_capital_down hi (Nat.sub_le _ _)).trans ms_set_pnl
  · exact MStep.refl _ _

theorem settleLossCore_ms (hi : i < e.accounts.size) : MStep i e (settleLossCore e i) := by
  unfold settleLossCore
  split
  · dsimp only
    split
    · exact (lossPayStep_ms hi).trans ms_set_pnl
    · exact lossPayStep_ms hi
  · exact MStep.refl _ _

theorem settle_loss_only_ms (hi : i < e.accounts.size) (hs : settle_loss_only M e i = .ok e') :
    MStep i e e' := by
  unfold settle_loss_only at hs
  split at hs
  · cases hs
  · cases hs; exact settleLossCore_ms hi

end steps

/-! ## The two traded accounts -/

/-- Conservation plus the fact a two-account step needs: the user's and the LP's capital are
    disjoint parts of `c_tot` (true when `c_tot = Σ capital`, which `canonical_inv` checks), both
    slots exist and the vault is a `u128`. -/
structure CP2 (e : RiskEngine) (u l : Nat) : Prop where
  ne : u ≠ l
  hu : u < e.accounts.size
  hl : l < e.accounts.size
  cons : e.c_tot + e.insurance_fund.balance ≤ e.vault
  vault : e.vault < 2 ^ 128
  pair : (acc e u).capital + (acc e l).capital ≤ e.c_tot

theorem CP2.step {e e' : RiskEngine} {u l i : Nat} (h : CP2 e u l) (hi : i = u ∨ i = l)
    (hs : MStep i e e') : CP2 e' u l := by
  obtain ⟨hne, hu, hl, hc, hv, hp⟩ := h
  have hcap : (acc e i).capital ≤ e.c_tot := by rcases hi with rfl | rfl <;> omega
  have hct := hs.ctot hcap (by omega)
  have hins := hs.ins
  refine ⟨hne, by rw [hs.size]; exact hu, by rw [hs.size]; exact hl, ?_, by rw [hs.vault]; exact hv, ?_⟩
  · rw [hs.vault]; omega
  · rcases hi with rfl | rfl
    · have := hs.others l (Ne.symm hne); omega
    · have := hs.others u hne; omega

section trade
variable {M : Nat} {e e' : RiskEngine}

/-- The settle phase of a trade (funding, mark, warmup restart and maintenance fee of both
    sides) keeps `CP2`: money only moves from a side's capital into insurance. -/
theorem tradeSettle_cp2 {l u now o una lna : Nat} (hc : CP2 e u l)
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) : CP2 e' u l := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  have c6 := (((((hc.step (Or.inl rfl) (touch_account_ms h1)).step (Or.inl rfl)
    (touch_account_ms h2)).step (Or.inl rfl) (settle_mark_to_oracle_ms h3)).step (Or.inl rfl)
    (settle_mark_to_oracle_ms h4)).step (Or.inl rfl) (restartWarmupIf_ms h5)).step (Or.inl rfl)
    (restartWarmupIf_ms h6)
  have c7 := c6.step (Or.inl rfl) (settle_maintenance_fee_ms c6.hu h7)
  exact c7.step (Or.inr rfl) (settle_maintenance_fee_ms c7.hl h8)

/-- The user's capital after the fill is the capital before minus the trading fee. -/
theorem tradeLegs_capital {user lp : Account} {o p fee : Nat} {x : Int} {g : TradeLegs}
    (h : tradeLegs user lp o p fee x = .ok g) : g.new_user_capital + fee = user.capital := by
  unfold tradeLegs at h
  simp only [ex_bind_ok, okOr_ok] at h
  obtain ⟨nu, _, nl, _, h⟩ := h
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, t, _, pu, _, pl, _, c, hc, rfl⟩ := h
  unfold u128_checked_sub chkU at hc
  split at hc
  · cases hc; simp only; omega
  · cases hc

/-- The commit moves the trading fee from the user's capital to insurance and leaves the LP's
    capital alone, so `CP2` is kept. -/
theorem tradeCommit_cp2 {l u o fee : Nat} {ou ol : Int} {g : TradeLegs} (hc : CP2 e u l)
    (hg : g.new_user_capital + fee = (acc e u).capital)
    (h : tradeCommit e l u o fee ou ol g = .ok e') : CP2 e' u l := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨oi, _, net, _, sa, _, rfl⟩ := h
  obtain ⟨hne, hu, hl, hcons, hv, hp⟩ := hc
  have hct : e.c_tot < 2 ^ 128 := by omega
  have hb := @Local.u128_sat_add_le e.insurance_fund.balance fee
  refine ⟨hne, ?_, ?_, ?_, hv, ?_⟩
  · simp only [accounts_size_setAcc]; exact hu
  · simp only [accounts_size_setAcc]; exact hl
  · show u128_sat_sub e.c_tot fee + add_u128 e.insurance_fund.balance fee ≤ e.vault
    unfold add_u128; rw [u128_sat_sub_spec hct]; omega
  · show (acc (setAcc (setAcc e u _) l _) u).capital + (acc (setAcc (setAcc e u _) l _) l).capital ≤
      u128_sat_sub e.c_tot fee
    rw [acc_setAcc_ne (Ne.symm hne), acc_setAcc_self hu, acc_setAcc_self (by simpa using hl),
      u128_sat_sub_spec hct]
    dsimp only
    omega

end trade

end ColadaEngine.Percolator.Kani
