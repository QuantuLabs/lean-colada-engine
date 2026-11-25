/-
  The full settlement `touch_account_full` (colada.rs:2604) of an account that holds a position
  keeps Kani's `canonical_inv` (`CanonInv`, `Part2Q3.lean`), and so does `withdraw`
  (colada.rs:2747) from such an account.
-/
import ColadaEngine.Percolator.Proofs.SettleInv

namespace ColadaEngine.Percolator.FS
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3

/-- A settlement step of the shape of `touch_account` / `settle_mark_to_oracle` (a PnL write,
    then a field write that keeps PnL and reserve) keeps the reserve and keeps PnL an `i128`. -/
theorem pnlStep_acct {e e1 : RiskEngine} {i : Nat} {f : Account → Account}
    (hsz : i < e.accounts.size) (hw : PnlWrite e e1 i)
    (hf : ∀ a, (f a).pnl = a.pnl ∧ (f a).reserved_pnl = a.reserved_pnl) :
    (acct (Local.modAcc e1 i f) i).reserved_pnl = (acct e i).reserved_pnl ∧
      (I128_MIN ≤ (acct e i).pnl → (acct e i).pnl < 2 ^ 127 →
        I128_MIN ≤ (acct (Local.modAcc e1 i f) i).pnl ∧
          (acct (Local.modAcc e1 i f) i).pnl < 2 ^ 127) := by
  have hfr := pnlWrite_frame hsz hw
  have hsz1 : i < e1.accounts.size := by
    rcases hfr with h' | rfl
    · rw [h'.2.1]; exact hsz
    · exact hsz
  rw [acct_modAcc_self hsz1, (hf _).1, (hf _).2]
  rcases hfr with ⟨-, -, -, -, -, -, -, -, -, hr, -, -, -, -, -, -, -, hin⟩ | rfl
  · exact ⟨hr, fun _ _ => ⟨hin.1, hin.2⟩⟩
  · exact ⟨rfl, fun h1 h2 => ⟨h1, h2⟩⟩

theorem touch_account_acct {M : Nat} {e e' : RiskEngine} {i : Nat} (hsz : i < e.accounts.size)
    (h : Local.touch_account M e i = .ok e') :
    (acct e' i).reserved_pnl = (acct e i).reserved_pnl ∧
      (I128_MIN ≤ (acct e i).pnl → (acct e i).pnl < 2 ^ 127 →
        I128_MIN ≤ (acct e' i).pnl ∧ (acct e' i).pnl < 2 ^ 127) := by
  obtain ⟨-, e1, hw, rfl⟩ := touch_account_shape h
  exact pnlStep_acct hsz hw (fun _ => ⟨rfl, rfl⟩)

theorem settle_mark_acct {M : Nat} {e e' : RiskEngine} {i o : Nat} (hsz : i < e.accounts.size)
    (h : Local.settle_mark_to_oracle M e i o = .ok e') :
    (acct e' i).reserved_pnl = (acct e i).reserved_pnl ∧
      (I128_MIN ≤ (acct e i).pnl → (acct e i).pnl < 2 ^ 127 →
        I128_MIN ≤ (acct e' i).pnl ∧ (acct e' i).pnl < 2 ^ 127) := by
  obtain ⟨-, e1, hw, rfl⟩ := settle_mark_shape h
  exact pnlStep_acct hsz hw (fun _ => ⟨rfl, rfl⟩)

/-- Restarting the warmup clock with a slope at most the account's positive PnL keeps the whole
    canonical invariant. -/
theorem slope_write_canon {M : Nat} {e : RiskEngine} {i S cs : Nat} (hinv : CanonInv M e)
    (hu : is_used M e i = true) (hw : (acct e i).pnl < 2 ^ 127)
    (hS : S ≤ clamp_pos_i128 (acct e i).pnl) :
    CanonInv M (Local.modAcc e i fun a =>
      { a with warmup_slope_per_step := S, warmup_started_at_slot := cs }) := by
  rw [Q6.local_modAcc_eq]
  refine ⟨setAcct_inert_inv hinv.1 hu rfl rfl rfl rfl, hinv.2.1, PAI_setAcct hinv.2.2 fun hu' => ?_⟩
  have hpa := hinv.2.2 i hu'
  refine ⟨hpa.1, hpa.2.1, hpa.2.2.1, ?_⟩
  show S ≠ U128_MAX
  unfold clamp_pos_i128 at hS; unfold U128_MAX
  split at hS <;> omega

/-- `colada.rs:2354` `update_warmup_slope` (and the conditional restart around it) keeps the whole
    canonical invariant and moves no PnL, reserve, capital or aggregate. -/
theorem restartWarmupIf_canon {M : Nat} {e e' : RiskEngine} {i : Nat} {b : Bool}
    (hinv : CanonInv M e) (hu : is_used M e i = true) (hw : (acct e i).pnl < 2 ^ 127)
    (h : Local.restartWarmupIf M e i b = .ok e') :
    CanonInv M e' ∧ is_used M e' i = true ∧ e'.pnl_pos_tot = e.pnl_pos_tot ∧
      (acct e' i).pnl = (acct e i).pnl ∧ (acct e' i).reserved_pnl = (acct e i).reserved_pnl := by
  have hsz : i < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  unfold Local.restartWarmupIf at h
  split at h
  · unfold Local.update_warmup_slope at h
    split at h
    · cases h
    simp only [Except.ok.injEq] at h
    subst h
    have hS : (if e.params.warmup_period_slots > 0 then
          sub_u128 (clamp_pos_i128 (Local.acc e i).pnl) (Local.acc e i).reserved_pnl /
            e.params.warmup_period_slots
        else sub_u128 (clamp_pos_i128 (Local.acc e i).pnl) (Local.acc e i).reserved_pnl) ≤
        clamp_pos_i128 (acct e i).pnl := by
      rw [acc_eq_acct]
      have h1 := u128_sat_sub_le (clamp_pos_i128 (acct e i).pnl) (acct e i).reserved_pnl
      unfold sub_u128
      split
      · exact Nat.le_trans (Nat.div_le_self _ _) h1
      · exact h1
    refine ⟨slope_write_canon hinv hu hw hS, hu, rfl, ?_, ?_⟩
    · rw [acct_modAcc_self hsz]
    · rw [acct_modAcc_self hsz]
  · simp only [Except.ok.injEq] at h
    subst h
    exact ⟨hinv, hu, rfl, rfl, rfl⟩

/-- **Full settlement of an account that holds a position keeps the whole canonical invariant**
    (Kani harness 138, `proof_touch_account_full_preserves_inv`, kani.rs:7327, and the settlement
    half of harness 83 with a position): funding, mark-to-oracle, warmup restart, maintenance fee,
    loss settlement or profit conversion and the fee-debt sweep keep `c_tot + insurance ≤ vault`,
    the exact aggregates, the free list, the cursors and every account's per-account invariant, for
    every state, position, slot and oracle price; the vault does not move.
    `ef` and `em` are the states after the funding step and after the mark step.
    Hypotheses: `hinv` — `canonical_inv` before (assumed by the harness); `hmin`, `hw` —
    `RiskEngine.WF` (the account's PnL an `i128`); `hr`, `hrf`, `hrm` — no saturation of the
    positive-PnL aggregate (`PnlPosRoom`) at the three states whose PnL the settlement writes
    (before funding, before mark, before the profit conversion); `hokf`, `hokm` — PA1/PA2 for the
    PnL after funding and after mark (it covers the reserve and is not `i128::MIN`). In the
    harness the reserve is 0, `pnl_pos_tot` starts at 1 000, `|pos| ≤ 200` and the oracle is
    within 10 % of the entry price, so every one of these holds. -/
theorem touch_account_full_canon {M : Nat} {e et ef em : RiskEngine} {i now o : Nat}
    (hinv : CanonInv M e) (hmin : I128_MIN ≤ (acct e i).pnl) (hw : (acct e i).pnl < 2 ^ 127)
    (hf : Local.touch_account M { e with current_slot := now } i = .ok ef)
    (hm : Local.settle_mark_to_oracle M ef i o = .ok em)
    (hr : PnlPosRoom e) (hrf : PnlPosRoom ef) (hrm : PnlPosRoom em)
    (hokf : PnlOk e i (acct ef i).pnl) (hokm : PnlOk e i (acct em i).pnl)
    (h : Local.touch_account_full M e i now o = .ok et) :
    CanonInv M et ∧ is_used M et i = true ∧ et.vault = e.vault := by
  have hs : e.accounts.size = M := hinv.1.2.2.2.1
  have hvt : et.vault = e.vault := touch_account_full_vault h
  unfold Local.touch_account_full at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, ⟨e5, p5⟩, h5, e6, h6, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  have he1 : e1 = { e with current_slot := now } := (Except.ok.inj h1).symm
  rw [he1] at h2
  have he2 : e2 = ef := by rw [hf] at h2; exact (Except.ok.inj h2).symm
  rw [he2] at h3 h4
  have he3 : e3 = em := by rw [hm] at h3; exact (Except.ok.inj h3).symm
  rw [he3] at h4
  -- funding
  have hsz0 : i < ({ e with current_slot := now } : RiskEngine).accounts.size := by
    show i < e.accounts.size
    exact hs ▸ is_used_lt (touch_account_shape hf).1
  obtain ⟨c2, hu2, -, -, -⟩ := touch_account_canon (e := { e with current_slot := now }) hinv hr hf hokf
  obtain ⟨hrsf, hbf⟩ := touch_account_acct hsz0 hf
  obtain ⟨hminf, hwf⟩ := hbf hmin hw
  -- mark
  have hsz2 : i < ef.accounts.size := c2.1.2.2.2.1 ▸ is_used_lt hu2
  have hokm' : PnlOk ef i (acct em i).pnl := by
    unfold PnlOk at *; rw [hrsf]; exact hokm
  obtain ⟨c3, hu3, -, -, -⟩ := settle_mark_canon c2 hrf hm hokm'
  obtain ⟨-, hbm⟩ := settle_mark_acct hsz2 hm
  obtain ⟨hminm, hwm⟩ := hbm hminf hwf
  -- warmup restart
  obtain ⟨c4, hu4, hP4, hp4, -⟩ := restartWarmupIf_canon c3 hu3 hwm h4
  -- maintenance fee
  have hsz4 : i < e4.accounts.size := c4.1.2.2.2.1 ▸ is_used_lt hu4
  have h5' : ∃ dt, e5 = e4 ∨ e5 = (charge_maintenance_fee e4 i now dt).1 := by
    unfold Local.settle_maintenance_fee at h5
    split at h5
    · cases h5
    dsimp only at h5
    split at h5
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h5; exact ⟨0, Or.inl h5.1.symm⟩
    split at h5
    · cases h5
    simp only [Except.ok.injEq] at h5
    rw [FD.maintenanceFeeCharge_eq hsz4] at h5
    exact ⟨_, Or.inr (congrArg Prod.fst h5).symm⟩
  obtain ⟨dt, h5e⟩ := h5'
  dsimp only at h6
  have c5 : CanonInv M e5 ∧ is_used M e5 i = true ∧ (acct e5 i).pnl = (acct e4 i).pnl ∧
      e5.pnl_pos_tot = e4.pnl_pos_tot := by
    rcases h5e with rfl | rfl
    · exact ⟨c4, hu4, rfl, rfl⟩
    · obtain ⟨fu, fp, -⟩ := charge_maintenance_fee_frame e4 i now dt
      exact ⟨FD.charge_maintenance_fee_canon c4 hu4, by rw [is_used_congr fu]; exact hu4,
        (charge_maintenance_fee_keeps e4 i now dt).1, fp⟩
  obtain ⟨c5, hu5, hp5, hP5⟩ := c5
  have hs5 : e5.accounts.size = M := c5.1.2.2.2.1
  have hp5m : (acct e5 i).pnl = (acct em i).pnl := by rw [hp5, hp4]
  have hP5m : e5.pnl_pos_tot = em.pnl_pos_tot := by rw [hP5, hP4]
  have hw5 : (acct e5 i).pnl < 2 ^ 127 := by rw [hp5m]; exact hwm
  -- loss settlement or profit conversion
  have c6 : CanonInv M e6 := by
    by_cases hn : 0 ≤ (acct e5 i).pnl
    · refine Q6.settle_warmup_positive_canon c5 hu5 hs5 ?_ hn hw5 h6
      unfold PnlPosRoom at hrm
      rw [hP5m]; unfold clamp_pos_i128 U128_MAX
      split <;> omega
    · refine Q6.settle_warmup_negative_canon c5 hu5 hs5 ?_ (by rw [hp5m]; exact hminm) (by omega) h6
      unfold PnlPosRoom at hrm; unfold U128_MAX
      rw [hP5m]; omega
  have hu6 : is_used M e6 i = true := by
    rw [is_used_congr (settle_warmup_to_capital_perAccount c5.2.2 hu5 hs5 hw5 h6).2.1]
    exact hu5
  -- fee-debt sweep, then the margin check (which only refuses)
  have hfin : et = Local.pay_fee_debt_from_capital e6 i := by
    split at h
    · split at h
      · cases h
      · simp only [ex_pure_ok] at h; exact h.symm
    · simp only [ex_pure_ok] at h; exact h.symm
  subst hfin
  rw [Q6.local_pay_fee_debt_eq] at hvt ⊢
  exact ⟨⟨pay_fee_debt_from_capital_inv c6.1 hu6, FD.pay_fee_debt_crankBounds c6.2.1,
    pay_fee_debt_from_capital_PAI c6.2.2⟩, by rw [is_used_congr (Q6.pay_fee_debt_used _ _)]; exact hu6,
    hvt⟩

end ColadaEngine.Percolator.FS
