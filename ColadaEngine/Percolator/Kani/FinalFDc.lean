/-
  `percolator/tests/kani.rs` harness 83 (`proof_withdraw_preserves_inv`, kani.rs:4140): the full
  settlement `touch_account_full` (`Trading.lean`, colada.rs:2604) of an account with no position
  keeps Q3's `CanonInv`, and so does the whole `withdraw` (`Vault.lean`, colada.rs:2747).
-/
import ColadaEngine.Percolator.Kani.FinalFD
import ColadaEngine.Percolator.Kani.Part3R2c
import ColadaEngine.Percolator.Kani.FinalFDb

namespace ColadaEngine.Percolator.FD
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3

theorem setAcct_setAcct_same (e : RiskEngine) (i : Nat) (a b : Account) :
    setAcct (setAcct e i a) i b = setAcct e i b := by
  simp [setAcct, Array.setIfInBounds_setIfInBounds]

/-- `colada.rs:1205–1240`: the settlement's maintenance-fee charge (`Trading.lean`) is the
    fee charge of `Fees.lean` on every slot inside the slab. -/
theorem maintenanceFeeCharge_eq {e : RiskEngine} {i now dt : Nat} (hi : i < e.accounts.size) :
    Local.maintenanceFeeCharge e i now dt = charge_maintenance_fee e i now dt := by
  unfold Local.maintenanceFeeCharge charge_maintenance_fee
  simp only [Q6.local_modAcc_eq, acc_eq_acct, local_set_capital_eq, Local.creditInsurance,
    acct_setAcct_same hi, setAcct_setAcct_same]

/-- Rewriting a used account without touching any value field (capital, PnL, position, kind,
    reserved PnL, warmup slope) keeps the whole canonical invariant. -/
theorem canon_setAcct_inert {M : Nat} {e : RiskEngine} {idx : Nat} {a : Account}
    (hinv : CanonInv M e) (hu : is_used M e idx = true) (hc : a.capital = (acct e idx).capital)
    (hp : a.pnl = (acct e idx).pnl) (hpos : a.position_size = (acct e idx).position_size)
    (hk : a.kind = (acct e idx).kind) (hr : a.reserved_pnl = (acct e idx).reserved_pnl)
    (hw : a.warmup_slope_per_step = (acct e idx).warmup_slope_per_step) :
    CanonInv M (setAcct e idx a) :=
  ⟨setAcct_inert_inv hinv.1 hu hc hp hpos hk, hinv.2.1,
    PAI_setAcct hinv.2.2 fun hu' => by
      have := hinv.2.2 idx hu'
      unfold PerAcct at *
      rw [hr, hp, hpos, hw]; exact this⟩

/-- The maintenance-fee charge keeps the whole canonical invariant. -/
theorem charge_maintenance_fee_canon {M : Nat} {e : RiskEngine} {idx now dt : Nat}
    (hinv : CanonInv M e) (hu : is_used M e idx = true) :
    CanonInv M (charge_maintenance_fee e idx now dt).1 := by
  refine ⟨charge_maintenance_fee_inv hinv.1 hu, ?_, charge_maintenance_fee_PAI hinv.2.2⟩
  unfold charge_maintenance_fee; dsimp only
  split
  · exact hinv.2.1
  · exact hinv.2.1

/-- The maintenance-fee charge never raises the account's capital (it only pays fee debt out of
    it). -/
theorem charge_maintenance_fee_capital_le {e : RiskEngine} {idx now dt : Nat}
    (hi : idx < e.accounts.size) :
    (acct (charge_maintenance_fee e idx now dt).1 idx).capital ≤ (acct e idx).capital := by
  unfold charge_maintenance_fee; dsimp only
  split
  · simp [set_capital, setAcct, acct, Array.getD_eq_getD_getElem?, hi]
    exact u128_sat_sub_le _ _
  · simp [setAcct, acct, Array.getD_eq_getD_getElem?, hi]

/-- `colada.rs:2479–2481`: funding settlement succeeds only if the funding-index difference fits
    `i128` (`checked_sub`, refused with `Overflow` otherwise). -/
theorem touch_account_ok_funding_fits {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : Local.touch_account M e i = .ok e') :
    InI 128 (e.funding_index_qpb_e6 - (Local.acc e i).funding_index) := by
  unfold Local.touch_account Local.settle_account_funding at h
  split at h
  · cases h
  by_cases hf : InI 128 (e.funding_index_qpb_e6 - (Local.acc e i).funding_index)
  · exact hf
  · unfold InI at hf
    unfold i128_checked_sub chkI at h
    dsimp only at h
    rw [if_neg hf] at h
    simp [Local.okOr, bind, Except.bind] at h

/-- **Full settlement of an account with no position keeps the whole canonical invariant**
    (the settlement half of harness 83): funding, mark, maintenance fee, loss settlement or profit
    conversion and the fee-debt sweep never break `c_tot + insurance ≤ vault`, the exact
    aggregates, the free list, the cursors or any account's per-account invariant, for every state
    and value; the slot stays used; and an account without profit never ends with more capital
    than it started with.
    Hypotheses: `hinv` — `canonical_inv` before (assumed by the harness); `hu` — the slot is used
    (`withdraw` checks it, colada.rs:2770); `hpos` — the account has no position (the harness's
    account; with a position the mark and funding steps move PnL, which this theorem does not
    cover); `hP`, `hmin`, `hw` — `RiskEngine.WF`; `hpp` — the headroom of harness 87
    (`pnl_pos_tot + max(pnl, 0) ≤ u128::MAX`, colada.rs:894), used only when profit is converted. -/
theorem touch_account_full_flat_canon {M : Nat} {e et : RiskEngine} {i now o : Nat}
    (hinv : CanonInv M e) (hu : is_used M e i = true) (hpos : (acct e i).position_size = 0)
    (hP : e.pnl_pos_tot ≤ U128_MAX)
    (hpp : e.pnl_pos_tot + clamp_pos_i128 (acct e i).pnl ≤ U128_MAX)
    (hmin : I128_MIN ≤ (acct e i).pnl) (hw : (acct e i).pnl < 2 ^ 127)
    (h : Local.touch_account_full M e i now o = .ok et) :
    CanonInv M et ∧ is_used M et i = true ∧
      ((acct e i).pnl ≤ 0 → (acct et i).capital ≤ (acct e i).capital) := by
  have hs : e.accounts.size = M := hinv.1.2.2.2.1
  have hsz : i < e.accounts.size := hs ▸ is_used_lt hu
  unfold Local.touch_account_full at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, ⟨e5, p5⟩, h5, e6, h6, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  -- funding: only the snapshot moves
  have hlu : Local.is_used M { e with current_slot := now } i = true := by
    rw [local_is_used_eq]; exact hu
  rw [Kani.touch_account_flat hlu (by rw [acc_eq_acct]; exact hpos)
    (touch_account_ok_funding_fits h2)] at h2
  simp only [Except.ok.injEq] at h2; subst h2
  rw [Q6.local_modAcc_eq] at h3 h4
  -- mark: only the entry price moves
  generalize hE2 : setAcct { e with current_slot := now } i _ = E2 at h3 h4
  have hE2a : acct E2 i = { acct e i with funding_index := e.funding_index_qpb_e6 } := by
    rw [← hE2]; exact acct_setAcct_same hsz
  have c2 : CanonInv M E2 := by
    rw [← hE2]
    exact canon_setAcct_inert (e := { e with current_slot := now }) hinv hu rfl rfl rfl rfl rfl rfl
  have hu2 : is_used M E2 i = true := by rw [← hE2]; exact hu
  have hsz2 : i < E2.accounts.size := by rw [← hE2, setAcct_size]; exact hsz
  have hlu2 : Local.is_used M E2 i = true := by rw [local_is_used_eq]; exact hu2
  rw [Kani.settle_mark_flat hlu2 (by rw [acc_eq_acct, hE2a]; exact hpos)] at h3
  simp only [Except.ok.injEq] at h3; subst h3
  rw [Q6.local_modAcc_eq] at h4
  generalize hE3 : setAcct E2 i _ = E3 at h4
  have hE3a : acct E3 i = { acct E2 i with entry_price := o } := by
    rw [← hE3]; exact acct_setAcct_same hsz2
  have c3 : CanonInv M E3 := by
    rw [← hE3]; exact canon_setAcct_inert c2 hu2 rfl rfl rfl rfl rfl rfl
  have hu3 : is_used M E3 i = true := by rw [← hE3]; exact hu2
  have hsz3 : i < E3.accounts.size := by rw [← hE3, setAcct_size]; exact hsz2
  -- warmup restart: PnL did not move, so nothing restarts
  have hg : Local.availGross (Local.acc E3 i) = Local.availGross (Local.acc E2 i) := by
    rw [acc_eq_acct, acc_eq_acct, hE3a]; rfl
  rw [hg] at h4
  unfold Local.restartWarmupIf at h4
  simp only [gt_iff_lt, Nat.lt_irrefl, decide_false, Bool.false_eq_true, ite_false,
    Except.ok.injEq] at h4
  subst h4
  -- maintenance fee
  have hpE3 : (acct E3 i).pnl = (acct e i).pnl := by rw [hE3a, hE2a]
  have hPE3 : E3.pnl_pos_tot = e.pnl_pos_tot := by rw [← hE3, ← hE2]; rfl
  have h5' : ∃ dt, e5 = E3 ∨ e5 = (charge_maintenance_fee E3 i now dt).1 := by
    unfold Local.settle_maintenance_fee at h5
    split at h5
    · cases h5
    dsimp only at h5
    split at h5
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h5; exact ⟨0, Or.inl h5.1.symm⟩
    split at h5
    · cases h5
    simp only [Except.ok.injEq] at h5
    rw [maintenanceFeeCharge_eq hsz3] at h5
    exact ⟨_, Or.inr (congrArg Prod.fst h5).symm⟩
  obtain ⟨dt, h5e⟩ := h5'
  dsimp only at h6
  have hcE3 : (acct E3 i).capital = (acct e i).capital := by rw [hE3a, hE2a]
  have c5 : CanonInv M e5 ∧ is_used M e5 i = true ∧ (acct e5 i).pnl = (acct e i).pnl ∧
      e5.pnl_pos_tot = e.pnl_pos_tot ∧ (acct e5 i).capital ≤ (acct e i).capital := by
    rcases h5e with rfl | rfl
    · exact ⟨c3, hu3, hpE3, hPE3, Nat.le_of_eq hcE3⟩
    · obtain ⟨fu, fp, -⟩ := charge_maintenance_fee_frame E3 i now dt
      refine ⟨charge_maintenance_fee_canon c3 hu3, by rw [is_used_congr fu]; exact hu3, ?_,
        by rw [fp, hPE3], by rw [← hcE3]; exact charge_maintenance_fee_capital_le hsz3⟩
      rw [(charge_maintenance_fee_keeps E3 i now dt).1, hpE3]
  obtain ⟨c5, hu5, hp5, hP5, hc5⟩ := c5
  have hsz5 : i < e5.accounts.size := c5.1.2.2.2.1 ▸ is_used_lt hu5
  have hc6 : (acct e i).pnl ≤ 0 → (acct e6 i).capital ≤ (acct e5 i).capital := by
    intro hn
    by_cases h0 : (acct e i).pnl = 0
    · have hz : (Local.acc e5 i).pnl = 0 := by rw [acc_eq_acct, hp5, h0]
      rw [settle_warmup_to_capital_eq h6, Q6.settleLossCore_of_zero hz, Q6.warmupConvertCore_of_zero hz]
      exact Nat.le_refl _
    · have hneg := (settle_warmup_to_capital_negative hsz5 (by rw [acc_eq_acct, hp5]; exact hmin)
        (by rw [acc_eq_acct, hp5]; omega) h6).2
      rw [acc_eq_acct, acc_eq_acct] at hneg
      rw [hneg]; exact Nat.sub_le _ _
  have hs5 : e5.accounts.size = M := c5.1.2.2.2.1
  -- loss settlement or profit conversion
  have c6 : CanonInv M e6 := by
    by_cases hn : 0 ≤ (acct e i).pnl
    · exact Q6.settle_warmup_positive_canon c5 hu5 hs5 (by rw [hP5, hp5]; exact hpp)
        (by rw [hp5]; exact hn) (by rw [hp5]; exact hw) h6
    · exact Q6.settle_warmup_negative_canon c5 hu5 hs5 (by rw [hP5]; exact hP)
        (by rw [hp5]; exact hmin) (by rw [hp5]; omega) h6
  have hu6 : is_used M e6 i = true := by
    rw [is_used_congr (settle_warmup_to_capital_perAccount c5.2.2 hu5 hs5 (by rw [hp5]; exact hw) h6).2.1]
    exact hu5
  -- fee-debt sweep, then the margin check (which only refuses)
  have hfin : et = Local.pay_fee_debt_from_capital e6 i := by
    split at h
    · split at h
      · cases h
      · simp only [ex_pure_ok] at h; exact h.symm
    · simp only [ex_pure_ok] at h; exact h.symm
  subst hfin
  rw [Q6.local_pay_fee_debt_eq]
  have hsz6 : i < e6.accounts.size := c6.1.2.2.2.1 ▸ is_used_lt hu6
  have hc7 := Q6.pay_fee_debt_capital_le hsz6
  rw [acc_eq_acct, acc_eq_acct, Q6.local_pay_fee_debt_eq] at hc7
  exact ⟨⟨pay_fee_debt_from_capital_inv c6.1 hu6, pay_fee_debt_crankBounds c6.2.1,
    pay_fee_debt_from_capital_PAI c6.2.2⟩, by rw [is_used_congr (Q6.pay_fee_debt_used _ _)]; exact hu6,
    fun hn => Nat.le_trans hc7 (Nat.le_trans (hc6 hn) hc5)⟩

/-- **A withdrawal from an account with no position keeps the whole canonical invariant and
    moves exactly the amount** (harness 83), for every state, capital, amount, slot and price —
    not only Kani's capital 10 000, amount < 5 000, vault 100 000 and price 1e6: after the
    settlement (`et`), the account's capital and the vault each drop by exactly `amount`, so with
    `amount > 0` both strictly decrease (`withdraw_flat_decreases`).
    Hypotheses: those of `touch_account_full_flat_canon` (`canonical_inv` before; no position;
    `RiskEngine.WF`; the profit-conversion headroom of harness 87). -/
theorem withdraw_flat_canon {M : Nat} {e e' : RiskEngine} {idx amount now o : Nat}
    (hinv : CanonInv M e) (hpos : (acct e idx).position_size = 0)
    (hP : e.pnl_pos_tot ≤ U128_MAX)
    (hpp : e.pnl_pos_tot + clamp_pos_i128 (acct e idx).pnl ≤ U128_MAX)
    (hmin : I128_MIN ≤ (acct e idx).pnl) (hw : (acct e idx).pnl < 2 ^ 127)
    (h : withdraw M e idx amount now o = .ok e') :
    CanonInv M e' ∧ e'.vault + amount = e.vault ∧
      ∃ et, Local.touch_account_full M { e with current_slot := now } idx now o = .ok et ∧
        (acct e' idx).capital + amount = (acct et idx).capital ∧
        ((acct e idx).pnl ≤ 0 → (acct et idx).capital ≤ (acct e idx).capital) := by
  unfold withdraw at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · simp [ex_throw_bind_ok] at h
  rename_i hnu
  have hu' : Local.is_used M { e with current_slot := now } idx = true := by simpa using hnu
  have hu : is_used M e idx = true := by rw [← local_is_used_eq]; exact hu'
  simp only [ex_bind_ok] at h
  obtain ⟨et, ht, h⟩ := h
  obtain ⟨ct, hut, hcle⟩ := touch_account_full_flat_canon (e := { e with current_slot := now }) hinv hu
    hpos hP hpp hmin hw ht
  obtain ⟨c', hcap, hv, -, -⟩ := withdrawCommit_canon ct hut h
  have hvt : et.vault = e.vault := touch_account_full_vault (e := { e with current_slot := now }) ht
  exact ⟨c', by rw [hv, hvt], et, ht, hcap, hcle⟩

/-- Harness 83's two `<` assertions, from `withdraw_flat_canon`: a positive withdrawal strictly
    lowers the vault, and the account's capital below what it was before the call. Extra
    hypothesis beyond `withdraw_flat_canon`'s: `hn` — the account has no profit (the harness's PnL
    0; with matured profit the settlement converts it to capital first, and the capital after the
    withdrawal is then only below the settled capital, which `withdraw_flat_canon` states). -/
theorem withdraw_flat_decreases {M : Nat} {e e' : RiskEngine} {idx amount now o : Nat}
    (hinv : CanonInv M e) (hpos : (acct e idx).position_size = 0)
    (hP : e.pnl_pos_tot ≤ U128_MAX)
    (hpp : e.pnl_pos_tot + clamp_pos_i128 (acct e idx).pnl ≤ U128_MAX)
    (hmin : I128_MIN ≤ (acct e idx).pnl) (hw : (acct e idx).pnl < 2 ^ 127)
    (hn : (acct e idx).pnl ≤ 0) (ha : 0 < amount) (h : withdraw M e idx amount now o = .ok e') :
    e'.vault < e.vault ∧ (acct e' idx).capital < (acct e idx).capital := by
  obtain ⟨-, hv, et, -, hc, hle⟩ := withdraw_flat_canon hinv hpos hP hpp hmin hw h
  have := hle hn
  exact ⟨by omega, by omega⟩

end ColadaEngine.Percolator.FD
