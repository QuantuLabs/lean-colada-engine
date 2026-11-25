/-
  `percolator/tests/kani.rs` harness 82 (`proof_deposit_preserves_inv`, kani.rs:4103), its
  `canonical_inv` assertion, over `deposit` (`Vault.lean`, colada.rs:2684): Q3's `CanonInv`
  holds after every successful deposit.
-/
import ColadaEngine.Percolator.Kani.Part2Q6e
import ColadaEngine.Percolator.Proofs.Trading
import ColadaEngine.Percolator.Proofs.Copies

namespace ColadaEngine.Percolator.FD
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3

/-- `colada.rs:2701–2725`: the deposit's fee step only rewrites the fee fields (`last_fee_slot`,
    `fee_credits`); capital, PnL, position, kind, reserved PnL and warmup slope are untouched, and
    the deposit is split exactly into the part paid as fee and the part left for capital. -/
theorem depositFeeCore_frame {fps amount now : Nat} {a a' : Account} {rem pay : Nat}
    (h : depositFeeCore fps a amount now = (a', rem, pay)) :
    a'.capital = a.capital ∧ a'.pnl = a.pnl ∧ a'.position_size = a.position_size ∧
    a'.kind = a.kind ∧ a'.reserved_pnl = a.reserved_pnl ∧
    a'.warmup_slope_per_step = a.warmup_slope_per_step ∧ rem + pay = amount := by
  unfold depositFeeCore at h; dsimp only at h
  split at h <;> split at h <;> (simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h) <;>
    simp <;> omega

/-- The state `deposit` hands to `settle_warmup_to_capital` (colada.rs:2684–2736: fee step, fee
    paid into insurance, whole amount into the vault, the rest into capital) still satisfies the
    whole canonical invariant: the vault grows by `amount`, insurance by the fee paid and `c_tot`
    by the remainder, so `c_tot + insurance ≤ vault` survives with the aggregates exact.
    Hypotheses: `hinv` — `canonical_inv` before (assumed by the harness); `hu` — the slot is used
    (`deposit` refuses otherwise, colada.rs:2689); `hin` — the inflow overflow gate passed
    (`check_inflow`, colada.rs:2691, checked by `deposit` itself); `hd` — the fee step's result. -/
theorem deposit_preSettle_canon {M : Nat} {e : RiskEngine} {idx amount now : Nat} {a : Account}
    {rem pay : Nat} (hinv : CanonInv M e) (hu : is_used M e idx = true)
    (hin : check_inflow e amount amount amount (acct e idx).capital = .ok ())
    (hd : depositFeeCore e.params.maintenance_fee_per_slot (acct e idx) amount now = (a, rem, pay)) :
    CanonInv M (set_capital
      { Local.creditInsurance (setAcct { e with current_slot := now } idx a) pay with
        vault := add_u128 e.vault amount } idx ((acct e idx).capital + rem)) := by
  obtain ⟨⟨ha, hc, hf, hs, hus, hnf, hvm⟩, hcb, hpa⟩ := hinv
  obtain ⟨hac, hap, hapos, hak, har, haw, hsum⟩ := depositFeeCore_frame hd
  obtain ⟨hb1, hb2, -, hb4, hb5⟩ := check_inflow_ok hin
  have hsz : idx < e.accounts.size := hs ▸ is_used_lt hu
  have hcap := cap_le_c_tot ha hu
  have hcons : e.c_tot + e.insurance_fund.balance ≤ e.vault := hc
  -- the fee-field rewrite
  have h1 : SlabInv M (setAcct { e with current_slot := now } idx a) :=
    setAcct_inert_inv (e := { e with current_slot := now })
      ⟨ha, hc, hf, hs, hus, hnf, hvm⟩ hu hac hap hapos hak
  have p1 : PerAccountInv M (setAcct { e with current_slot := now } idx a) :=
    PAI_setAcct (e := { e with current_slot := now }) hpa fun hu' => by
      have := hpa idx hu'
      unfold PerAcct at *
      rw [har, hap, hapos, haw]; exact this
  -- the money step: vault + amount, insurance + pay
  generalize hS : { Local.creditInsurance (setAcct { e with current_slot := now } idx a) pay with
      vault := add_u128 e.vault amount } = S
  obtain ⟨a1, c1, f1, s1, us1, nf1, vm1⟩ := h1
  have hSa : AggregatesExact M S := by rw [← hS]; exact a1
  have hSu : is_used M S idx = true := by rw [← hS]; exact hu
  have hSsz : idx < S.accounts.size := by rw [← hS]; show idx < (setAcct _ idx a).accounts.size; rw [setAcct_size]; exact hsz
  have hSc : S.c_tot = e.c_tot := by rw [← hS]; rfl
  have hSv : S.vault = e.vault + amount := by
    rw [← hS]; show add_u128 e.vault amount = _; unfold add_u128; exact u128_sat_add_eq hb1
  have hSi : S.insurance_fund.balance = e.insurance_fund.balance + pay := by
    rw [← hS]; show u128_sat_add e.insurance_fund.balance pay = _; exact u128_sat_add_eq (by omega)
  have hScap : (acct S idx).capital = (acct e idx).capital := by
    rw [← hS]; show (acct (setAcct _ idx a) idx).capital = _
    rw [acct_setAcct_same (by exact hsz)]; exact hac
  have hct : S.c_tot ≤ U128_MAX := by rw [hSc]; omega
  have hagg := set_capital_aggregates (new := (acct e idx).capital + rem) hSsz hSu hSa hct
    (fun _ => by rw [hSc, hScap]; omega)
  have hctot : (set_capital S idx ((acct e idx).capital + rem)).c_tot = e.c_tot + rem := by
    show (if (acct e idx).capital + rem ≥ (acct S idx).capital
      then u128_sat_add S.c_tot ((acct e idx).capital + rem - (acct S idx).capital)
      else u128_sat_sub S.c_tot ((acct S idx).capital - ((acct e idx).capital + rem))) = _
    rw [hScap, hSc, if_pos (by omega), u128_sat_add_eq (by omega)]; omega
  refine ⟨⟨hagg, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold Conservation
    show (set_capital S idx _).c_tot + S.insurance_fund.balance ≤ S.vault
    rw [hctot, hSi, hSv]; omega
  · rw [← hS]; obtain ⟨l, q1, q2, q3, q4⟩ := f1; exact ⟨l, q1, q2, q3, q4⟩
  · show (setAcct _ idx _).accounts.size = M; rw [setAcct_size]
    rw [← hS]; exact s1
  · rw [← hS]; exact us1
  · rw [← hS]; exact nf1
  · show S.vault ≤ U128_MAX; rw [hSv]; exact hb1
  · rw [← hS]; exact hcb
  · exact set_capital_PAI (by rw [← hS]; exact p1)

theorem pay_fee_debt_crankBounds {M : Nat} {e : RiskEngine} {i : Nat} (h : CrankBounds M e) :
    CrankBounds M (Percolator.pay_fee_debt_from_capital e i) := by
  unfold Percolator.pay_fee_debt_from_capital; dsimp only
  split
  · split
    · exact h
    · exact h
  · exact h

/-- **A deposit keeps the whole canonical invariant** (harness 82, its `canonical_inv`
    assertion), for every state, account, amount, slot and `MAX_ACCOUNTS` — not only Kani's fresh
    engine with vault 10 000 and amount < 100 000: whatever maintenance-fee debt the deposit pays
    first and whatever loss or matured profit it then settles, `c_tot + insurance ≤ vault` holds
    with exact aggregates, the free list and cursors are untouched, and every account keeps its
    per-account invariant.
    Hypotheses: `hinv` — `canonical_inv` before (the harness asserts it on its fresh engine);
    `hP`, `hmin`, `hw` — `RiskEngine.WF` (`pnl_pos_tot` a `u128`, the account's PnL an `i128`);
    `hpp` — headroom for the saturating add in `set_pnl` when profit is converted
    (`pnl_pos_tot + max(pnl, 0) ≤ u128::MAX`, colada.rs:894; the same hypothesis as harness 87,
    `Q6.settle_warmup_positive_canon`). -/
theorem deposit_canon {M : Nat} {e e' : RiskEngine} {idx amount now : Nat}
    (hinv : CanonInv M e) (hP : e.pnl_pos_tot ≤ U128_MAX)
    (hpp : e.pnl_pos_tot + clamp_pos_i128 (acct e idx).pnl ≤ U128_MAX)
    (hmin : I128_MIN ≤ (acct e idx).pnl) (hw : (acct e idx).pnl < 2 ^ 127)
    (h : deposit M e idx amount now = .ok e') : CanonInv M e' := by
  unfold deposit at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  split at h
  · simp [ex_throw_bind_ok] at h
  rename_i hnu
  have hu' : Local.is_used M { e with current_slot := now } idx = true := by simpa using hnu
  have hu : is_used M e idx = true := by rw [← local_is_used_eq]; exact hu'
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨u, hin, e2, hw2, rfl⟩ := h
  generalize hd : depositFeeCore _ _ amount now = d at *
  obtain ⟨a, rem, pay⟩ := d
  dsimp only at hin hw2
  rw [acc_eq_acct] at hin hd
  have hsz : idx < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  have hb5 := (check_inflow_ok hin).2.2.2.2
  have hsum := (depositFeeCore_frame hd).2.2.2.2.2.2
  have hac := (depositFeeCore_frame hd).1
  have hE := deposit_preSettle_canon hinv hu hin hd (now := now)
  rw [local_set_capital_eq, local_setAcc_eq_setAcct, acc_eq_acct] at hw2
  have hcapS : add_u128 (acct { Local.creditInsurance (setAcct { e with current_slot := now } idx a) pay with
      vault := add_u128 e.vault amount } idx).capital rem = (acct e idx).capital + rem := by
    show add_u128 (acct (setAcct _ idx a) idx).capital rem = _
    rw [acct_setAcct_same (by exact hsz), hac]; unfold add_u128; exact u128_sat_add_eq (by omega)
  have hw3 : settle_warmup_to_capital M (set_capital { Local.creditInsurance (setAcct { e with current_slot := now } idx a) pay with
      vault := add_u128 e.vault amount } idx ((acct e idx).capital + rem)) idx = .ok e2 := by
    rw [← hcapS]; exact hw2
  clear hw2
  generalize hEe : set_capital _ idx _ = E at hE hw3
  have hEu : is_used M E idx = true := by rw [← hEe]; exact hu
  have hEs : E.accounts.size = M := hE.1.2.2.2.1
  have hEp : (acct E idx).pnl = (acct e idx).pnl := by
    rw [← hEe, acct_set_capital _ _ _ (by show idx < (setAcct _ idx a).accounts.size; rw [setAcct_size]; exact hsz)]
    show (acct (setAcct _ idx a) idx).pnl = _
    rw [acct_setAcct_same (by exact hsz)]; exact (depositFeeCore_frame hd).2.1
  have hEP : E.pnl_pos_tot = e.pnl_pos_tot := by rw [← hEe]; rfl
  have h2 : CanonInv M e2 := by
    by_cases hn : 0 ≤ (acct e idx).pnl
    · exact Q6.settle_warmup_positive_canon hE hEu hEs (by rw [hEP, hEp]; exact hpp)
        (by rw [hEp]; exact hn) (by rw [hEp]; exact hw) hw3
    · exact Q6.settle_warmup_negative_canon hE hEu hEs (by rw [hEP]; exact hP)
        (by rw [hEp]; exact hmin) (by rw [hEp]; omega) hw3
  have hu2 : is_used M e2 idx = true := by
    rw [is_used_congr (settle_warmup_to_capital_perAccount hE.2.2 hEu hEs (by rw [hEp]; exact hw) hw3).2.1]
    exact hEu
  rw [Q6.local_pay_fee_debt_eq]
  exact ⟨pay_fee_debt_from_capital_inv h2.1 hu2, pay_fee_debt_crankBounds h2.2.1,
    pay_fee_debt_from_capital_PAI h2.2.2⟩

end ColadaEngine.Percolator.FD
