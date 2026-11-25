/-
  `withdraw` (colada.rs:2747) from an account that holds a position keeps Kani's `canonical_inv`
  (harness 83 without its no-position setting). `deposit` (colada.rs:2684) never settles funding or
  mark, and `FD.deposit_canon` already holds for every position.
-/
import ColadaEngine.Percolator.Proofs.SettleInv2

namespace ColadaEngine.Percolator.FS
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3

/-- **A withdrawal from an account that holds a position keeps the whole canonical invariant and
    moves exactly the amount** (harness 83, `proof_withdraw_preserves_inv`, kani.rs:4140, for every
    position, not only the harness's flat account): after the settlement `et`, the account's
    capital and the vault each drop by exactly `amount`.
    `ef` and `em` are the states after the settlement's funding and mark steps.
    Hypotheses: those of `touch_account_full_canon` (`canonical_inv` before; `RiskEngine.WF` for
    the PnL; no saturation of the positive-PnL aggregate at the three PnL writes; PA1 for the PnL
    after mark: it covers the account's reserve). -/
theorem withdraw_canon {M : Nat} {e e' ef em : RiskEngine} {idx amount now o : Nat}
    (hinv : CanonInv M e) (hmin : I128_MIN ≤ (acct e idx).pnl) (hw : (acct e idx).pnl < 2 ^ 127)
    (hf : Local.touch_account M { e with current_slot := now } idx = .ok ef)
    (hm : Local.settle_mark_to_oracle M ef idx o = .ok em)
    (hr : PnlPosRoom e) (hrf : PnlPosRoom ef) (hrm : PnlPosRoom em)
    (hokm : ReserveOk e idx (acct em idx).pnl)
    (h : withdraw M e idx amount now o = .ok e') :
    CanonInv M e' ∧ e'.vault + amount = e.vault ∧
      ∃ et, Local.touch_account_full M { e with current_slot := now } idx now o = .ok et ∧
        (acct e' idx).capital + amount = (acct et idx).capital := by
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
  simp only [ex_bind_ok] at h
  obtain ⟨et, ht, h⟩ := h
  obtain ⟨ct, hut, -⟩ := touch_account_full_canon (e := { e with current_slot := now }) hinv hmin hw
    hf hm hr hrf hrm hokm ht
  obtain ⟨c', hcap, hv, -, -⟩ := withdrawCommit_canon ct hut h
  have hvt : et.vault = e.vault := touch_account_full_vault (e := { e with current_slot := now }) ht
  exact ⟨c', by rw [hv, hvt], et, ht, hcap⟩

/-- **Settling the maintenance fee of an account that holds a position keeps the whole canonical
    invariant** (`settle_maintenance_fee`, colada.rs:1190): the fee accrued since the account's
    last fee slot is charged against its fee credits and any debt is paid from capital into
    insurance; PnL, reserve and position do not move, and the margin check after it only refuses.
    Hypothesis: `hinv` — `canonical_inv` before. -/
theorem settle_maintenance_fee_canon {M : Nat} {e e' : RiskEngine} {i now o fee : Nat}
    (hinv : CanonInv M e) (h : Local.settle_maintenance_fee M e i now o = .ok (e', fee)) :
    CanonInv M e' := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  rename_i hc
  have hu : is_used M e i = true := by
    rw [← local_is_used_eq]; revert hc; cases Local.is_used M e i <;> simp
  have hsz : i < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hinv
  split at h
  · cases h
  simp only [Except.ok.injEq] at h
  rw [FD.maintenanceFeeCharge_eq hsz] at h
  have he' : e' = (charge_maintenance_fee e i now
      (u64_sat_sub now (Local.acc e i).last_fee_slot)).1 := by rw [h]
  rw [he']
  exact FD.charge_maintenance_fee_canon hinv hu

end ColadaEngine.Percolator.FS
