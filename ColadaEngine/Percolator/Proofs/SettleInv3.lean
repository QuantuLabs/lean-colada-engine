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
    the PnL; no saturation of the positive-PnL aggregate at the three PnL writes; PA1/PA2 for the
    PnL after funding and after mark). -/
theorem withdraw_canon {M : Nat} {e e' ef em : RiskEngine} {idx amount now o : Nat}
    (hinv : CanonInv M e) (hmin : I128_MIN ≤ (acct e idx).pnl) (hw : (acct e idx).pnl < 2 ^ 127)
    (hf : Local.touch_account M { e with current_slot := now } idx = .ok ef)
    (hm : Local.settle_mark_to_oracle M ef idx o = .ok em)
    (hr : PnlPosRoom e) (hrf : PnlPosRoom ef) (hrm : PnlPosRoom em)
    (hokf : PnlOk e idx (acct ef idx).pnl) (hokm : PnlOk e idx (acct em idx).pnl)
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
    hf hm hr hrf hrm hokf hokm ht
  obtain ⟨c', hcap, hv, -, -⟩ := withdrawCommit_canon ct hut h
  have hvt : et.vault = e.vault := touch_account_full_vault (e := { e with current_slot := now }) ht
  exact ⟨c', by rw [hv, hvt], et, ht, hcap⟩

end ColadaEngine.Percolator.FS
