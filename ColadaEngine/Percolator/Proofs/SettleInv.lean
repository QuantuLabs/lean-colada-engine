/-
  Settlement of an account that holds a position keeps Kani's `canonical_inv` (`CanonInv`,
  `Part2Q3.lean`): the funding step `touch_account` (colada.rs:2523) and the mark step
  `settle_mark_to_oracle` (colada.rs:2539) of the trading model (`Utilities.lean`).
-/
import ColadaEngine.Percolator.Kani.FinalFDc

namespace ColadaEngine.Percolator.FS
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3

/-- **No saturation of the positive-PnL aggregate**: `pnl_pos_tot ≤ 2^127`. Every PnL is an
    `i128`, so its positive part is below `2^127`; `set_pnl` (colada.rs:894–898) adds the new
    positive part to `pnl_pos_tot` with `saturating_add` before it subtracts the old one, and from
    an aggregate at most `2^127` that addition stays within `u128::MAX`, so the aggregate stays
    exact. -/
def PnlPosRoom (e : RiskEngine) : Prop := e.pnl_pos_tot ≤ 2 ^ 127

/-- PA1 of `canonical_inv` (`kani.rs:394`) for account `i` of `e` holding PnL `p`: `p` covers the
    account's reserved PnL, `reserved_pnl ≤ max(p, 0)`. -/
def ReserveOk (e : RiskEngine) (i : Nat) (p : Int) : Prop :=
  (acct e i).reserved_pnl ≤ clamp_pos_i128 p

/-- PA1 and PA2 of `canonical_inv` (`kani.rs:388–399`) for account `i` of `e` holding PnL `p`:
    `p` covers the account's reserved PnL and is not `i128::MIN`. -/
def PnlOk (e : RiskEngine) (i : Nat) (p : Int) : Prop :=
  ReserveOk e i p ∧ p ≠ I128_MIN

/-- The two outcomes of a PnL-settling step on account `i`: nothing written, or `set_pnl` with an
    `i128` value. -/
def PnlWrite (e e1 : RiskEngine) (i : Nat) : Prop :=
  e1 = e ∨ ∃ p, InI 128 p ∧ e1 = Local.set_pnl e i p

theorem okOr_chkI {x p : Int} {err : RiskError} (h : Local.okOr (chkI 128 x) err = .ok p) :
    p = x ∧ InI 128 x := by
  unfold chkI at h
  by_cases hx : -(2 ^ (128 - 1) : Int) ≤ x ∧ x < (2 ^ (128 - 1) : Int)
  · rw [if_pos hx] at h
    simp only [Local.okOr, Except.ok.injEq] at h
    exact ⟨h.symm, hx⟩
  · rw [if_neg hx] at h
    simp [Local.okOr] at h

/-- `colada.rs:2486–2517`: the funding payment writes the account's PnL once, with an `i128`
    (the `checked_sub` refuses anything else), or not at all. -/
theorem fundingPayStep_shape {e e1 : RiskEngine} {i : Nat} {dF : Int}
    (h : Local.fundingPayStep e i dF = .ok e1) : PnlWrite e e1 i := by
  unfold Local.fundingPayStep at h
  split at h
  · simp only [ex_bind_ok] at h
    obtain ⟨raw, -, h⟩ := h
    have hfin : ∀ {pay : Int}, Local.okOr (i128_checked_sub (Local.acc e i).pnl pay) .Overflow >>=
        (fun new_pnl => (pure (Local.set_pnl e i new_pnl) : Result RiskEngine)) = .ok e1 →
        PnlWrite e e1 i := by
      intro pay hq
      simp only [ex_bind_ok] at hq
      obtain ⟨p, hp, hq⟩ := hq
      unfold i128_checked_sub at hp
      obtain ⟨rfl, hin⟩ := okOr_chkI hp
      rw [ex_pure_ok] at hq
      exact Or.inr ⟨_, hin, hq.symm⟩
    split at h
    · simp only [ex_bind_ok] at h
      obtain ⟨_, -, _, -, h⟩ := h
      exact hfin (by simp only [ex_bind_ok]; exact h)
    · simp only [ex_bind_ok] at h
      obtain ⟨_, -, h⟩ := h
      exact hfin (by simp only [ex_bind_ok]; exact h)
  · rw [ex_pure_ok] at h; exact Or.inl h.symm

/-- `colada.rs:2523`: a successful `touch_account` is a used slot, a PnL write, and the funding
    snapshot set to the global index. -/
theorem touch_account_shape {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : Local.touch_account M e i = .ok e') :
    is_used M e i = true ∧ ∃ e1, PnlWrite e e1 i ∧
      e' = Local.modAcc e1 i fun a => { a with funding_index := e.funding_index_qpb_e6 } := by
  unfold Local.touch_account at h
  split at h
  · cases h
  rename_i hu
  refine ⟨by rw [← local_is_used_eq]; simpa using hu, ?_⟩
  unfold Local.settle_account_funding at h
  simp only [ex_bind_ok] at h
  obtain ⟨_, _, e1, h1, h⟩ := h
  rw [ex_pure_ok] at h
  exact ⟨e1, fundingPayStep_shape h1, h.symm⟩

/-- `colada.rs:2539`: a successful `settle_mark_to_oracle` is a used slot, a PnL write, and the
    entry price set to the oracle price. -/
theorem settle_mark_shape {M : Nat} {e e' : RiskEngine} {i o : Nat}
    (h : Local.settle_mark_to_oracle M e i o = .ok e') :
    is_used M e i = true ∧ ∃ e1, PnlWrite e e1 i ∧
      e' = Local.modAcc e1 i fun a => { a with entry_price := o } := by
  unfold Local.settle_mark_to_oracle at h
  split at h
  · cases h
  rename_i hu
  have hu' : Local.is_used M e i = true := by
    revert hu; cases Local.is_used M e i <;> simp
  refine ⟨by rw [← local_is_used_eq]; exact hu', ?_⟩
  split at h
  · simp only [Except.ok.injEq] at h
    exact ⟨e, Or.inl rfl, h.symm⟩
  · simp only [ex_bind_ok] at h
    obtain ⟨_, _, p, hp, h⟩ := h
    unfold i128_checked_add at hp
    obtain ⟨rfl, hin⟩ := okOr_chkI hp
    rw [ex_pure_ok] at h
    exact ⟨_, Or.inr ⟨_, hin, rfl⟩, h.symm⟩

/-- A PnL write moves nothing but account `i`'s PnL and `pnl_pos_tot`. -/
theorem pnlWrite_frame {e e1 : RiskEngine} {i : Nat} (hsz : i < e.accounts.size)
    (hw : PnlWrite e e1 i) :
    e1.used = e.used ∧ e1.accounts.size = e.accounts.size ∧ e1.vault = e.vault ∧
      e1.c_tot = e.c_tot ∧ e1.insurance_fund = e.insurance_fund ∧
      e1.funding_index_qpb_e6 = e.funding_index_qpb_e6 ∧ e1.current_slot = e.current_slot ∧
      e1.params = e.params ∧
      (acct e1 i).capital = (acct e i).capital ∧
      (acct e1 i).reserved_pnl = (acct e i).reserved_pnl ∧
      (acct e1 i).position_size = (acct e i).position_size ∧
      (acct e1 i).warmup_slope_per_step = (acct e i).warmup_slope_per_step ∧
      (acct e1 i).warmup_started_at_slot = (acct e i).warmup_started_at_slot ∧
      (acct e1 i).fee_credits = (acct e i).fee_credits ∧
      (acct e1 i).last_fee_slot = (acct e i).last_fee_slot ∧
      (acct e1 i).entry_price = (acct e i).entry_price ∧ (acct e1 i).kind = (acct e i).kind ∧
      InI 128 ((acct e1 i).pnl) ∨ e1 = e := by
  rcases hw with rfl | ⟨p, hp, rfl⟩
  · exact Or.inr rfl
  · left
    rw [Q6.local_set_pnl_eq]
    have ha : acct (Percolator.set_pnl e i p) i = { acct e i with pnl := p } := by
      unfold Percolator.set_pnl; dsimp only; rw [acct_setAcct_same (by exact hsz)]; rfl
    rw [ha]
    exact ⟨rfl, Array.size_setIfInBounds, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, hp⟩

/-- Writing one used account's PnL keeps the whole canonical invariant when the aggregate has
    room (`PnlPosRoom`) and the written value satisfies PA1/PA2 (`PnlOk`). -/
theorem pnlWrite_canon {M : Nat} {e e1 : RiskEngine} {i : Nat} (hinv : CanonInv M e)
    (hu : is_used M e i = true) (hroom : PnlPosRoom e) (hw : PnlWrite e e1 i)
    (hok : PnlOk e i (acct e1 i).pnl) : CanonInv M e1 := by
  rcases hw with rfl | ⟨p, hp, rfl⟩
  · exact hinv
  · have hsz : i < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
    rw [Q6.local_set_pnl_eq] at hok ⊢
    have hpe : (acct (Percolator.set_pnl e i p) i).pnl = p := by
      unfold Percolator.set_pnl; dsimp only; rw [acct_setAcct_same (by exact hsz)]
    rw [hpe] at hok
    refine ⟨set_pnl_inv hinv.1 hu ?_, hinv.2.1, set_pnl_PAI hinv.2.2 hok.1 hok.2⟩
    have h127 : p < 2 ^ 127 := hp.2
    unfold PnlPosRoom at hroom
    unfold clamp_pos_i128 U128_MAX
    split <;> omega

/-- Rewriting fields of a used account other than capital, PnL, position, kind, reserve and
    warmup slope keeps the whole canonical invariant. -/
theorem modAcc_inert_canon {M : Nat} {e : RiskEngine} {i : Nat} {f : Account → Account}
    (hinv : CanonInv M e) (hu : is_used M e i = true)
    (hf : ∀ a, (f a).capital = a.capital ∧ (f a).pnl = a.pnl ∧
      (f a).position_size = a.position_size ∧ (f a).kind = a.kind ∧
      (f a).reserved_pnl = a.reserved_pnl ∧
      (f a).warmup_slope_per_step = a.warmup_slope_per_step) :
    CanonInv M (Local.modAcc e i f) := by
  rw [Q6.local_modAcc_eq]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf (acct e i)
  exact FD.canon_setAcct_inert hinv hu h1 h2 h3 h4 h5 h6

theorem acct_modAcc_self {e : RiskEngine} {i : Nat} {f : Account → Account}
    (hsz : i < e.accounts.size) : acct (Local.modAcc e i f) i = f (acct e i) := by
  rw [Q6.local_modAcc_eq]; exact acct_setAcct_same hsz

/-- **Funding settlement of an account with a position keeps the whole canonical invariant**
    (Kani harness 137, `proof_touch_account_preserves_inv`, kani.rs:7267, for every state and
    value): `c_tot + insurance ≤ vault`, the exact aggregates, the free list, the cursors and every
    account's per-account invariant, while the vault, `c_tot` and the insurance fund do not move.
    Hypotheses: `hinv` — `canonical_inv` before (assumed by the harness); `hroom` — no saturation
    of the positive-PnL aggregate (`PnlPosRoom`, the harness's state has `pnl_pos_tot = 0`);
    `hok` — PA1/PA2 for the settled PnL: it covers the account's reserve and is not `i128::MIN`
    (the harness's account has no reserve and a PnL of at most `500 · 10^5 / 10^6` in size;
    `touch_account_canon_iff` shows the invariant after the call is exactly this condition). -/
theorem touch_account_canon {M : Nat} {e e' : RiskEngine} {i : Nat} (hinv : CanonInv M e)
    (hroom : PnlPosRoom e) (h : Local.touch_account M e i = .ok e')
    (hok : PnlOk e i (acct e' i).pnl) :
    CanonInv M e' ∧ is_used M e' i = true ∧ e'.vault = e.vault ∧ e'.c_tot = e.c_tot ∧
      e'.insurance_fund = e.insurance_fund := by
  obtain ⟨hu, e1, hw, rfl⟩ := touch_account_shape h
  have hsz : i < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  have hfr := pnlWrite_frame hsz hw
  have hsz1 : i < e1.accounts.size := by
    rcases hfr with h' | rfl
    · rw [h'.2.1]; exact hsz
    · exact hsz
  have hu1 : is_used M e1 i = true := by
    rcases hfr with h' | rfl
    · rw [is_used_congr h'.1]; exact hu
    · exact hu
  have hp1 := acct_modAcc_self (f := fun a => { a with funding_index := e.funding_index_qpb_e6 })
    hsz1
  rw [hp1] at hok
  have c1 := pnlWrite_canon hinv hu hroom hw hok
  refine ⟨modAcc_inert_canon c1 hu1 (fun a => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩), hu1, ?_, ?_, ?_⟩
  · rcases hfr with h' | rfl
    · exact h'.2.2.1
    · rfl
  · rcases hfr with h' | rfl
    · exact h'.2.2.2.1
    · rfl
  · rcases hfr with h' | rfl
    · exact h'.2.2.2.2.1
    · rfl

/-- **The funding step keeps `canonical_inv` exactly when the settled PnL satisfies PA1/PA2**:
    every other part of the invariant (aggregates, conservation, free list, cursors, every other
    account) is kept unconditionally under `PnlPosRoom`. -/
theorem touch_account_canon_iff {M : Nat} {e e' : RiskEngine} {i : Nat} (hinv : CanonInv M e)
    (hroom : PnlPosRoom e) (h : Local.touch_account M e i = .ok e') :
    CanonInv M e' ↔ PnlOk e i (acct e' i).pnl := by
  refine ⟨fun hc => ?_, fun hok => (touch_account_canon hinv hroom h hok).1⟩
  obtain ⟨hu, e1, hw, rfl⟩ := touch_account_shape h
  have hsz : i < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  have hfr := pnlWrite_frame hsz hw
  have hsz1 : i < e1.accounts.size := by
    rcases hfr with h' | rfl
    · rw [h'.2.1]; exact hsz
    · exact hsz
  have hu' : is_used M (Local.modAcc e1 i fun a => { a with funding_index := e.funding_index_qpb_e6 }) i = true := by
    show is_used M e1 i = true
    rcases hfr with h' | rfl
    · rw [is_used_congr h'.1]; exact hu
    · exact hu
  have hpa := hc.2.2 i hu'
  rw [acct_modAcc_self hsz1] at hpa ⊢
  have hr : (acct e1 i).reserved_pnl = (acct e i).reserved_pnl := by
    rcases hfr with h' | rfl
    · exact h'.2.2.2.2.2.2.2.2.2.1
    · rfl
  exact ⟨by show (acct e i).reserved_pnl ≤ _; rw [← hr]; exact hpa.1, hpa.2.1⟩

/-- **Mark settlement of an account with a position keeps the whole canonical invariant**
    (Kani harness 136, `proof_settle_mark_to_oracle_preserves_inv`, kani.rs:7202, for every state,
    position and oracle price): the mark PnL is realised into PnL through `set_pnl`, the entry
    price moves to the oracle, and the vault, `c_tot` and the insurance fund do not move.
    Hypotheses: as `touch_account_canon` (`hroom` no saturation; `hok` PA1/PA2 for the realised
    PnL — the harness's account has no reserve and PnL `|pos| · |Δprice| / 10^6 ≤ 1 500`). -/
theorem settle_mark_canon {M : Nat} {e e' : RiskEngine} {i o : Nat} (hinv : CanonInv M e)
    (hroom : PnlPosRoom e) (h : Local.settle_mark_to_oracle M e i o = .ok e')
    (hok : PnlOk e i (acct e' i).pnl) :
    CanonInv M e' ∧ is_used M e' i = true ∧ e'.vault = e.vault ∧ e'.c_tot = e.c_tot ∧
      e'.insurance_fund = e.insurance_fund := by
  obtain ⟨hu, e1, hw, rfl⟩ := settle_mark_shape h
  have hsz : i < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  have hfr := pnlWrite_frame hsz hw
  have hsz1 : i < e1.accounts.size := by
    rcases hfr with h' | rfl
    · rw [h'.2.1]; exact hsz
    · exact hsz
  have hu1 : is_used M e1 i = true := by
    rcases hfr with h' | rfl
    · rw [is_used_congr h'.1]; exact hu
    · exact hu
  have hp1 := acct_modAcc_self (f := fun a => { a with entry_price := o }) hsz1
  rw [hp1] at hok
  have c1 := pnlWrite_canon hinv hu hroom hw hok
  refine ⟨modAcc_inert_canon c1 hu1 (fun a => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩), hu1, ?_, ?_, ?_⟩
  · rcases hfr with h' | rfl
    · exact h'.2.2.1
    · rfl
  · rcases hfr with h' | rfl
    · exact h'.2.2.2.1
    · rfl
  · rcases hfr with h' | rfl
    · exact h'.2.2.2.2.1
    · rfl

end ColadaEngine.Percolator.FS
