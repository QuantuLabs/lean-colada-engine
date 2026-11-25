/-
  Kani harness 92 (`proof_close_account_preserves_inv`, `percolator/tests/kani.rs:4521`), the
  `canonical_inv` half: `close_account` (`Percolator/Fees.lean`) with the real settlement
  `Local.touch_account_full` (`Percolator/Trading.lean`), on the account the harness closes
  (capital, PnL and position all 0). See `docs/scope/fe.md`.
-/
import ColadaEngine.Percolator.Kani.Part2Q7b
import ColadaEngine.Percolator.Kani.Part3R2c
import ColadaEngine.Percolator.Proofs.Copies
import ColadaEngine.Percolator.Kani.Part2Q6d

namespace ColadaEngine.Percolator.Kani.FinalFE

open ColadaEngine.Percolator

theorem sat_add_zero {a : Nat} (h : a ≤ U128_MAX) : u128_sat_add a 0 = a := by
  unfold u128_sat_add satU; unfold U128_MAX at h; split <;> (try split) <;> omega

/-- The state a flat account's settlement walks through: the slab invariant holds, the account
    is used and holds no capital, PnL or position, and nothing outside it moved (other accounts,
    occupancy, parameters, crank cursors). -/
def FlatStep (M i : Nat) (e0 e : RiskEngine) : Prop :=
  SlabInv M e ∧ is_used M e i = true ∧ (acct e i).capital = 0 ∧ (acct e i).pnl = 0 ∧
  (acct e i).position_size = 0 ∧ e.params = e0.params ∧ e.crank_cursor = e0.crank_cursor ∧
  e.gc_cursor = e0.gc_cursor ∧ e.liq_cursor = e0.liq_cursor ∧ e.used = e0.used ∧
  (∀ j, j ≠ i → acct e j = acct e0 j)

section
variable {M i : Nat} {e0 e : RiskEngine}

theorem FlatStep.lt (h : FlatStep M i e0 e) : i < e.accounts.size := by
  rw [h.1.2.2.2.1]; exact is_used_lt h.2.1

theorem FlatStep.setAcct (h : FlatStep M i e0 e) {a : Account} (hc : a.capital = (acct e i).capital)
    (hp : a.pnl = (acct e i).pnl) (hpos : a.position_size = (acct e i).position_size)
    (hk : a.kind = (acct e i).kind) : FlatStep M i e0 (setAcct e i a) := by
  obtain ⟨hinv, hu, hc0, hp0, hpos0, hpar, hcc, hgc, hlc, hus, hoth⟩ := h
  have hsz : i < e.accounts.size := FlatStep.lt ⟨hinv, hu, hc0, hp0, hpos0, hpar, hcc, hgc, hlc, hus, hoth⟩
  have hself := acct_setAcct_self e i a hsz
  refine ⟨setAcct_inert_inv hinv hu hc hp hpos hk, hu, ?_, ?_, ?_, hpar, hcc, hgc, hlc, hus, ?_⟩
  · rw [hself, hc, hc0]
  · rw [hself, hp, hp0]
  · rw [hself, hpos, hpos0]
  · intro j hj; rw [acct_setAcct_ne _ _ _ _ hj]; exact hoth j hj

theorem FlatStep.modAcc (h : FlatStep M i e0 e) {f : Account → Account}
    (hf : ∀ a, (f a).capital = a.capital ∧ (f a).pnl = a.pnl ∧ (f a).position_size = a.position_size ∧
      (f a).kind = a.kind) : FlatStep M i e0 (Local.modAcc e i f) := by
  rw [local_modAcc_eq]
  obtain ⟨h1, h2, h3, h4⟩ := hf (acct e i)
  exact h.setAcct h1 h2 h3 h4

theorem FlatStep.slot (h : FlatStep M i e0 e) (now : Nat) :
    FlatStep M i e0 { e with current_slot := now } := h

theorem FlatStep.setCapital (h : FlatStep M i e0 e) : FlatStep M i e0 (Local.set_capital e i 0) := by
  rw [local_set_capital_copy_eq]
  obtain ⟨hinv, hu, hc0, hp0, hpos0, hpar, hcc, hgc, hlc, hus, hoth⟩ := h
  have hsz : i < e.accounts.size := FlatStep.lt ⟨hinv, hu, hc0, hp0, hpos0, hpar, hcc, hgc, hlc, hus, hoth⟩
  have hinv' := Q6.set_capital_down_inv hinv hu (Nat.zero_le _)
  have hself : acct (set_capital e i 0) i = { acct e i with capital := 0 } := by
    unfold set_capital; dsimp only; exact acct_setAcct_self _ i _ hsz
  refine ⟨hinv', hu, ?_, ?_, ?_, hpar, hcc, hgc, hlc, hus, ?_⟩
  · rw [hself]
  · rw [hself]; exact hp0
  · rw [hself]; exact hpos0
  · intro j hj
    unfold set_capital; dsimp only
    rw [acct_setAcct_ne _ _ _ _ hj]; exact hoth j hj

theorem FlatStep.credit (h : FlatStep M i e0 e) : FlatStep M i e0 (Local.creditInsurance e 0) := by
  obtain ⟨⟨ha, hcons, hf, hs, hus', hnf, hvm⟩, rest⟩ := h
  have hb : u128_sat_add e.insurance_fund.balance 0 = e.insurance_fund.balance := by
    apply sat_add_zero; unfold Conservation at hcons; omega
  refine ⟨⟨ha, ?_, hf, hs, hus', hnf, hvm⟩, rest⟩
  show e.c_tot + u128_sat_add e.insurance_fund.balance 0 ≤ e.vault
  rw [hb]; exact hcons

theorem FlatStep.lacc (h : FlatStep M i e0 e) :
    (Local.acc e i).capital = 0 ∧ (Local.acc e i).pnl = 0 ∧ (Local.acc e i).position_size = 0 ∧
      Local.is_used M e i = true := by
  rw [local_acc_eq_acct, local_is_used_copy_eq]; exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.1⟩

theorem FlatStep.fee (h : FlatStep M i e0 e) (now dt : Nat) :
    FlatStep M i e0 (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge
  dsimp only
  have sA := h.modAcc (f := fun a => { a with last_fee_slot := now, fee_credits := i128_sat_sub a.fee_credits (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) (fun a => ⟨rfl, rfl, rfl, rfl⟩)
  split
  · obtain ⟨hcA, _, _, _⟩ := sA.lacc
    dsimp only
    rw [hcA]
    simp only [Nat.min_zero]
    have h00 : u128_sat_sub 0 0 = 0 := by simp [u128_sat_sub, satU]
    rw [h00]
    exact (sA.setCapital.credit).modAcc (fun a => ⟨rfl, rfl, rfl, rfl⟩)
  · exact sA

/-- Full settlement (`touch_account_full`, `colada.rs:2604`) of an account with no capital, PnL
    or position keeps the slab invariant and the account flat, and touches nothing else. -/
theorem FlatStep.touch_full (h : FlatStep M i e0 e) {now o : Nat} {e' : RiskEngine}
    (ht : Local.touch_account_full M e i now o = .ok e') : FlatStep M i e0 e' := by
  unfold Local.touch_account_full at ht
  simp only [ex_bind_ok] at ht
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, ⟨e5, p5⟩, h5, e6, h6, ht⟩ := ht
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  have s1 := h.slot now
  obtain ⟨_, _, hpos1, hu1⟩ := s1.lacc
  have s2 : FlatStep M i e0 e2 := by
    by_cases hf : InI 128 ({ e with current_slot := now }.funding_index_qpb_e6 -
        (Local.acc { e with current_slot := now } i).funding_index)
    · rw [Kani.touch_account_flat hu1 hpos1 hf] at h2
      cases h2
      exact s1.modAcc (fun a => ⟨rfl, rfl, rfl, rfl⟩)
    · exfalso
      unfold Local.touch_account Local.settle_account_funding at h2
      simp only [hu1, Bool.not_true, Bool.false_eq_true, ite_false] at h2
      unfold i128_checked_sub chkI at h2
      unfold InI at hf
      rw [if_neg hf] at h2
      simp [Local.okOr, bind, Except.bind] at h2
  obtain ⟨_, _, hpos2, hu2⟩ := s2.lacc
  rw [Kani.settle_mark_flat hu2 hpos2] at h3
  cases h3
  have s3 := s2.modAcc (f := fun a => { a with entry_price := o }) (fun a => ⟨rfl, rfl, rfl, rfl⟩)
  obtain ⟨_, _, _, hu3⟩ := s3.lacc
  have s4 : FlatStep M i e0 e4 := by
    unfold Local.restartWarmupIf at h4
    split at h4
    · unfold Local.update_warmup_slope at h4
      simp only [hu3, Bool.not_true, Bool.false_eq_true, ite_false] at h4
      cases h4
      exact s3.modAcc (fun a => ⟨rfl, rfl, rfl, rfl⟩)
    · cases h4; exact s3
  obtain ⟨hc4, _, hpos4, hu4⟩ := s4.lacc
  have s5 : FlatStep M i e0 e5 := by
    unfold Local.settle_maintenance_fee at h5
    split at h5
    · cases h5
    dsimp only at h5
    split at h5
    · cases h5; exact s4
    split at h5
    · cases h5
    simp only [Except.ok.injEq] at h5
    rw [show e5 = (e5, p5).1 from rfl, ← h5]
    exact s4.fee now _
  obtain ⟨_, hp5, _, hu5⟩ := s5.lacc
  rw [Kani.settle_warmup_used_ok hu5] at h6
  cases h6
  have hL : settleLossCore e5 i = e5 := by unfold settleLossCore; simp [hp5]
  have hW : warmupConvertCore e5 i = e5 := by unfold warmupConvertCore; simp [hp5]
  rw [hL, hW] at ht
  obtain ⟨hc6, _, hpos6, _⟩ := s5.lacc
  have hP : Local.pay_fee_debt_from_capital e5 i = e5 := by
    unfold Local.pay_fee_debt_from_capital; simp [hc6]
  rw [hP] at ht
  split at ht
  · exact absurd hpos6 (by assumption)
  · simp only [ex_pure_ok] at ht; subst ht; exact s5

theorem sat_sub_zero {a : Nat} (h : a ≤ U128_MAX) : u128_sat_sub a 0 = a := by
  unfold u128_sat_sub satU; unfold U128_MAX at h; split <;> (try split) <;> omega

/-- Harness 92 (`kani.rs:4521`), the `canonical_inv` assertion, for every engine and every
    `MAX_ACCOUNTS`: closing an account that holds no capital, PnL or position keeps the whole
    invariant — exact aggregates, `vault ≥ c_tot + insurance`, a well-formed free list, the
    crank cursors in range and every remaining account's per-account clause. Nobody else's
    balance moves and no token leaves the vault.
    Hypotheses: `CanonInv` before (`kani::assume(canonical_inv(&engine))`); the closed account
    has capital, PnL and position 0 (the harness writes exactly these three values before the
    call); `MAX_ACCOUNTS ≤ u16::MAX` (slot indices are `u16`, colada.rs:41). -/
theorem close_account_flat_canon {M : Nat} {e e' : RiskEngine} {idx now o cap : Nat}
    (hinv : CanonInv M e) (hM : M ≤ U16_MAX) (hc : (acct e idx).capital = 0)
    (hp : (acct e idx).pnl = 0) (hpos : (acct e idx).position_size = 0)
    (h : close_account M (Local.touch_account_full M) e idx now o = .ok (e', cap)) :
    CanonInv M e' := by
  obtain ⟨hslab, hcb, hpa⟩ := hinv
  unfold close_account at h
  split at h
  · cases h
  rename_i e1 hslot
  unfold set_current_slot_monotonic at hslot
  split at hslot
  · cases hslot
  cases hslot
  split at h
  · cases h
  rename_i hnu
  have hu : is_used M e idx = true := by
    simp only [not_or, Bool.not_eq_true', Bool.not_eq_false] at hnu; exact hnu.2
  have s0 : FlatStep M idx e e := ⟨hslab, hu, hc, hp, hpos, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  split at h
  · cases h
  rename_i e2 htouch
  have s2 := (s0.slot now).touch_full htouch
  split at h
  · cases h
  dsimp only at h
  generalize hE : (if (acct e2 idx).fee_credits < 0 then
      setAcct e2 idx { acct e2 idx with fee_credits := 0 } else e2) = E at h
  have sE : FlatStep M idx e E := by
    rw [← hE]; split
    · exact s2.setAcct rfl rfl rfl rfl
    · exact s2
  obtain ⟨hinvE, huE, hcE, hpE, hposE, hparE, hccE, hgcE, hlcE, husE, hothE⟩ := sE
  simp only [hcE, hpE, gt_iff_lt, Int.lt_irrefl, ite_false, Nat.not_lt_zero] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hvE : u128_sat_sub E.vault 0 = E.vault := sat_sub_zero hinvE.2.2.2.2.2.2
  rw [hvE]
  have sV : FlatStep M idx e { E with vault := E.vault } :=
    ⟨hinvE, huE, hcE, hpE, hposE, hparE, hccE, hgcE, hlcE, husE, hothE⟩
  have sX := sV.setCapital
  rw [local_set_capital_copy_eq] at sX
  generalize set_capital { E with vault := E.vault } idx 0 = X at sX
  obtain ⟨hinvX, huX, hcX, hpX, hposX, hparX, hccX, hgcX, hlcX, husX, hothX⟩ := sX
  have hidx : idx < M := is_used_lt huX
  refine ⟨free_slot_inv hinvX hM huX hcX (by rw [hpX]; rfl) hposX, ?_, ?_⟩
  · obtain ⟨c1, c2, c3, c4⟩ := hcb
    refine ⟨?_, ?_, ?_, ?_⟩
    · show X.params.max_accounts = M; rw [hparX]; exact c1
    · show X.crank_cursor < M; rw [hccX]; exact c2
    · show X.gc_cursor < M; rw [hgcX]; exact c3
    · show X.liq_cursor < M; rw [hlcX]; exact c4
  · intro j hj
    have hU : (free_slot X idx).used = (clear_used X idx).used := rfl
    rw [Percolator.is_used_congr hU, is_used_clear_used M X idx j hidx hinvX.2.2.2.2.1] at hj
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hj
    have ha : acct (free_slot X idx) j = acct (setAcct X idx empty_account) j := rfl
    rw [ha, acct_setAcct_ne _ _ _ _ hj.2, hothX j hj.2]
    exact hpa j (by rw [Percolator.is_used_congr husX.symm]; exact hj.1)

/-- Harness 92 (`kani.rs:4521`), all three assertions of the Ok path: the invariant holds after
    the close, the slot is free, and the used count drops by one (`u16` arithmetic; the slot
    was used, so the count was at least 1). Hypotheses as in `close_account_flat_canon`. -/
theorem close_account_preserves_inv {M : Nat} {e e' : RiskEngine} {idx now o cap : Nat}
    (hinv : CanonInv M e) (hM : M ≤ U16_MAX) (hc : (acct e idx).capital = 0)
    (hp : (acct e idx).pnl = 0) (hpos : (acct e idx).position_size = 0)
    (h : close_account M (Local.touch_account_full M) e idx now o = .ok (e', cap)) :
    CanonInv M e' ∧ is_used M e' idx = false ∧
      e'.num_used_accounts = u16_sat_sub e.num_used_accounts 1 := by
  have hf := Q7b.close_account_frees_slot hinv.1.2.2.2.2.1 h
  exact ⟨close_account_flat_canon hinv hM hc hp hpos h, hf.1, hf.2.2⟩

/-- Harness 92 (`kani.rs:4521`), the non-vacuity assertion `assert_ok!(result)`: closing an
    account with no capital, PnL or position always succeeds — nobody can be prevented from
    closing an empty account. Hypotheses: `CanonInv` before; the account is used (the harness
    created it with `add_user`) and flat (as in `close_account_flat_canon`); the clock does not go
    back (`now = current_slot = 100` in the harness; `colada.rs:1490`); the funding-index
    difference fits `i128` (both indices are 0 in the harness; `checked_sub` at colada.rs:2481). -/
theorem close_account_flat_ok {M : Nat} {e : RiskEngine} {idx now o : Nat}
    (hinv : CanonInv M e) (hu : is_used M e idx = true) (hc : (acct e idx).capital = 0)
    (hp : (acct e idx).pnl = 0) (hpos : (acct e idx).position_size = 0)
    (hs : e.current_slot ≤ now)
    (hf : InI 128 (e.funding_index_qpb_e6 - (acct e idx).funding_index)) :
    ∃ e' cap, close_account M (Local.touch_account_full M) e idx now o = .ok (e', cap) := by
  have s0 : FlatStep M idx e e := ⟨hinv.1, hu, hc, hp, hpos, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  have s1 := s0.slot now
  obtain ⟨_, _, hpos1, hu1⟩ := s1.lacc
  have hf1 : InI 128 ({ e with current_slot := now }.funding_index_qpb_e6 -
      (Local.acc { e with current_slot := now } idx).funding_index) := by
    rw [local_acc_eq_acct]; exact hf
  obtain ⟨et, ht, _⟩ := Kani.touch_account_full_flat (o := o) hu1 (Nat.le_refl now) hpos1 hf1
  obtain ⟨hinvT, _, hcT, hpT, hposT, _⟩ := s1.touch_full ht
  have hidx : ¬ idx ≥ M := by have := is_used_lt hu; omega
  unfold close_account
  have hslot : set_current_slot_monotonic e now = .ok { e with current_slot := now } := by
    unfold set_current_slot_monotonic; rw [if_neg (by omega)]
  rw [hslot]
  dsimp only
  have hu' : is_used M { e with current_slot := now } idx = true := hu
  split
  · rename_i hbad
    exfalso
    rcases hbad with hb | hb
    · exact hidx hb
    · simp [hu'] at hb
  rw [ht]
  try dsimp only
  rw [if_neg (by rw [hposT]; decide)]
  try dsimp only
  generalize hE : (if (acct et idx).fee_credits < 0 then
      setAcct et idx { acct et idx with fee_credits := 0 } else et) = E
  have hEa : (acct E idx).capital = 0 ∧ (acct E idx).pnl = 0 := by
    have hsz : idx < et.accounts.size := by rw [hinvT.2.2.2.1]; exact is_used_lt hu
    rw [← hE]; split
    · rw [acct_setAcct_self _ _ _ hsz]; exact ⟨hcT, hpT⟩
    · exact ⟨hcT, hpT⟩
  simp only [hEa.1, hEa.2, gt_iff_lt, Int.lt_irrefl, ite_false, Nat.not_lt_zero]
  exact ⟨_, _, rfl⟩

end

end ColadaEngine.Percolator.Kani.FinalFE
