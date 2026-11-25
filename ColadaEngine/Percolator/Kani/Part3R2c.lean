/-
  Kani harness 108 (liveness after a loss write-off): an account with no position can always
  withdraw its settled capital, on the trading/vault model (`Percolator/Trading.lean`,
  `Percolator/Vault.lean`, wt/i).
-/
import ColadaEngine.Percolator.Kani.Part3R2b
import ColadaEngine.Percolator.Vault

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator ColadaEngine.Percolator.Local

section
variable {M : Nat} {e : RiskEngine} {i : Nat}

theorem modAcc_used {f : Account → Account} : (modAcc e i f).used = e.used := rfl
theorem set_pnl_used {p : Int} : (set_pnl e i p).used = e.used := rfl
theorem set_capital_used {c : Nat} : (set_capital e i c).used = e.used := rfl

theorem is_used_congr {e e' : RiskEngine} (h : e'.used = e.used) :
    is_used M e' i = is_used M e i := by unfold is_used; rw [h]

/-- Funding settlement of an account with no position cannot fail once the funding-index
    difference fits `i128`; it only refreshes the snapshot. -/
theorem touch_account_flat {e : RiskEngine} (hu : is_used M e i = true)
    (hp : (acc e i).position_size = 0)
    (hf : InI 128 (e.funding_index_qpb_e6 - (acc e i).funding_index)) :
    touch_account M e i =
      .ok (modAcc e i fun a => { a with funding_index := e.funding_index_qpb_e6 }) := by
  unfold touch_account settle_account_funding
  simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false]
  unfold i128_checked_sub chkI
  unfold InI at hf
  rw [if_pos hf]
  simp only [okOr, fundingPayStep, hp, ne_eq, not_true_eq_false, and_false, ite_false]
  rfl

theorem settle_mark_flat {e : RiskEngine} {o : Nat} (hu : is_used M e i = true)
    (hp : (acc e i).position_size = 0) :
    settle_mark_to_oracle M e i o = .ok (modAcc e i fun a => { a with entry_price := o }) := by
  unfold settle_mark_to_oracle
  have hi : ¬ i ≥ M := by have := is_used_lt hu; omega
  simp [hi, hu, hp]

theorem update_warmup_slope_used_ok {e : RiskEngine} (hu : is_used M e i = true) :
    ∃ e', update_warmup_slope M e i = .ok e' ∧ e'.used = e.used := by
  unfold update_warmup_slope
  simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false]
  exact ⟨_, rfl, rfl⟩

theorem restartWarmupIf_used_ok {e : RiskEngine} {b : Bool} (hu : is_used M e i = true) :
    ∃ e', restartWarmupIf M e i b = .ok e' ∧ e'.used = e.used := by
  unfold restartWarmupIf
  split
  · exact update_warmup_slope_used_ok hu
  · exact ⟨_, rfl, rfl⟩

theorem maintenanceFeeCharge_used {now dt : Nat} :
    (maintenanceFeeCharge e i now dt).1.used = e.used := by
  unfold maintenanceFeeCharge; dsimp only
  split <;> rfl

/-- The maintenance fee of an account with no position never refuses: the only refusal
    (`Undercollateralized`, `colada.rs:1214`) needs an open position. -/
theorem settle_maintenance_fee_flat {e : RiskEngine} {now o : Nat} (hu : is_used M e i = true)
    (hp : (acc e i).position_size = 0) :
    ∃ e' paid, settle_maintenance_fee M e i now o = .ok (e', paid) ∧ e'.used = e.used ∧
      (acc e' i).position_size = 0 := by
  unfold settle_maintenance_fee
  have hi : ¬ i ≥ M := by have := is_used_lt hu; omega
  have hb : (decide (i ≥ M) || !is_used M e i) = false := by simp [hu, hi]
  rw [hb, if_neg (by decide)]
  dsimp only
  split
  · exact ⟨_, _, rfl, rfl, hp⟩
  · have hs := (maintenanceFeeCharge_samePos (e := e) (i := i)
      (now := now) (dt := u64_sat_sub now (acc e i).last_fee_slot)).pos i
    have hz : (acc (maintenanceFeeCharge e i now (u64_sat_sub now (acc e i).last_fee_slot)).1
        i).position_size = 0 := by rw [hs, hp]
    simp only [hz, ne_eq, not_true_eq_false, false_and, ite_false]
    exact ⟨_, _, rfl, maintenanceFeeCharge_used, hz⟩

theorem settle_warmup_used_ok {e : RiskEngine} (hu : is_used M e i = true) :
    settle_warmup_to_capital M e i = .ok (warmupConvertCore (settleLossCore e i) i) := by
  unfold settle_warmup_to_capital
  simp [hu]

/-- Full settlement (`touch_account_full`, `colada.rs:2604`) of an account with no position
    succeeds, and leaves it with no position. -/
theorem touch_account_full_flat {e : RiskEngine} {now o : Nat} (hu : is_used M e i = true)
    (hs : e.current_slot ≤ now) (hp : (acc e i).position_size = 0)
    (hf : InI 128 (e.funding_index_qpb_e6 - (acc e i).funding_index)) :
    ∃ et, touch_account_full M e i now o = .ok et ∧ (acc et i).position_size = 0 := by
  let e0 : RiskEngine := { e with current_slot := now }
  have h0 : set_current_slot_monotonic e now = .ok e0 := by
    unfold set_current_slot_monotonic; rw [if_neg (by omega)]
  have hu0 : is_used M e0 i = true := hu
  have h1 := touch_account_flat (M := M) (e := e0) hu0 hp hf
  generalize hE1 : modAcc e0 i (fun a => { a with funding_index := e0.funding_index_qpb_e6 }) = e1
    at h1
  have hu1 : is_used M e1 i = true := by rw [← hE1, is_used_congr modAcc_used]; exact hu0
  have hp1 : (acc e1 i).position_size = 0 := by rw [(touch_account_samePos h1).pos]; exact hp
  have h2 := settle_mark_flat (M := M) (o := o) hu1 hp1
  generalize hE2 : modAcc e1 i (fun a => { a with entry_price := o }) = e2 at h2
  have hu2 : is_used M e2 i = true := by rw [← hE2, is_used_congr modAcc_used]; exact hu1
  have hp2 : (acc e2 i).position_size = 0 := by
    rw [(settle_mark_to_oracle_samePos h2).pos]; exact hp1
  obtain ⟨e3, h3, hd3⟩ := restartWarmupIf_used_ok (M := M) (i := i) (e := e2)
    (b := decide (availGross (acc e2 i) > availGross (acc e1 i))) hu2
  have hu3 : is_used M e3 i = true := by rw [is_used_congr hd3]; exact hu2
  have hp3 : (acc e3 i).position_size = 0 := by rw [(restartWarmupIf_samePos h3).pos]; exact hp2
  obtain ⟨e4, pd, h4, hd4, hp4⟩ := settle_maintenance_fee_flat (M := M) (now := now) (o := o) hu3 hp3
  have hu4 : is_used M e4 i = true := by rw [is_used_congr hd4]; exact hu3
  have h5 := settle_warmup_used_ok hu4
  have hp5 : (acc (warmupConvertCore (settleLossCore e4 i) i) i).position_size = 0 := by
    rw [(settle_warmup_to_capital_samePos h5).pos]; exact hp4
  have hp6 := (pay_fee_debt_samePos (e := warmupConvertCore (settleLossCore e4 i) i) (i := i)).pos i
  refine ⟨_, ?_, by rw [hp6]; exact hp5⟩
  unfold touch_account_full
  simp only [h0, h1, h2, h3, h4, h5, bind, Except.bind, pure, Except.pure]
  rw [hp6, hp5]
  simp

/-- **Harness 108 (`proof_liveness_after_loss_writeoff`), for every engine and every value.**
    An account with no open position can always withdraw any amount up to its settled capital:
    the withdrawal succeeds, its capital drops by exactly the amount and the vault by exactly
    the amount — whatever any other account (e.g. one wiped out by a loss write-off) holds.
    Hypotheses are the withdrawal's own gates, which no other account can influence:
    `hu` the slot is used; `hs` the clock does not go back (`colada.rs:2754`); `ho` a valid
    oracle price (`2757`); `hc`, `hw` the crank and the full sweep are recent (`2760–2761`);
    `hf` the funding-index difference fits `i128` (`colada.rs:2481` uses `checked_sub`; both
    indices are `i128`, so this holds unless they sit at opposite extremes); `hM`, `hv` are part
    of `RiskEngine.WF`; `hcap` the settled capital is a `u128` (the field type). -/
theorem withdraw_flat_live {e : RiskEngine} {idx now o : Nat}
    (hM : e.accounts.size = M) (hv : e.vault < 2 ^ 128) (hu : is_used M e idx = true)
    (hs : e.current_slot ≤ now) (ho : 0 < o ∧ o ≤ MAX_ORACLE_PRICE)
    (hc : u64_sat_sub now e.last_crank_slot ≤ e.max_crank_staleness_slots)
    (hw : u64_sat_sub now e.last_full_sweep_start_slot ≤ e.max_crank_staleness_slots)
    (hp : (acc e idx).position_size = 0)
    (hf : InI 128 (e.funding_index_qpb_e6 - (acc e idx).funding_index)) :
    ∃ et, touch_account_full M { e with current_slot := now } idx now o = .ok et ∧
      ∀ amount, amount ≤ (acc et idx).capital → (acc et idx).capital < 2 ^ 128 →
        ∃ e', withdraw M e idx amount now o = .ok e' ∧
          (acc e' idx).capital + amount = (acc et idx).capital ∧ e'.vault = e.vault - amount := by
  have hu0 : is_used M { e with current_slot := now } idx = true := hu
  obtain ⟨et, ht, hpt⟩ := touch_account_full_flat (o := o) (now := now) hu0 (Nat.le_refl _) hp hf
  refine ⟨et, ht, fun amount ha hcap => ?_⟩
  have hi : idx < et.accounts.size := by
    rw [(touch_account_full_samePos ht).size]; show idx < e.accounts.size
    have := is_used_lt hu; omega
  have hcommit : ∃ e', withdrawCommit et idx amount o = .ok e' := by
    unfold withdrawCommit; dsimp only
    rw [if_neg (by omega), if_neg (by simp [hpt])]
    have hq : (acc (set_capital et idx (sub_u128 (acc et idx).capital amount)) idx).position_size
        = 0 := by rw [(set_capital_samePos (e := et)).pos]; exact hpt
    split
    · rename_i hh; exact absurd hq hh.1
    · exact ⟨_, rfl⟩
  obtain ⟨e', hcm⟩ := hcommit
  have hwd : withdraw M e idx amount now o = .ok e' := by
    unfold withdraw
    have h0 : set_current_slot_monotonic e now = .ok { e with current_slot := now } := by
      unfold set_current_slot_monotonic; rw [if_neg (by omega)]
    have hcr : require_fresh_crank { e with current_slot := now } now = .ok () := by
      unfold require_fresh_crank; rw [if_neg (by simpa using hc)]
    have hsw : require_recent_full_sweep { e with current_slot := now } now = .ok () := by
      unfold require_recent_full_sweep; rw [if_neg (by simpa using hw)]
    have hob : ¬ (o = 0 ∨ o > MAX_ORACLE_PRICE) := by omega
    simp only [h0, hcr, hsw, hu0, ht, hcm, hob, bind, Except.bind, ite_false,
      Except.pure, Bool.not_true, Bool.false_eq_true]
  obtain ⟨et', ht', -, hcap', hvault, -, -⟩ := withdraw_spec hM hv hwd
  have hee : et' = et := by rw [ht] at ht'; exact (Except.ok.inj ht').symm
  subst hee
  exact ⟨e', hwd, hcap' hcap, hvault⟩

end

end ColadaEngine.Percolator.Kani
