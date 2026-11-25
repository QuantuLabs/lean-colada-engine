/-
  LEAN-FQ: the settlement prefix of a crank visit (funding, then warmup) keeps the crank's
  invariant, from bounds on the PnL it writes.
-/
import ColadaEngine.Percolator.Proofs.CrankCanon7
import ColadaEngine.Percolator.Proofs.TradeInvAfter

namespace ColadaEngine.Percolator.FQ
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3

theorem touch_keeps {M idx : Nat} {E1 E2 : RiskEngine} (hsz : idx < E1.accounts.size)
    (h : Local.touch_account M E1 idx = .ok E2) : KeepsOthers E1 E2 idx := by
  obtain ⟨-, e1, hw, rfl⟩ := FS.touch_account_shape h
  have k1 : KeepsOthers E1 e1 idx := by
    rcases hw with rfl | ⟨p, -, rfl⟩
    · exact KeepsOthers.refl _ _
    · exact set_pnl_keeps hsz
  exact k1.trans (modAcc_keeps (by rw [k1.2.1]; exact hsz) (fun _ => rfl) (fun _ => rfl))

theorem room_of_keeps {M idx : Nat} {E E' : RiskEngine} (h : CrankRoom M E)
    (hk : KeepsOthers E E' idx) (hP : FS.PnlPosRoom E') : CrankRoom M E' := by
  refine ⟨hP, fun j hj => ?_⟩
  have hj' : is_used M E j = true := by rw [is_used_congr hk.1] at hj; exact hj
  by_cases hji : j = idx
  · subst hji; rw [← acc_eq_acct, hk.2.2.2.1, acc_eq_acct]; exact h.2 j hj'
  · rw [← acc_eq_acct, hk.2.2.1 j hji, acc_eq_acct]; exact h.2 j hj'

/-- **The visit's funding step keeps the crank's invariant** when the PnL it writes leaves room:
    from a state satisfying `CanonInv ∧ CrankRoom`, a successful `touch_account`
    (`colada.rs:2523`) whose result keeps `pnl_pos_tot ≤ 2^127` and does not write
    `i128::MIN` ends in one; no other account, reserve or the bitmap moves. -/
theorem touch_VI {M idx : Nat} {E1 E2 : RiskEngine} (h : VI M E1)
    (ht : touch_account M E1 idx = .ok E2) (hP : FS.PnlPosRoom E2)
    (hm : (acct E2 idx).pnl ≠ I128_MIN) : VI M E2 := by
  have hfl : Local.touch_account M E1 idx = .ok E2 := by
    rw [← FS.keeper_touch_account_eq]; exact ht
  have hu : is_used M E1 idx = true := (FS.touch_account_shape hfl).1
  have hsz : idx < E1.accounts.size := h.1.1.2.2.2.1 ▸ is_used_lt hu
  have hok : FS.PnlOk E1 idx (acct E2 idx).pnl := by
    refine ⟨?_, hm⟩
    unfold FS.ReserveOk; rw [h.2.2 idx hu]; exact Nat.zero_le _
  exact ⟨(FS.keeper_touch_account_canon h.1 h.2.1 ht hok).1,
    room_of_keeps h.2 (touch_keeps hsz hfl) hP⟩

/-- **The crank's warmup settlement keeps the crank's invariant** for an account whose PnL is an
    `i128` below `2^127` (`RiskEngine.WF`): `settle_warmup_to_capital_for_crank`
    (`colada.rs:1310`) pays a loss from capital or converts matured profit, and neither raises
    `pnl_pos_tot` nor moves a reserve, so `CanonInv ∧ CrankRoom` holds after it. -/
theorem warmup_VI {M idx : Nat} {E : RiskEngine} (h : VI M E)
    (hb : is_used M E idx = true → I128_MIN ≤ (acct E idx).pnl ∧ (acct E idx).pnl < 2 ^ 127) :
    VI M (KeeperLocal.settle_warmup_to_capital_for_crank M E idx) := by
  unfold KeeperLocal.settle_warmup_to_capital_for_crank
  cases hu : is_used M E idx with
  | false =>
    have he : KeeperLocal.settle_warmup_to_capital M E idx = .error .AccountNotFound := by
      rw [settle_warmup_split]; simp [keeper_is_used_copy_eq, hu]
    rw [he]; exact h
  | true =>
    obtain ⟨hmin, hw⟩ := hb hu
    have hs : E.accounts.size = M := h.1.1.2.2.2.1
    have hsz : idx < E.accounts.size := hs ▸ is_used_lt hu
    rw [keeper_settle_warmup_eq M hsz hmin hw]
    cases hst : Percolator.settle_warmup_to_capital M E idx with
    | error err => exact h
    | ok E3 =>
      have hpa : PerAcct (Local.acc E idx) := by
        have := h.1.2.2 idx hu; rw [← acc_eq_acct] at this; exact this
      obtain ⟨hk, -⟩ := settle_warmup_pa hsz hpa (by rw [acc_eq_acct]; exact hw) hst
      have hres0 : (acct E idx).reserved_pnl = 0 := h.2.2 idx hu
      have hPE : E.pnl_pos_tot ≤ 2 ^ 127 := h.2.1
      have he3 := settle_warmup_to_capital_eq hst
      have hc3 : CanonInv M E3 := by
        by_cases hneg : (acct E idx).pnl < 0
        · exact (FS.settle_warmup_loss_canon (FS.canonBut_of_canon h.1 hu)
            hu (by unfold U128_MAX; omega) hmin hneg
            (by unfold FS.ReserveOk; rw [hres0]; exact Nat.zero_le _) hst).1
        · exact Q6.settle_warmup_positive_canon h.1 hu hs
            (by unfold clamp_pos_i128 U128_MAX; split <;> omega) (by omega) hw hst
      have hcl : clamp_pos_i128 (acct E3 idx).pnl ≤ clamp_pos_i128 (acct E idx).pnl := by
        by_cases hneg : (acct E idx).pnl < 0
        · have h0 := (settleLossCore_negative E idx hsz (by rw [acc_eq_acct]; exact hmin)
            (by rw [acc_eq_acct]; exact hneg)).1
          have hid : warmupConvertCore (settleLossCore E idx) idx = settleLossCore E idx := by
            unfold warmupConvertCore; dsimp only; rw [if_neg (by omega)]
          rw [he3, hid, ← acc_eq_acct, h0]
          unfold clamp_pos_i128; simp
        · have hid := (settleLossCore_nonneg_keeps hsz).2.2.2 (by rw [acc_eq_acct]; omega)
          have hle := TradeInv.warmupConvertCore_pnl_le E idx (by rw [acc_eq_acct]; omega)
            (by rw [acc_eq_acct]; exact hw)
          rw [he3, hid]
          rw [acc_eq_acct, acc_eq_acct] at hle
          unfold clamp_pos_i128; split <;> split <;> omega
      have hP3 : FS.PnlPosRoom E3 := by
        have := TradeInv.ppt_le_of_slot h.1.1.1 hc3.1.1 hk.1 hk.2.2.1 hcl
        unfold FS.PnlPosRoom; omega
      exact ⟨hc3, room_of_keeps h.2 hk hP3⟩

/-- The room a visit's funding write needs at slot `idx` of `E1`: the account's PnL is an `i128`
    below `2^127` (`RiskEngine.WF`), and a successful `touch_account` keeps `pnl_pos_tot ≤ 2^127`
    without writing `i128::MIN`. -/
def VisitRoom (M idx : Nat) (E1 : RiskEngine) : Prop :=
  (I128_MIN ≤ (acct E1 idx).pnl ∧ (acct E1 idx).pnl < 2 ^ 127) ∧
    ∀ E2, touch_account M E1 idx = .ok E2 → FS.PnlPosRoom E2 ∧ (acct E2 idx).pnl ≠ I128_MIN

/-- **The visit's settlement prefix keeps the crank's invariant at a state with room**: from a
    state `E1` satisfying `CanonInv ∧ CrankRoom` whose visited slot has `VisitRoom`, funding
    (`touch_account`, its `Err` ignored) followed by the crank's warmup settlement
    (`colada.rs:1785–1786`) ends in a state satisfying `CanonInv ∧ CrankRoom`. -/
theorem prefix_VI {M idx : Nat} {E1 E2 : RiskEngine} (h1 : VI M E1)
    (hr : is_used M E1 idx = true → VisitRoom M idx E1)
    (h2 : E2 = E1 ∨ touch_account M E1 idx = .ok E2) :
    VI M (KeeperLocal.settle_warmup_to_capital_for_crank M E2 idx) := by
  rcases h2 with rfl | ht
  · exact warmup_VI h1 (fun hu => (hr hu).1)
  · have hfl : Local.touch_account M E1 idx = .ok E2 := by
      rw [← FS.keeper_touch_account_eq]; exact ht
    have hu : is_used M E1 idx = true := (FS.touch_account_shape hfl).1
    obtain ⟨hb, hT⟩ := hr hu
    obtain ⟨hP, hm⟩ := hT E2 ht
    have hsz : idx < E1.accounts.size := h1.1.1.2.2.2.1 ▸ is_used_lt hu
    obtain ⟨-, hb2⟩ := FS.touch_account_acct hsz hfl
    exact warmup_VI (touch_VI h1 ht hP hm) (fun _ => hb2 hb.1 hb.2)

end ColadaEngine.Percolator.FQ
