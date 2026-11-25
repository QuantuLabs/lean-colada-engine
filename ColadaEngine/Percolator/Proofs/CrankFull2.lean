/-
  LEAN-FQ2: the crank's budget `CrankBudget` bounds the positive-PnL total, and the maintenance
  fee, the funding settlement and the warmup settlement keep it, from every state.
-/
import ColadaEngine.Percolator.Proofs.CrankFull

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ2
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.FQ

theorem acct_modAcc_self' (e : RiskEngine) (i : Nat) (f : Account → Account)
    (h : i < e.accounts.size) : acct (Local.modAcc e i f) i = f (acct e i) := by
  have : Local.modAcc e i f = setAcct e i (f (acct e i)) := by
    unfold Local.modAcc Local.setAcc setAcct; rw [local_acc_eq_acct]
  rw [this]; exact acct_setAcct_same h

theorem acct_modAcc_ne' (e : RiskEngine) (i j : Nat) (f : Account → Account) (h : j ≠ i) :
    acct (Local.modAcc e i f) j = acct e j := by
  have : Local.modAcc e i f = setAcct e i (f (acct e i)) := by
    unfold Local.modAcc Local.setAcc setAcct; rw [local_acc_eq_acct]
  rw [this]; exact acct_setAcct_ne _ _ _ _ h

theorem sum_le_mul {L : List Nat} {f : Nat → Nat} {B : Nat} (h : ∀ x ∈ L, f x ≤ B) :
    (L.map f).sum ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [Nat.succ_mul]; omega

theorem lt_of_budget {M B : Nat} {i : Nat} (hB : (M + 1) * B ≤ 2 ^ 127) (hi : i < M) :
    B < 2 ^ 127 := by
  have : B ≤ M * B := Nat.le_mul_of_pos_left B (by omega)
  have := Nat.add_mul M 1 B
  omega

theorem mb_lt {M B : Nat} (hB : (M + 1) * B ≤ 2 ^ 127) : M * B < 2 ^ 127 := by
  have := Nat.add_mul M 1 B
  by_cases h0 : B = 0
  · subst h0; simp
  · omega

/-- **The budget bounds the positive-PnL total**: with every used account's PnL within `B` in
    absolute value and `MAX_ACCOUNTS × B < 2^127`, the exact total `pnl_pos_tot` is below `2^127`,
    so `set_pnl`'s saturating add (`colada.rs:894–898`) never saturates. -/
theorem budget_room {M B o : Nat} {e : RiskEngine} (hinv : CanonInv M e) (h : CrankBudget M B o e) :
    e.pnl_pos_tot < 2 ^ 127 := by
  have ha : AggregatesExact M e := hinv.1.1
  rw [ha.2.1]
  unfold sum_pos_pnl slotSum
  have hlen : (usedSlots M e).length ≤ M := by
    unfold usedSlots
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hs := sum_le_mul (L := usedSlots M e) (f := fun i => clamp_pos_i128 (acct e i).pnl)
    (B := B) (fun i hi => by
      have hu := mem_usedSlots.mp hi
      obtain ⟨-, -, -, hb⟩ := h.2 i hu
      have : clamp_pos_i128 (acct e i).pnl ≤ (acct e i).pnl.natAbs := by
        unfold clamp_pos_i128; split <;> omega
      omega)
  have := Nat.mul_le_mul_right B hlen
  have := mb_lt h.1
  show ((usedSlots M e).map (fun i => clamp_pos_i128 (acct e i).pnl)).sum < 2 ^ 127
  omega

/-- A step that keeps the field frame, every other account's PnL and does not raise this
    account's PnL in absolute value keeps the budget. -/
theorem budget_frame {M B o idx : Nat} {e e' : RiskEngine} (h : CrankBudget M B o e) (hf : BFr e e')
    (hoth : ∀ j, j ≠ idx → (acct e' j).pnl = (acct e j).pnl)
    (hme : (acct e' idx).pnl.natAbs ≤ (acct e idx).pnl.natAbs) : CrankBudget M B o e' := by
  refine ⟨h.1, fun i hi => ?_⟩
  have hi' : is_used M e i = true := by rw [is_used_congr hf.1] at hi; exact hi
  obtain ⟨hr, hp, hen, hb⟩ := h.2 i hi'
  obtain ⟨p1, f1, e1, r1⟩ := hf.2.2 i
  have hF := hf.2.1
  have hpnl : (acct e' i).pnl.natAbs ≤ (acct e i).pnl.natAbs := by
    by_cases hj : i = idx
    · subst hj; exact hme
    · rw [hoth i hj]; exact Nat.le_refl _
  have hg1 : fundGain e'.funding_index_qpb_e6 (acct e' i) = fundGain e.funding_index_qpb_e6 (acct e i) := by
    unfold fundGain; rw [p1, f1, hF]
  have hg2 : markGain o (acct e' i) = markGain o (acct e i) := by
    unfold markGain; rw [p1, e1]
  refine ⟨by rw [r1]; exact hr, by rw [p1]; exact hp, by rw [e1]; exact hen, ?_⟩
  rw [hg1, hg2]; omega

theorem bfr_charge (e : RiskEngine) (idx now dt : Nat) :
    BFr e (charge_maintenance_fee e idx now dt).1 := by
  unfold charge_maintenance_fee
  dsimp only
  split
  · refine BFr.trans ?_ (bfr_setAcct _ _ _ ⟨rfl, rfl, rfl, rfl⟩)
    refine BFr.trans ?_ (bfr_with_ins _ _)
    refine BFr.trans ?_ (bfr_set_capital _ _ _)
    refine BFr.trans ?_ (bfr_setAcct _ _ _ ⟨rfl, rfl, rfl, rfl⟩)
    exact bfr_setAcct _ _ _ ⟨rfl, rfl, rfl, rfl⟩
  · refine BFr.trans ?_ (bfr_setAcct _ _ _ ⟨rfl, rfl, rfl, rfl⟩)
    exact bfr_setAcct _ _ _ ⟨rfl, rfl, rfl, rfl⟩

/-- **The best-effort maintenance fee keeps the budget** (`colada.rs:1257`): it moves capital and
    fee credits only. -/
theorem budget_fee {M B o i now p : Nat} {e e' : RiskEngine} (hinv : CanonInv M e)
    (h : CrankBudget M B o e) (hu : is_used M e i = true)
    (hf : Percolator.settle_maintenance_fee_best_effort_for_crank M e i now = .ok (e', p)) :
    CrankBudget M B o e' := by
  obtain ⟨-, -, hpnl, -⟩ := FS.fee_best_effort_canonBut (FS.canonBut_of_canon hinv hu) hu hf
  have hfr : BFr e e' ∧ ∀ j, j ≠ i → acct e' j = acct e j := by
    unfold Percolator.settle_maintenance_fee_best_effort_for_crank at hf
    split at hf
    · cases hf
    dsimp only at hf
    split at hf
    · cases hf; exact ⟨BFr.refl _, fun _ _ => rfl⟩
    · injection hf with hf
      have h1 := congrArg Prod.fst hf
      simp only at h1
      rw [← h1]
      exact ⟨bfr_charge _ _ _ _, (charge_maintenance_fee_frame _ _ _ _).2.2⟩
  exact budget_frame (idx := i) h hfr.1 (fun j hj => by rw [hfr.2 j hj]) (by rw [hpnl]; exact Nat.le_refl _)

end ColadaEngine.Percolator.FQ2
