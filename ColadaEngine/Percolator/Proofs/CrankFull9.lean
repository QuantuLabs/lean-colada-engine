/-
  LEAN-FQ2: the force-realize touch of the crank (`touch_account_for_force_realize`,
  `colada.rs:1340`) keeps `CanonInv ∧ CrankBudget` on every exit that is not a panic, which leaves
  three calls in the crank's hypothesis about the visit.
-/
import ColadaEngine.Percolator.Proofs.CrankFull8

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ2
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.FQ

theorem satI_abs_le (x : Int) : (satI 128 x).natAbs ≤ x.natAbs := by
  unfold satI
  simp only [show (128 : Nat) - 1 = 127 from rfl]
  split
  · omega
  · split <;> omega

theorem sabs_le (v : Int) : (saturating_abs_i128 v).natAbs ≤ v.natAbs := by
  unfold saturating_abs_i128
  split
  · rename_i h; subst h; unfold I128_MAX I128_MIN; omega
  · simp

/-- The mark PnL of a position (`mark_pnl_for_position`, `colada.rs:1910`) is at most
    `|position| × |oracle − entry| / 10^6` in absolute value. -/
theorem mark_bound {pos m : Int} {en o : Nat} (h : Local.mark_pnl_for_position pos en o = .ok m) :
    m.natAbs ≤ pos.natAbs * ((o : Int) - en).natAbs / 1000000 := by
  unfold Local.mark_pnl_for_position at h
  split at h
  · cases h; exact Nat.zero_le _
  · dsimp only at h
    split at h
    · cases h
    · rename_i v hv
      have hm := okOr_div h
      unfold i128_checked_mul at hv
      have hv' := chkI_some hv
      rw [hm, Int.natAbs_tdiv, hv', Int.natAbs_mul]
      have h1 : (if pos > 0 then i128_sat_sub (o : Int) en else i128_sat_sub (en : Int) o).natAbs ≤
          ((o : Int) - en).natAbs := by
        split
        · exact satI_abs_le _
        · have := satI_abs_le ((en : Int) - o); unfold i128_sat_sub; omega
      have h2 := sabs_le pos
      rw [Nat.mul_comm pos.natAbs]
      exact Nat.div_le_div_right (Nat.mul_le_mul h1 h2)

/-- A write to account `idx` that keeps its position, snapshot and reserve, moves its entry to
    the oracle `o` and its PnL by at most its mark, keeps the budget. -/
theorem budget_of_mark {M B o idx : Nat} {E1 E2 : RiskEngine} (h : CrankBudget M B o E1)
    (ho : o ≤ MAX_ORACLE_PRICE)
    (hU : E2.used = E1.used) (hF : E2.funding_index_qpb_e6 = E1.funding_index_qpb_e6)
    (hoth : ∀ j, j ≠ idx → acct E2 j = acct E1 j)
    (hp : (acct E2 idx).position_size = (acct E1 idx).position_size)
    (hfi : (acct E2 idx).funding_index = (acct E1 idx).funding_index)
    (he : (acct E2 idx).entry_price = o)
    (hr : (acct E2 idx).reserved_pnl = (acct E1 idx).reserved_pnl)
    (hb : (acct E2 idx).pnl.natAbs ≤ (acct E1 idx).pnl.natAbs + markGain o (acct E1 idx)) :
    CrankBudget M B o E2 := by
  refine ⟨h.1, fun i hi => ?_⟩
  have hi' : is_used M E1 i = true := by rw [is_used_congr hU] at hi; exact hi
  obtain ⟨r1, p1, e1, b1⟩ := h.2 i hi'
  by_cases hj : i = idx
  · subst hj
    have hg : markGain o (acct E2 i) = 0 := by unfold markGain; rw [he]; simp
    have hf : fundGain E2.funding_index_qpb_e6 (acct E2 i) =
        fundGain E1.funding_index_qpb_e6 (acct E1 i) := by
      unfold fundGain; rw [hp, hfi, hF]
    exact ⟨by rw [hr]; exact r1, by rw [hp]; exact p1, by rw [he]; exact ho, by omega⟩
  · rw [hoth i hj, hF]; exact ⟨r1, p1, e1, b1⟩

/-- **The checked mark settlement keeps the budget** (`settle_mark_to_oracle`, `colada.rs:2539`):
    the PnL moves by at most the account's mark at `o`, and the entry moves to `o`, so the mark
    term of the budget drops to zero. Hypothesis `ho`: `keeper_crank` returns `Overflow` for an
    oracle above `MAX_ORACLE_PRICE` (`colada.rs:1712`). -/
theorem budget_mark {M B o idx : Nat} {E1 E2 : RiskEngine} (hinv : CanonInv M E1)
    (h : CrankBudget M B o E1) (ho : o ≤ MAX_ORACLE_PRICE)
    (hfl : Local.settle_mark_to_oracle M E1 idx o = .ok E2) :
    CrankBudget M B o E2 ∧
      (acct E2 idx).pnl.natAbs ≤ (acct E1 idx).pnl.natAbs + markGain o (acct E1 idx) := by
  have hu : is_used M E1 idx = true := (FS.settle_mark_shape hfl).1
  have hsz : idx < E1.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  unfold Local.settle_mark_to_oracle at hfl
  split at hfl
  · cases hfl
  split at hfl
  · cases hfl
    have hb : (acct (Local.modAcc E1 idx fun a => { a with entry_price := o }) idx).pnl.natAbs ≤
        (acct E1 idx).pnl.natAbs + markGain o (acct E1 idx) := by
      rw [acct_modAcc_self' _ _ _ hsz]; exact Nat.le_add_right _ _
    refine ⟨budget_of_mark (idx := idx) h ho rfl rfl (fun j hj => acct_modAcc_ne' _ _ _ _ hj)
      (by rw [acct_modAcc_self' _ _ _ hsz]) (by rw [acct_modAcc_self' _ _ _ hsz])
      (by rw [acct_modAcc_self' _ _ _ hsz]) (by rw [acct_modAcc_self' _ _ _ hsz]) hb, hb⟩
  · simp only [ex_bind_ok] at hfl
    obtain ⟨mark, hmark, np, hnp, hfl⟩ := hfl
    rw [ex_pure_ok] at hfl
    unfold i128_checked_add at hnp
    obtain ⟨rfl, -⟩ := FS.okOr_chkI hnp
    subst hfl
    have hsz1 : idx < (Local.set_pnl E1 idx ((Local.acc E1 idx).pnl + mark)).accounts.size := by
      unfold Local.set_pnl; simp only [modAcc_accounts_size]; exact hsz
    have hA := acct_local_set_pnl E1 idx ((Local.acc E1 idx).pnl + mark) hsz
    have hO : ∀ j, j ≠ idx →
        acct (Local.set_pnl E1 idx ((Local.acc E1 idx).pnl + mark)) j = acct E1 j :=
      fun j hj => acct_local_set_pnl_ne E1 idx j _ hj
    have hmb := mark_bound hmark
    rw [local_acc_eq_acct] at hmb
    have hb : (acct (Local.modAcc (Local.set_pnl E1 idx ((Local.acc E1 idx).pnl + mark)) idx
        fun a => { a with entry_price := o }) idx).pnl.natAbs ≤
        (acct E1 idx).pnl.natAbs + markGain o (acct E1 idx) := by
      rw [acct_modAcc_self' _ _ _ hsz1, hA]
      show ((Local.acc E1 idx).pnl + mark).natAbs ≤ _
      rw [local_acc_eq_acct]
      have := Int.natAbs_add_le (acct E1 idx).pnl mark
      unfold markGain; omega
    refine ⟨budget_of_mark (idx := idx) h ho rfl rfl
      (fun j hj => by rw [acct_modAcc_ne' _ _ _ _ hj, hO j hj])
      (by rw [acct_modAcc_self' _ _ _ hsz1, hA]) (by rw [acct_modAcc_self' _ _ _ hsz1, hA])
      (by rw [acct_modAcc_self' _ _ _ hsz1, hA]) (by rw [acct_modAcc_self' _ _ _ hsz1, hA]) hb, hb⟩

/-- **The funding settlement keeps `CanonInv ∧ CrankBudget`** (`touch_account`, `colada.rs:2523`). -/
theorem touch_cb {M B o idx : Nat} {E1 E2 : RiskEngine} (h : CB M B o E1)
    (ht : Percolator.touch_account M E1 idx = .ok E2) : CB M B o E2 := by
  have hb2 := budget_touch h.1 h.2 ht
  have hfl : Local.touch_account M E1 idx = .ok E2 := by
    rw [← FS.keeper_touch_account_eq]; exact ht
  have hu : is_used M E1 idx = true := (FS.touch_account_shape hfl).1
  have hu2 : is_used M E2 idx = true := by
    obtain ⟨-, e1, hw, rfl⟩ := FS.touch_account_shape hfl
    rcases hw with rfl | ⟨p, -, rfl⟩
    · exact hu
    · exact hu
  obtain ⟨-, -, -, hb2'⟩ := hb2.2 idx hu2
  have hB := lt_of_budget h.2.1 (is_used_lt hu)
  have hok : FS.PnlOk E1 idx (acct E2 idx).pnl :=
    ⟨by unfold FS.ReserveOk; rw [(h.2.2 idx hu).1]; exact Nat.zero_le _, by unfold I128_MIN; omega⟩
  exact ⟨(FS.keeper_touch_account_canon h.1 (room_of_budget h.1 h.2).1 ht hok).1, hb2⟩

/-- **The checked mark settlement keeps `CanonInv ∧ CrankBudget`** (`colada.rs:2539`). -/
theorem mark_cb {M B o idx : Nat} {E1 E2 : RiskEngine} (h : CB M B o E1) (ho : o ≤ MAX_ORACLE_PRICE)
    (hm : Percolator.settle_mark_to_oracle M E1 idx o = .ok E2) : CB M B o E2 := by
  have hfl : Local.settle_mark_to_oracle M E1 idx o = .ok E2 := by
    rw [← FS.keeper_settle_mark_eq]; exact hm
  have hu : is_used M E1 idx = true := (FS.settle_mark_shape hfl).1
  obtain ⟨hb2, hp2⟩ := budget_mark h.1 h.2 ho hfl
  obtain ⟨-, -, -, hb1⟩ := h.2.2 idx hu
  have hB := lt_of_budget h.2.1 (is_used_lt hu)
  have hok : FS.PnlOk E1 idx (acct E2 idx).pnl :=
    ⟨by unfold FS.ReserveOk; rw [(h.2.2 idx hu).1]; exact Nat.zero_le _, by unfold I128_MIN; omega⟩
  exact ⟨(FS.keeper_settle_mark_canon h.1 (room_of_budget h.1 h.2).1 hm hok).1, hb2⟩

theorem NPS_bind_Q {α β : Type} {m : EngM α} {f : α → EngM β} {E : RiskEngine}
    {Q : RiskEngine → Prop} (hm : NPS m E Q) (hf : ∀ a E1, Q E1 → NPS (f a) E1 Q) :
    NPS (m >>= f) E Q := by
  intro r E' hx hnp
  rw [exec_bind] at hx
  cases h : m.exec E with
  | mk r1 s =>
    rw [h] at hx
    cases r1 with
    | ok a => exact hf a s (hm _ _ h (by simp)) r E' hx hnp
    | error x =>
      have hx' : ((.error x : Except _ β), s) = (r, E') := hx
      cases hx'
      exact hm _ _ h (fun he => hnp (by cases he; rfl))

theorem NPS_lift_Q {g : RiskEngine → Result RiskEngine} {E : RiskEngine} {Q : RiskEngine → Prop}
    (hE : Q E) (hg : ∀ E2, g E = .ok E2 → Q E2) : NPS (liftStep g) E Q := by
  intro r E2 hx hnp
  rcases NPS_liftStep g E r E2 hx hnp with rfl | h2
  · exact hE
  · exact hg E2 h2

/-- **The crank's force-realize touch keeps `CanonInv ∧ CrankBudget` on every exit that is not a
    panic** (`touch_account_for_force_realize`, `colada.rs:1340`, called at 1832): funding, the
    checked mark settlement and the best-effort fee; each step fails before any write, so an `Err`
    leaves the state the previous step reached. Hypothesis `ho`: `colada.rs:1712`. -/
theorem force_realize_cb {M B now o idx : Nat} {E : RiskEngine} (ho : o ≤ MAX_ORACLE_PRICE)
    (h : CB M B o E) :
    NPS (KeeperLocal.touch_account_for_force_realize M idx now o) E (CB M B o) := by
  unfold KeeperLocal.touch_account_for_force_realize
  refine NPS_bind_Q (NPS_lift_Q h (fun E2 ht => touch_cb h ht)) (fun _ E1 h1 => ?_)
  refine NPS_bind_Q (NPS_lift_Q h1 (fun E2 hm => mark_cb h1 ho hm)) (fun _ E2 h2 => ?_)
  exact NPS_fee_R (CrankBudget M B o) (fun _ _ _ _ hc hr hu hf => budget_fee hc hr hu hf) h2

/-- The liquidation and close calls of the crank's visit other than the force-realize touch
    (`liquidate_at_oracle`, `colada.rs:2242`; `touch_account_for_liquidation`, 1362;
    `oracle_close_position_core`, 2162) keep `CanonInv ∧ CrankBudget` on every exit that is not a
    panic. -/
def CloseSteps3 (M B now o : Nat) : Prop :=
  ∀ idx E, CB M B o E →
    NPS (liquidate_at_oracle M idx now o) E (CB M B o) ∧
    NPS (KeeperLocal.touch_account_for_liquidation M idx now o) E (CB M B o) ∧
    NPS (oracle_close_position_core M idx o) E (CB M B o)

theorem closeSteps_of3 {M B now o : Nat} (ho : o ≤ MAX_ORACLE_PRICE) (h3 : CloseSteps3 M B now o) :
    CloseSteps M B now o :=
  fun idx E hE => ⟨(h3 idx E hE).1, (h3 idx E hE).2.1, force_realize_cb ho hE, (h3 idx E hE).2.2⟩

/-- **`keeper_crank` from a budget on the starting engine, both outcomes of the sweep**, with the
    force-realize touch proven: the hypothesis about the visit is `CloseSteps3` (the liquidation,
    the liquidation touch and the oracle close). Hypothesis `ho`: `keeper_crank` returns
    `Overflow` for an oracle above `MAX_ORACLE_PRICE` (`colada.rs:1712`). -/
theorem keeper_crank_budget_post3 {M B caller now o : Nat} {rate : Int} {ap : Bool}
    (hpow : ∃ k, M = 2 ^ k) (hM16 : M ≤ U16_MAX) (ho : o ≤ MAX_ORACLE_PRICE)
    (hcs : CloseSteps3 M B now o) {E : RiskEngine} (hinv : CanonInv M E)
    (hst : StartBudget M B o now E) :
    OkR (keeper_crank M caller now o rate ap) E (CrankPost M) :=
  keeper_crank_budget_post hpow hM16 (closeSteps_of3 ho hcs) hinv hst

end ColadaEngine.Percolator.FQ2
