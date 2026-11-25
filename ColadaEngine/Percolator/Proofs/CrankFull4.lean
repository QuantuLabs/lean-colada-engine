/-
  LEAN-FQ2: the funding accrual of the crank's prologue moves the global index by at most
  `o × |rate| × elapsed / 10_000`, so a budget stated on the starting engine with that margin
  holds after the accrual; and one crank visit keeps `CanonInv ∧ CrankBudget` given only the
  liquidation and close calls.
-/
import ColadaEngine.Percolator.Proofs.CrankFull3

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ2
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.FQ

/-- The largest move of the global funding index that the crank's accrual
    (`accrue_funding`, `colada.rs:2400`) can make from `e` at slot `now` and oracle `o`:
    `o × |stored rate| × (now − last_funding_slot) / 10_000`. -/
def accrualMax (e : RiskEngine) (now o : Nat) : Nat :=
  o * e.funding_rate_bps_per_slot_last.natAbs * (now - e.last_funding_slot) / 10000

/-- **The crank's starting budget**, a condition on the engine before the call, for slot `now`
    and oracle `o`: `(MAX_ACCOUNTS + 1) × B ≤ 2^127`, and every used account has no reserved PnL, a
    position within `MAX_POSITION_ABS`, an entry price within `MAX_ORACLE_PRICE`, and its PnL plus
    the funding it can be charged or credited once the index has moved by up to `accrualMax`, plus
    its mark at `o`, within `B` in absolute value. -/
def StartBudget (M B o now : Nat) (e : RiskEngine) : Prop :=
  (M + 1) * B ≤ 2 ^ 127 ∧ ∀ i, is_used M e i = true →
    (acct e i).reserved_pnl = 0 ∧ (acct e i).position_size.natAbs ≤ MAX_POSITION_ABS ∧
    (acct e i).entry_price ≤ MAX_ORACLE_PRICE ∧
    (acct e i).pnl.natAbs +
      ((acct e i).position_size.natAbs *
        ((e.funding_index_qpb_e6 - (acct e i).funding_index).natAbs + accrualMax e now o) + 999999) /
        1000000 + markGain o (acct e i) ≤ B

theorem chkI_some {x y : Int} (h : chkI 128 x = some y) : y = x := by
  unfold chkI at h; split at h <;> simp_all

theorem funding_delta_abs {p r d x : Int} (h : funding_delta p r d = some x) :
    x.natAbs = (p * r * d).natAbs / 10000 := by
  unfold funding_delta at h
  cases h1 : i128_checked_mul p r with
  | none => simp [h1] at h
  | some a =>
    cases h2 : i128_checked_mul a d with
    | none => simp [h1, h2] at h
    | some b =>
      simp only [h1, h2, Option.bind_eq_bind, Option.bind_some] at h
      unfold i128_checked_mul at h1 h2
      have ha := chkI_some h1
      have hb := chkI_some h2
      unfold i128_checked_div at h
      rw [if_neg (by decide)] at h
      have hx := chkI_some h
      rw [hx, Int.natAbs_tdiv, hb, ha]
      rfl

/-- **The budget after the crank's accrual**: from a starting budget, any successful accrual
    leaves every used account within `CrankBudget` at the new global index. -/
theorem accrue_budget {M B o now : Nat} {e e1 : RiskEngine} (h : StartBudget M B o now e)
    (ha : accrue_funding e now o = .ok e1) : CrankBudget M B o e1 := by
  have key : ∀ F1 : Int, (F1 - e.funding_index_qpb_e6).natAbs ≤ accrualMax e now o →
      e1.used = e.used → e1.accounts = e.accounts → e1.funding_index_qpb_e6 = F1 →
      CrankBudget M B o e1 := by
    intro F1 hF hU hA hF1
    refine ⟨h.1, fun i hi => ?_⟩
    have hi' : is_used M e i = true := by rw [is_used_congr hU] at hi; exact hi
    have hai : acct e1 i = acct e i := by unfold acct; rw [hA]
    obtain ⟨r, p, en, b⟩ := h.2 i hi'
    rw [hai, hF1]
    refine ⟨r, p, en, ?_⟩
    have hd : (F1 - (acct e i).funding_index).natAbs ≤
        (e.funding_index_qpb_e6 - (acct e i).funding_index).natAbs + accrualMax e now o := by
      have := Int.natAbs_add_le (F1 - e.funding_index_qpb_e6)
        (e.funding_index_qpb_e6 - (acct e i).funding_index)
      have heq : F1 - e.funding_index_qpb_e6 + (e.funding_index_qpb_e6 - (acct e i).funding_index) =
          F1 - (acct e i).funding_index := by omega
      rw [heq] at this; omega
    have hg : fundGain F1 (acct e i) ≤ ((acct e i).position_size.natAbs *
        ((e.funding_index_qpb_e6 - (acct e i).funding_index).natAbs + accrualMax e now o) + 999999) /
          1000000 := by
      unfold fundGain
      exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)
    omega
  unfold accrue_funding at ha
  split at ha
  · cases ha
  dsimp only at ha
  split at ha
  · cases ha; exact key _ (by simp) rfl rfl rfl
  split at ha
  · cases ha
  split at ha
  · cases ha
  split at ha
  · split at ha
    · cases ha; exact key _ (by simp) rfl rfl rfl
    · cases ha
  split at ha
  · cases ha
  rename_i delta hdelta
  split at ha
  · cases ha
  rename_i fi hfi
  cases ha
  unfold i128_checked_add at hfi
  have hfi' := chkI_some hfi
  refine key fi ?_ rfl rfl rfl
  rw [hfi']
  have hdl := funding_delta_abs hdelta
  have hsimp : e.funding_index_qpb_e6 + delta - e.funding_index_qpb_e6 = delta := by omega
  rw [hsimp, hdl]
  unfold accrualMax
  rw [Int.natAbs_mul, Int.natAbs_mul]
  simp only [Int.natAbs_natCast]
  apply Nat.div_le_div_right
  apply Nat.mul_le_mul_left
  unfold u64_sat_sub satU
  split
  · omega
  · split <;> omega

/-! ## One visit -/

/-- The crank's carried invariant: `CanonInv` and the budget. -/
def CB (M B o : Nat) (e : RiskEngine) : Prop := CanonInv M e ∧ CrankBudget M B o e

/-- **The liquidation and close calls the crank's visit makes** (`liquidate_at_oracle`,
    `colada.rs:2242`; `touch_account_for_liquidation`, 1362; `touch_account_for_force_realize`,
    1340; `oracle_close_position_core`, 2162) keep `CanonInv ∧ CrankBudget` on every exit that is
    not a panic (the crank counts an `Err` and continues from the state the call left,
    `colada.rs:1793–1847`). -/
def CloseSteps (M B now o : Nat) : Prop :=
  ∀ idx E, CB M B o E →
    NPS (liquidate_at_oracle M idx now o) E (CB M B o) ∧
    NPS (KeeperLocal.touch_account_for_liquidation M idx now o) E (CB M B o) ∧
    NPS (KeeperLocal.touch_account_for_force_realize M idx now o) E (CB M B o) ∧
    NPS (oracle_close_position_core M idx o) E (CB M B o)

theorem cb_same {M B o : Nat} {e e' : RiskEngine} (h : CB M B o e) (hs : Same e e')
    (hF : e'.funding_index_qpb_e6 = e.funding_index_qpb_e6) : CB M B o e' := by
  refine ⟨canon_same h.1 hs, h.2.1, fun i hi => ?_⟩
  obtain ⟨hA, hU, -⟩ := hs
  have hi' : is_used M e i = true := by rw [is_used_congr hU] at hi; exact hi
  have hai : acct e' i = acct e i := by unfold acct; rw [hA]
  rw [hai, hF]; exact h.2.2 i hi'

/-- **One crank visit keeps `CanonInv ∧ CrankBudget`** (`crank_visit`, `colada.rs:1773–1858`),
    for every `MAX_ACCOUNTS`, slot, oracle, mode and loop state: the maintenance fee, the funding
    and warmup settlement, the counters and the LP sweep maximum are proven here; the liquidation
    and close calls are `CloseSteps`. -/
theorem crank_visit_budget {M B now o idx : Nat} {fra : Bool} {s : CrankLoop} {E : RiskEngine}
    (hcs : CloseSteps M B now o) (h : CB M B o E) :
    OkS (crank_visit M idx now o fra s) E (CB M B o) :=
  crank_visit_keeps (CB M B o)
    (fun _ hE => NPS_fee_R (CrankBudget M B o)
      (fun _ _ _ _ hc hr hu hf => budget_fee hc hr hu hf) hE)
    (fun _ _ hE => cb_same hE
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
    (fun _ _ hE => cb_same hE
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl)
    (fun _ _ hE h2 => prefix_budget hE.1 hE.2 h2)
    (fun E hE => (hcs idx E hE).1) (fun E hE => (hcs idx E hE).2.1)
    (fun E hE => (hcs idx E hE).2.2.1) (fun E hE => (hcs idx E hE).2.2.2) h

end ColadaEngine.Percolator.FQ2
