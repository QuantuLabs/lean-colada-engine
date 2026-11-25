/-
  LEAN-FQ2: a concrete budget for the whole crank (`CrankBudget`), and the field frame of the
  steps a visit runs: which account fields each step leaves alone.
-/
import ColadaEngine.Percolator.Proofs.CrankCanon8
import ColadaEngine.Percolator.Proofs.LiqCanon5

set_option linter.unusedSimpArgs false

namespace ColadaEngine.Percolator.FQ2
open ColadaEngine.Percolator ColadaEngine.Percolator.KeeperLocal ColadaEngine.Percolator.FQ

/-- The funding an account can still be credited or charged when it is next settled at the
    global index `F` (`colada.rs:2486–2517`): `ceil(|position| × |F − snapshot| / 10^6)`. -/
def fundGain (F : Int) (a : Account) : Nat :=
  (a.position_size.natAbs * (F - a.funding_index).natAbs + 999999) / 1000000

/-- The PnL an account can still realize when its position is marked at the oracle price `o`
    (`mark_pnl_for_position`, `colada.rs:1910`): `|position| × |o − entry| / 10^6`. -/
def markGain (o : Nat) (a : Account) : Nat :=
  a.position_size.natAbs * ((o : Int) - a.entry_price).natAbs / 1000000

/-- The budget of one account at oracle `o` and global funding index `F`: no reserved PnL, a
    position within `MAX_POSITION_ABS`, an entry price within `MAX_ORACLE_PRICE`, and its PnL,
    plus everything funding and the mark can still add to it, within `B` in absolute value. -/
def AcctBudget (B o : Nat) (F : Int) (a : Account) : Prop :=
  a.reserved_pnl = 0 ∧ a.position_size.natAbs ≤ MAX_POSITION_ABS ∧ a.entry_price ≤ MAX_ORACLE_PRICE ∧
  a.pnl.natAbs + fundGain F a + markGain o a ≤ B

/-- **The crank's budget**: `(MAX_ACCOUNTS + 1) × B ≤ 2^127`, and every used account is within
    its budget `B` at the oracle price `o` and the engine's global funding index. -/
def CrankBudget (M B o : Nat) (e : RiskEngine) : Prop :=
  (M + 1) * B ≤ 2 ^ 127 ∧ ∀ i, is_used M e i = true → AcctBudget B o e.funding_index_qpb_e6 (acct e i)

/-! ## The field frame -/

/-- The four account fields the budget reads besides the PnL are unchanged. -/
def KeepF (a b : Account) : Prop :=
  b.position_size = a.position_size ∧ b.funding_index = a.funding_index ∧
    b.entry_price = a.entry_price ∧ b.reserved_pnl = a.reserved_pnl

/-- A step that keeps the bitmap, the global funding index and, in every slot, the position,
    the funding snapshot, the entry price and the reserve. -/
def BFr (e e' : RiskEngine) : Prop :=
  e'.used = e.used ∧ e'.funding_index_qpb_e6 = e.funding_index_qpb_e6 ∧
    ∀ j, KeepF (acct e j) (acct e' j)

theorem BFr.refl (e : RiskEngine) : BFr e e :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

theorem BFr.trans {a b c : RiskEngine} (h1 : BFr a b) (h2 : BFr b c) : BFr a c := by
  refine ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun j => ?_⟩
  obtain ⟨p1, f1, e1, r1⟩ := h1.2.2 j
  obtain ⟨p2, f2, e2, r2⟩ := h2.2.2 j
  exact ⟨p2.trans p1, f2.trans f1, e2.trans e1, r2.trans r1⟩

theorem bfr_setAcct (e : RiskEngine) (i : Nat) (a : Account) (h : KeepF (acct e i) a) :
    BFr e (setAcct e i a) := by
  refine ⟨rfl, rfl, fun j => ?_⟩
  rcases acct_setAcct_of_ne_or e i j a with h1 | ⟨rfl, h2⟩
  · rw [h1]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [h2]; exact h

theorem bfr_modAcc (e : RiskEngine) (i : Nat) (f : Account → Account) (h : ∀ a, KeepF a (f a)) :
    BFr e (Local.modAcc e i f) := by
  have : Local.modAcc e i f = setAcct e i (f (acct e i)) := by
    unfold Local.modAcc Local.setAcc setAcct; rw [local_acc_eq_acct]
  rw [this]; exact bfr_setAcct _ _ _ (h _)

theorem bfr_with_ppt (e : RiskEngine) (p : Nat) : BFr e { e with pnl_pos_tot := p } :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

theorem bfr_with_ctot (e : RiskEngine) (p : Nat) : BFr e { e with c_tot := p } :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

theorem bfr_with_ins (e : RiskEngine) (p : InsuranceFund) : BFr e { e with insurance_fund := p } :=
  ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩

theorem bfr_set_pnl (e : RiskEngine) (i : Nat) (p : Int) : BFr e (Percolator.set_pnl e i p) :=
  (bfr_with_ppt e _).trans (bfr_setAcct _ _ _ ⟨rfl, rfl, rfl, rfl⟩)

theorem bfr_local_set_pnl (e : RiskEngine) (i : Nat) (p : Int) : BFr e (Local.set_pnl e i p) :=
  (bfr_with_ppt e _).trans (bfr_modAcc _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩))

theorem bfr_set_capital (e : RiskEngine) (i c : Nat) : BFr e (Percolator.set_capital e i c) :=
  (bfr_with_ctot e _).trans (bfr_setAcct _ _ _ ⟨rfl, rfl, rfl, rfl⟩)

theorem bfr_local_set_capital (e : RiskEngine) (i c : Nat) : BFr e (Local.set_capital e i c) :=
  (bfr_with_ctot e _).trans (bfr_modAcc _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩))

theorem bfr_pay_fee_debt (e : RiskEngine) (i : Nat) : BFr e (Local.pay_fee_debt_from_capital e i) := by
  unfold Local.pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · exact ((bfr_local_set_capital _ _ _).trans (bfr_with_ins _ _)).trans
        (bfr_modAcc _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩))
    · exact BFr.refl _
  · exact BFr.refl _

theorem bfr_lossPay (e : RiskEngine) (i : Nat) : BFr e (lossPayStep e i) := by
  unfold lossPayStep
  dsimp only
  split
  · exact (bfr_local_set_capital _ _ _).trans (bfr_local_set_pnl _ _ _)
  · exact BFr.refl _

theorem bfr_settleLoss (e : RiskEngine) (i : Nat) : BFr e (settleLossCore e i) := by
  unfold settleLossCore
  dsimp only
  split
  · split
    · exact (bfr_lossPay _ _).trans (bfr_local_set_pnl _ _ _)
    · exact bfr_lossPay _ _
  · exact BFr.refl _

theorem bfr_warmupConvert (e : RiskEngine) (i : Nat) : BFr e (warmupConvertCore e i) := by
  unfold warmupConvertCore
  dsimp only
  split
  · refine BFr.trans ?_ (bfr_modAcc _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩))
    refine BFr.trans ?_ (bfr_modAcc _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl⟩))
    split
    · exact ((bfr_local_set_pnl _ _ _).trans (bfr_local_set_capital _ _ _)).trans
        (bfr_pay_fee_debt _ _)
    · exact BFr.refl _
  · exact BFr.refl _

end ColadaEngine.Percolator.FQ2
