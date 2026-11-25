/-
  Goals.5 and Test.4 of `percolator/spec.md` (liveness) on the warmup settlement the crank runs
  (`KeeperLocal.settle_warmup_to_capital`, `colada.rs:3490`). The clause map is
  `docs/SPEC_MAP_SB.md`.
-/
import ColadaEngine.Percolator.Kani.FinalFKf

namespace ColadaEngine.Percolator.SB2x
open ColadaEngine.Percolator
set_option autoImplicit false

/-- Writing slot `i` with an account of the same PnL keeps the slot's PnL (also past the slab end). -/
theorem acct_setAcct_pnl (e : RiskEngine) (i : Nat) (a : Account)
    (ha : a.pnl = (KeeperLocal.acct e i).pnl) :
    (KeeperLocal.acct (KeeperLocal.setAcct e i a) i).pnl = (KeeperLocal.acct e i).pnl := by
  rw [KaniFK.acct_setAcct_eq]; split
  · exact ha
  · rfl

/-- `pay_fee_debt_from_capital` (`colada.rs:1319`) never changes the account's PnL. -/
theorem pay_fee_pnl (e : RiskEngine) (i : Nat) :
    (KeeperLocal.acct (KeeperLocal.pay_fee_debt_from_capital e i) i).pnl = (KeeperLocal.acct e i).pnl := by
  unfold KeeperLocal.pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · rw [acct_setAcct_pnl _ _ _ (by rfl)]
      unfold KeeperLocal.set_capital
      exact acct_setAcct_pnl _ _ _ (by rfl)
    · rfl
  · rfl

/-- **Goals.5, Test.4 (liveness of conversion).** For every engine state — whatever the open
    interest, the other accounts' positions and profits, and the haircut — the warmup settlement
    the crank runs on every visited account (`settle_warmup_to_capital`, `colada.rs:3490`, called
    at 1786) succeeds on a used slot holding matured profit and converts ALL of it: the account
    ends with zero PnL (its capital receives the haircut payout). No open position, no
    "all OI = 0" state and no admin action is needed for that progress. Hypotheses: the slot is
    in the slab (the crank only visits slots below `MAX_ACCOUNTS`); PnL is an `i128`; nothing is
    reserved; the warmup clock has run a full period (`elapsed ≥ T`; see the lane result for
    when the crank's own visits keep restarting it). -/
theorem crank_conversion_progress (M : Nat) (e : RiskEngine) (i : Nat) (hu : KeeperLocal.is_used M e i = true)
    (hi : i < e.accounts.size) (hpos : 0 < (KeeperLocal.acct e i).pnl) (h127 : (KeeperLocal.acct e i).pnl < 2 ^ 127)
    (hres : (KeeperLocal.acct e i).reserved_pnl = 0)
    (hel : e.params.warmup_period_slots ≤ u64_sat_sub e.current_slot (KeeperLocal.acct e i).warmup_started_at_slot) :
    ∃ e', KeeperLocal.settle_warmup_to_capital M e i = .ok e' ∧ (KeeperLocal.acct e' i).pnl = 0 := by
  rw [settle_warmup_split]
  simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false]
  have hl : warmLoss e i = e := by
    unfold warmLoss; simp only [show ¬ (KeeperLocal.acct e i).pnl < 0 by omega, ite_false]
  rw [hl]
  unfold warmProfit
  simp only [show (KeeperLocal.acct e i).pnl > 0 from hpos, ite_true]
  have hav : u128_sat_sub (KeeperLocal.acct e i).pnl.toNat (KeeperLocal.acct e i).reserved_pnl = (KeeperLocal.acct e i).pnl.toNat := by
    rw [hres]; unfold u128_sat_sub satU; split <;> (try split) <;> omega
  have hcap : KeeperLocal.warmup_cap_for e (KeeperLocal.acct e i).pnl.toNat (KeeperLocal.acct e i).warmup_slope_per_step
      (u64_sat_sub e.current_slot (KeeperLocal.acct e i).warmup_started_at_slot) = (KeeperLocal.acct e i).pnl.toNat := by
    unfold KeeperLocal.warmup_cap_for
    simp only [show ¬ (KeeperLocal.acct e i).pnl.toNat = 0 by omega, ite_false]
    rw [if_pos (Or.inr hel)]
  simp only [hav, hcap, Nat.min_self, show (KeeperLocal.acct e i).pnl.toNat > 0 by omega, ite_true]
  refine ⟨_, rfl, ?_⟩
  rw [acct_setAcct_pnl _ _ _ (by rfl), acct_setAcct_pnl _ _ _ (by rfl), pay_fee_pnl]
  unfold KeeperLocal.set_capital
  rw [acct_setAcct_pnl _ _ _ (by rfl)]
  show (KeeperLocal.acct (KeeperLocal.set_pnl e i _) i).pnl = 0
  unfold KeeperLocal.set_pnl
  rw [KaniFK.acct_setAcct_eq]
  simp only [hi, ite_true]
  omega

end ColadaEngine.Percolator.SB2x
