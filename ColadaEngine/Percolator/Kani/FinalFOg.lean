/-
  Harness 81 (`proof_execute_trade_margin_enforcement`, `kani.rs:4036`), first half: the money
  fields of every account through the after-commit phase of a trade whose two legs end with PnL 0,
  and the two accounts the commit writes.
-/
import ColadaEngine.Percolator.Kani.FinalFOf

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator

/-- Same parameters, and every account keeps its capital, PnL, position, entry price and fee
    credits. -/
def SameMF (e e' : RiskEngine) : Prop :=
  e'.params = e.params ∧ ∀ j, (Local.acc e' j).capital = (Local.acc e j).capital ∧
    (Local.acc e' j).pnl = (Local.acc e j).pnl ∧
    (Local.acc e' j).position_size = (Local.acc e j).position_size ∧
    (Local.acc e' j).entry_price = (Local.acc e j).entry_price ∧
    (Local.acc e' j).fee_credits = (Local.acc e j).fee_credits

theorem SameMF.refl (e : RiskEngine) : SameMF e e :=
  ⟨rfl, fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
theorem SameMF.trans {a b c : RiskEngine} (h1 : SameMF a b) (h2 : SameMF b c) : SameMF a c := by
  refine ⟨h2.1.trans h1.1, fun j => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1.2 j
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2.2 j
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem modAcc_sameMF {f : Account → Account} (hf : ∀ a, (f a).capital = a.capital ∧
    (f a).pnl = a.pnl ∧ (f a).position_size = a.position_size ∧
    (f a).entry_price = a.entry_price ∧ (f a).fee_credits = a.fee_credits) :
    SameMF e (Local.modAcc e i f) := by
  refine ⟨rfl, fun j => ?_⟩
  rw [acc_modAcc]; split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf _
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem update_warmup_slope_sameMF (h : Local.update_warmup_slope M e i = .ok e') :
    SameMF e e' := by
  unfold Local.update_warmup_slope at h
  split at h
  · cases h
  · cases h; exact modAcc_sameMF (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem restartWarmupIf_sameMF {b : Bool} (h : Local.restartWarmupIf M e i b = .ok e') :
    SameMF e e' := by
  unfold Local.restartWarmupIf at h
  split at h
  · exact update_warmup_slope_sameMF h
  · cases h; exact SameMF.refl _

/-- `colada.rs:3458`: the loss settlement of an account without a loss changes nothing. -/
theorem settle_loss_nonneg (hp : 0 ≤ (Local.acc e i).pnl) (h : settle_loss_only M e i = .ok e') :
    e' = e := by
  unfold settle_loss_only at h
  split at h
  · cases h
  · cases h; unfold settleLossCore; rw [if_neg (by omega)]

/-- `colada.rs:3490`: the profit conversion of an account with PnL 0 changes nothing. -/
theorem settle_warmup_zero (hp : (Local.acc e i).pnl = 0)
    (h : settle_warmup_to_capital M e i = .ok e') : e' = e := by
  obtain ⟨_, rfl⟩ := TradeInv.settle_warmup_core h
  have h1 : settleLossCore e i = e := by unfold settleLossCore; rw [if_neg (by omega)]
  rw [h1]; unfold warmupConvertCore; rw [if_neg (by omega)]

end

/-- **The after-commit phase of a trade whose legs end with PnL 0** (`colada.rs:3428–3449`)
    leaves every account's capital, PnL, position, entry price and fee credits as committed: the
    warmup restarts and slopes only move warmup fields, and neither the loss settlement nor the
    profit conversion has anything to do. -/
theorem tradeAfter_sameMF {M : Nat} {e e' : RiskEngine} {l u una lna : Nat} {g : TradeLegs}
    (hpu : (Local.acc e u).pnl = 0) (hpl : (Local.acc e l).pnl = 0)
    (h : tradeAfter M e l u g una lna = .ok e') : SameMF e e' := by
  unfold tradeAfter at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h8⟩ := h
  have s2 := (restartWarmupIf_sameMF h1).trans (restartWarmupIf_sameMF h2)
  have pu2 : (Local.acc e2 u).pnl = 0 := by rw [(s2.2 u).2.1, hpu]
  have pl2 : (Local.acc e2 l).pnl = 0 := by rw [(s2.2 l).2.1, hpl]
  obtain rfl := settle_loss_nonneg (by omega) h3
  obtain rfl := settle_loss_nonneg (by omega) h4
  obtain rfl := settle_warmup_zero pu2 h5
  obtain rfl := settle_warmup_zero pl2 h6
  exact s2.trans ((update_warmup_slope_sameMF h7).trans (update_warmup_slope_sameMF h8))

/-- **The commit writes exactly the two legs** (`colada.rs:3350–3416`): the user's capital (net of
    the fee), PnL, position and fee credits (raised by the fee), the LP's PnL and position, both
    entry prices at the oracle; the LP's capital and fee credits are untouched, the parameters
    too. -/
theorem tradeCommit_accs {e e' : RiskEngine} {l u o fee : Nat} {ou ol : Int} {g : TradeLegs}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (h : tradeCommit e l u o fee ou ol g = .ok e') :
    e'.params = e.params ∧
    (Local.acc e' u).capital = g.new_user_capital ∧ (Local.acc e' u).pnl = g.new_user_pnl ∧
    (Local.acc e' u).position_size = g.new_user_position ∧ (Local.acc e' u).entry_price = o ∧
    (Local.acc e' u).fee_credits =
      i128_sat_add (Local.acc e u).fee_credits (u128_as_i128 fee) ∧
    (Local.acc e' l).capital = (Local.acc e l).capital ∧ (Local.acc e' l).pnl = g.new_lp_pnl ∧
    (Local.acc e' l).position_size = g.new_lp_position ∧ (Local.acc e' l).entry_price = o ∧
    (Local.acc e' l).fee_credits = (Local.acc e l).fee_credits := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨oi, _, net, _, sa, _, rfl⟩ := h
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) u).capital = _; rw [acc_setAcc_ne (Ne.symm hul), acc_setAcc_self hu]
  · show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) u).pnl = _; rw [acc_setAcc_ne (Ne.symm hul), acc_setAcc_self hu]
  · show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) u).position_size = _; rw [acc_setAcc_ne (Ne.symm hul), acc_setAcc_self hu]
  · show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) u).entry_price = _; rw [acc_setAcc_ne (Ne.symm hul), acc_setAcc_self hu]
  · show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) u).fee_credits = _; rw [acc_setAcc_ne (Ne.symm hul), acc_setAcc_self hu]
  · show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) l).capital = _; rw [acc_setAcc_self (by simpa using hl)]
  · show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) l).pnl = _; rw [acc_setAcc_self (by simpa using hl)]
  · show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) l).position_size = _; rw [acc_setAcc_self (by simpa using hl)]
  · show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) l).entry_price = _; rw [acc_setAcc_self (by simpa using hl)]
  · show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) l).fee_credits = _; rw [acc_setAcc_self (by simpa using hl)]

end ColadaEngine.Percolator.FO
