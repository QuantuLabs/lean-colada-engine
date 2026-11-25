/-
  The tails of harnesses 146 and 147 after their `keeper_crank` step: from any state with the
  slab invariant, mark → loss settlement (146), and warmup conversion → withdrawal → insurance
  top-up (147) end with `c_tot + insurance ≤ vault`.
-/
import ColadaEngine.Percolator.Kani.FinalFOd

namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani ColadaEngine.Percolator.TradeInv

/-- The profit conversion core (`colada.rs:3515–3562`) never changes slot occupancy. -/
theorem warmupConvertCore_used (e : RiskEngine) (i : Nat) : (warmupConvertCore e i).used = e.used := by
  unfold warmupConvertCore
  dsimp only
  split
  · split
    · simp only [Local.modAcc, Local.setAcc, Local.set_pnl, Local.set_capital,
        Local.pay_fee_debt_from_capital]
      repeat' (first | rfl | split)
    · rfl
  · rfl

/-- `settle_warmup_to_capital` (`colada.rs:3490`) never changes slot occupancy. -/
theorem settle_warmup_used {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : settle_warmup_to_capital M e i = .ok e') : e'.used = e.used := by
  obtain ⟨_, rfl⟩ := settle_warmup_core h
  exact (warmupConvertCore_used _ i).trans (sameSlab_settleLossCore e i).1

/-- **Harness 146 after the crank** (`proof_lifecycle_trade_crash_settle_loss_conservation`,
    `kani.rs:7754`): from any state with the slab invariant, the user's mark settlement at any
    oracle price (the keeper copy the harness calls) followed by the loss settlement
    (`settle_loss_only`, `colada.rs:3458`) leaves `c_tot + insurance ≤ vault`: a crash loss is
    paid from the account's own capital and never from money owed to others.
    Hypotheses: `hs`, the slab invariant at the state after the crank (the harness asserts
    `canonical_inv` there); `hmax`, the `i128` type of the user's PnL. -/
theorem mark_loss_conserved {M : Nat} {e em el : RiskEngine} {u o : Nat} (hs : SlabInv M e)
    (hmax : (acct e u).pnl ≤ I128_MAX)
    (hm : Percolator.settle_mark_to_oracle M e u o = .ok em)
    (hl : settle_loss_only M em u = .ok el) : Conserved el ∧ conservationFast el = true := by
  rw [FS.keeper_settle_mark_eq] at hm
  have hu := (FS.settle_mark_shape hm).1
  have hcp := settle_mark_to_oracle_cp (cp_of_slab hs hu hmax) hm
  have hc := (settle_loss_only_conserved hcp.cons hl).cons
  exact ⟨hc, conservationFast_of_conserved hc⟩

/-- An insurance top-up (`colada.rs:3573`) from a state with the slab invariant ends conserved:
    it adds the same amount to the vault and to the insurance fund. -/
theorem slab_topup_conserved {M : Nat} {e e' : RiskEngine} {a : Nat} {b : Bool}
    (hs : SlabInv M e) (ht : top_up_insurance_fund e a = .ok (e', b)) :
    Conserved e' ∧ conservationFast e' = true := by
  have hc := (top_up_spec ht).2.2.2.2.2.2.2 hs.2.1
  exact ⟨hc, conservationFast_of_conserved hc⟩

/-- **Harness 147 after the closing trade** (`proof_lifecycle_trade_warmup_withdraw_topup_conservation`,
    `kani.rs:7813`), every step succeeding: the profit conversion of the user, a withdrawal of any
    amount at any oracle price, and an insurance top-up of any amount leave
    `c_tot + insurance ≤ vault` (Kani's final `conservation_fast_no_funding`).
    Hypotheses: `hs`, the slab invariant after the closing trade (`execute_trade_slab` gives it
    under `NoSat`; the harness asserts `canonical_inv` there; moving `current_slot`,
    `last_crank_slot`, `last_full_sweep_start_slot` keeps it); `hroom`, `pnl_pos_tot < 2^127`
    (the room of `settle_warmup_slab`); `hp`, the user's PnL is not negative (the harness's
    "real profit": a long closed above its entry); `hmax`, the `i128` type of the PnL. -/
theorem warmup_withdraw_topup_conserved {M : Nat} {e e1 e2 e3 : RiskEngine}
    {u amount now o a : Nat} {b : Bool} (hs : SlabInv M e) (hroom : e.pnl_pos_tot < 2 ^ 127)
    (hp : 0 ≤ (acct e u).pnl) (hw : settle_warmup_to_capital M e u = .ok e1)
    (hmax : (acct e1 u).pnl ≤ I128_MAX) (hwd : withdraw M e1 u amount now o = .ok e2)
    (ht : top_up_insurance_fund e2 a = .ok (e3, b)) :
    Conserved e3 ∧ conservationFast e3 = true := by
  obtain ⟨hs1, -, -⟩ := settle_warmup_slab hs hroom hp hw
  have hu : is_used M e1 u = true := by
    have := (settle_warmup_core hw).1
    unfold is_used at this ⊢; rw [settle_warmup_used hw]; exact this
  have hcp := cp_of_slab hs1 hu hmax
  have hc2 := withdraw_conserved hcp.cons hcp.pp hwd
  have hc := (top_up_spec ht).2.2.2.2.2.2.2 hc2
  exact ⟨hc, conservationFast_of_conserved hc⟩

end ColadaEngine.Percolator.FO
