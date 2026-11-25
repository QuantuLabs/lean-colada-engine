/-
  `TradeReserveOk` is necessary: a fill after which both traders satisfy the per-account
  invariant had each reserve covered by the PnL its commit wrote.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon13

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

/-- **A fill that leaves both traders' reserves covered had them covered at the commit**
    (`colada.rs:3076–3449`): if after a successful fill both traders satisfy the per-account
    invariant (Kani's PA1, `kani.rs:388`, among others), then the fill that actually took place —
    its settlement `es` and its legs `g` — wrote, for each trader, a PnL whose positive part covers
    the trader's `reserved_pnl`. With `tradeFill_pa` this makes `TradeReserveOk` the exact
    condition for PA1 of the traders after the fill: no weaker hypothesis on the reserve suffices.
    Hypotheses: `hinv` the slab invariant before (its length is `M`); `hl`, `hu` both traders'
    slots are used and `hul` they differ (`colada.rs:2995`, checked by the trade). -/
theorem tradeFill_reserve_necessary {M : Nat} {e e' : RiskEngine} {l u now o px : Nat} {x : Int}
    (hinv : SlabInv M e) (hl : is_used M e l = true) (hu : is_used M e u = true) (hul : u ≠ l)
    (h : tradeFill M e l u now o px x = .ok e')
    (hpu : PerAcct (Local.acc e' u)) (hpl : PerAcct (Local.acc e' l)) :
    ∃ es una lna fee g, tradeSettle M e l u now o = .ok (es, una, lna) ∧
      tradeLegs (Local.acc es u) (Local.acc es l) o px fee x = .ok g ∧
      (acct e u).reserved_pnl ≤ clamp_pos_i128 g.new_user_pnl ∧
      (acct e l).reserved_pnl ≤ clamp_pos_i128 g.new_lp_pnl := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨es, una, lna⟩, hs, fee, _, g, hg, _, _, ec, hc, ha⟩ := h
  refine ⟨es, una, lna, fee, g, hs, hg, ?_⟩
  have rs := tradeSettle_sameRes hs
  have rc := tradeCommit_sameRes hc
  have ra := tradeAfter_sameRes ha
  have hszu : u < es.accounts.size := by rw [rs.size, hinv.2.2.2.1]; exact is_used_lt hu
  have hszl : l < es.accounts.size := by rw [rs.size, hinv.2.2.2.1]; exact is_used_lt hl
  obtain ⟨hcu, hcl⟩ := TradeInv.tradeCommit_pnl hul hszu hszl hc
  obtain ⟨hgu, hgl⟩ := tradeLegs_pnl_bounds hg
  obtain ⟨qu, ql⟩ := tradeAfter_pnl_le hul (by rw [rc.size]; exact hszu)
    (by rw [rc.size]; exact hszl) (by rw [hcu]; exact hgu) (by rw [hcl]; exact hgl) ha
  have eu : (acct e u).reserved_pnl = (Local.acc e' u).reserved_pnl := by
    rw [ra.res, rc.res, rs.res, Kani.tl_acc_eq]
  have el : (acct e l).reserved_pnl = (Local.acc e' l).reserved_pnl := by
    rw [ra.res, rc.res, rs.res, Kani.tl_acc_eq]
  have pu := hpu.1
  have pl := hpl.1
  rw [hcu] at qu
  rw [hcl] at ql
  rw [eu, el]
  unfold clamp_pos_i128 at pu pl ⊢
  constructor
  · split at pu <;> split <;> omega
  · split at pl <;> split <;> omega

end ColadaEngine.Percolator.TradeCanon
