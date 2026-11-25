/-
  `execute_trade` (`colada.rs:2978`) keeps Kani's `canonical_inv` (`kani.rs:441`, `CanonInv`):
  the per-account part, then the whole invariant.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon3
import ColadaEngine.Percolator.Kani.Part1P3c

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

/-- The after-commit phase (`colada.rs:3428–3449`) leaves both traders satisfying `PerAcct`.
    Hypotheses: `hul` — two distinct slots (`colada.rs:2999`); `hu`, `hl` — both inside the slab
    (used slots, `RiskEngine.WF`); `hru`, `hrl` — each trader's reserve is covered by the PnL the
    commit wrote (`TradeReserveOk`); `hbu`, `hbl` — those PnL are `i128` values (the checked
    arithmetic of `colada.rs:3160–3175`); `hpu`, `hpl` — the positions are not `i128::MIN` (the
    commit bounds them by `MAX_POSITION_ABS`, `colada.rs:3146`). -/
theorem tradeAfter_pa {M : Nat} {e e' : RiskEngine} {l u una lna : Nat} {g : TradeLegs}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (hru : (Local.acc e u).reserved_pnl ≤ clamp_pos_i128 (Local.acc e u).pnl)
    (hrl : (Local.acc e l).reserved_pnl ≤ clamp_pos_i128 (Local.acc e l).pnl)
    (hbu : I128_MIN ≤ (Local.acc e u).pnl ∧ (Local.acc e u).pnl ≤ I128_MAX)
    (hbl : I128_MIN ≤ (Local.acc e l).pnl ∧ (Local.acc e l).pnl ≤ I128_MAX)
    (hpu : (Local.acc e u).position_size ≠ I128_MIN) (hpl : (Local.acc e l).position_size ≠ I128_MIN)
    (h : tradeAfter M e l u g una lna = .ok e') :
    PerAcct (Local.acc e' u) ∧ PerAcct (Local.acc e' l) := by
  unfold tradeAfter at h; simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  exact ⟨after_side hul hu hru hbu.1 hbu.2 hpu (Or.inl h1) (Or.inr h2) (Or.inl ⟨h3, h4⟩)
      (Or.inl ⟨h5, h6⟩) (Or.inl ⟨h7, h⟩),
    after_side (Ne.symm hul) hl hrl hbl.1 hbl.2 hpl (Or.inr h1) (Or.inl h2) (Or.inr ⟨h3, h4⟩)
      (Or.inr ⟨h5, h6⟩) (Or.inr ⟨h7, h⟩)⟩

/-- **`TradeReserveOk`: the fill's PnL covers each trader's reserve.** For the fill of `x` at `px`
    against the oracle `o`, starting from `e`: after settlement (`es`) and the legs (`g`,
    `colada.rs:3136–3184`), each trader's `reserved_pnl` is at most the positive part of the PnL
    the commit writes. The trade never writes `reserved_pnl` (`tradeSettle_sameRes`,
    `tradeCommit_sameRes`, `tradeAfter_sameRes`), so this is Kani's PA1 (`kani.rs:388`) for the
    PnL after the commit; `tradeReserveOk_of_zero` discharges it when both reserves are 0. -/
def TradeReserveOk (M : Nat) (e : RiskEngine) (l u now o px : Nat) (x : Int) : Prop :=
  ∀ es una lna fee g, tradeSettle M e l u now o = .ok (es, una, lna) →
    tradeLegs (Local.acc es u) (Local.acc es l) o px fee x = .ok g →
    (acct e u).reserved_pnl ≤ clamp_pos_i128 g.new_user_pnl ∧
      (acct e l).reserved_pnl ≤ clamp_pos_i128 g.new_lp_pnl

/-- With no reserve on either trader (the case of every Kani trade harness) `TradeReserveOk`
    holds for every fill. -/
theorem tradeReserveOk_of_zero {M : Nat} {e : RiskEngine} {l u now o px : Nat} {x : Int}
    (hu : (acct e u).reserved_pnl = 0) (hl : (acct e l).reserved_pnl = 0) :
    TradeReserveOk M e l u now o px x := by
  intro _ _ _ _ _ _ _
  rw [hu, hl]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem tradeLegs_pnl_bounds {user lp : Account} {o p fee : Nat} {x : Int} {g : TradeLegs}
    (h : tradeLegs user lp o p fee x = .ok g) :
    (I128_MIN ≤ g.new_user_pnl ∧ g.new_user_pnl ≤ I128_MAX) ∧
      (I128_MIN ≤ g.new_lp_pnl ∧ g.new_lp_pnl ≤ I128_MAX) := by
  unfold tradeLegs at h
  simp only [ex_bind_ok, okOr_ok] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, _, _, nu, hnu, nl, hnl, _, _, rfl⟩ := h
  unfold i128_checked_add at hnu; unfold i128_checked_sub at hnl
  exact ⟨TradeInv.chkI_range hnu, TradeInv.chkI_range hnl⟩

/-- A fill (`colada.rs:3076–3449`) leaves both traders satisfying `PerAcct`, under
    `TradeReserveOk`. Hypotheses: `hinv` — the slab invariant (for the slab length); `hl`, `hu`,
    `hul` — the checks of `colada.rs:2995–2999`. -/
theorem tradeFill_pa {M : Nat} {e e' : RiskEngine} {l u now o px : Nat} {x : Int}
    (hinv : SlabInv M e) (hl : is_used M e l = true) (hu : is_used M e u = true) (hul : u ≠ l)
    (hres : TradeReserveOk M e l u now o px x)
    (h : tradeFill M e l u now o px x = .ok e') :
    PerAcct (Local.acc e' u) ∧ PerAcct (Local.acc e' l) := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨es, una, lna⟩, hs, fee, _, g, hg, _, _, ec, hc, ha⟩ := h
  have rs := tradeSettle_sameRes hs
  have rc := tradeCommit_sameRes hc
  have hszu : u < es.accounts.size := by rw [rs.size, hinv.2.2.2.1]; exact is_used_lt hu
  have hszl : l < es.accounts.size := by rw [rs.size, hinv.2.2.2.1]; exact is_used_lt hl
  obtain ⟨hcu, hcl⟩ := TradeInv.tradeCommit_pnl hul hszu hszl hc
  obtain ⟨_, hpu, hpl, _, _⟩ := tradeCommit_pos hul hszu hszl hc
  obtain ⟨_, _, hbu, hbl, _⟩ := tradeLegs_ok hg
  obtain ⟨hru, hrl⟩ := hres es una lna fee g hs hg
  obtain ⟨hgu, hgl⟩ := tradeLegs_pnl_bounds hg
  have hru' : (Local.acc ec u).reserved_pnl ≤ clamp_pos_i128 (Local.acc ec u).pnl := by
    rw [rc.res, rs.res, hcu, Kani.tl_acc_eq]; exact hru
  have hrl' : (Local.acc ec l).reserved_pnl ≤ clamp_pos_i128 (Local.acc ec l).pnl := by
    rw [rc.res, rs.res, hcl, Kani.tl_acc_eq]; exact hrl
  exact tradeAfter_pa hul (by rw [rc.size]; exact hszu) (by rw [rc.size]; exact hszl) hru' hrl'
    (by rw [hcu]; exact hgu) (by rw [hcl]; exact hgl)
    (by rw [hpu]; exact TradeInv.ne_min_of_abs_le hbu)
    (by rw [hpl]; exact TradeInv.ne_min_of_abs_le hbl) ha

end ColadaEngine.Percolator.TradeCanon
