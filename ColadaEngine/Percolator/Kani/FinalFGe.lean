/-
  Conservation of a whole `execute_trade` (`colada.rs:2978`): `tradeSettle_cp2`,
  `tradeCommit_cp2` (`Kani/FinalFGc.lean`) and `tradeAfter_cp2` (`Kani/FinalFGd.lean`) chained,
  with `tradeLegs_capital` (`Proofs/Trading.lean`) and `tradeCommit_pnl` (`Kani/Part3R2.lean`).
  See `docs/scope/fg.md`.
-/
import ColadaEngine.Percolator.Kani.FinalFGd
import ColadaEngine.Percolator.Kani.Part3R2

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator ColadaEngine.Percolator.Local

section trade
variable {M : Nat} {e e' : RiskEngine}

/-- Both new PnL values of a fill are `i128` values (checked additions, `colada.rs:3170–3177`). -/
theorem tradeLegs_pnl_max {user lp : Account} {o p fee : Nat} {x : Int} {g : TradeLegs}
    (h : tradeLegs user lp o p fee x = .ok g) :
    g.new_user_pnl ≤ I128_MAX ∧ g.new_lp_pnl ≤ I128_MAX := by
  unfold tradeLegs at h
  simp only [ex_bind_ok, okOr_ok] at h
  obtain ⟨nu, _, nl, _, h⟩ := h
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, t, _, pu, hpu, pl, hpl, c, _, rfl⟩ := h
  exact ⟨chkI_le hpu, chkI_le hpl⟩

/-- When both sides' positive PnL are counted in `pnl_pos_tot` before the commit and the commit's
    additions fit a `u128` (`pnl_pos_tot + max(new_user_pnl, 0) + max(new_lp_pnl, 0) < 2^128`),
    both NEW positive PnL are counted after it: the commit's `pnl_pos_tot` update
    (`colada.rs:3368–3375`) is then exact. -/
theorem tradeCommit_counted {l u o fee : Nat} {ou ol : Int} {g : TradeLegs}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (hpair : posPart (acc e u).pnl + posPart (acc e l).pnl ≤ e.pnl_pos_tot)
    (hroom : e.pnl_pos_tot + posPart g.new_user_pnl + posPart g.new_lp_pnl < 2 ^ 128)
    (h : tradeCommit e l u o fee ou ol g = .ok e') :
    posPart (acc e' u).pnl + posPart (acc e' l).pnl ≤ e'.pnl_pos_tot := by
  have hp := tradeCommit_pnl hul hu hl h
  rw [hp.1, hp.2.1]
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨oi, _, net, _, sa, _, rfl⟩ := h
  show _ ≤ projectPnlPosTot e.pnl_pos_tot (posPart (acc e u).pnl) (posPart g.new_user_pnl)
    (posPart (acc e l).pnl) (posPart g.new_lp_pnl)
  unfold projectPnlPosTot u128_sat_sub u128_sat_add satU
  split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    (try split) <;> (try split) <;> omega

/-- The fill's own bookkeeping hypothesis: after this fill's commit (`colada.rs:3350–3375`),
    the user's and the LP's positive PnL are disjoint parts of `pnl_pos_tot`. It is the
    two-account restriction of `canonical_inv`'s `pnl_pos_tot = Σ max(pnl, 0)` at that point. -/
def CommitCounted (M : Nat) (e : RiskEngine) (l u now o p : Nat) (x : Int) : Prop :=
  ∀ es una lna fee g ec, tradeSettle M e l u now o = .ok (es, una, lna) →
    tradeFee es.params.trading_fee_bps p x = .ok fee →
    tradeLegs (acc es u) (acc es l) o p fee x = .ok g →
    tradeCommit es l u o fee (acc e u).position_size (acc e l).position_size g = .ok ec →
    posPart (acc ec u).pnl + posPart (acc ec l).pnl ≤ ec.pnl_pos_tot

/-- A validated fill keeps `CP2`: the vault still covers all capital plus insurance, and both
    traded accounts' capital stay inside `c_tot`. Kept hypothesis: `CommitCounted`. -/
theorem tradeFill_cp2 {l u now o p : Nat} {x : Int} (hc : CP2 e u l)
    (hpp : CommitCounted M e l u now o p x)
    (h : tradeFill M e l u now o p x = .ok e') : CP2 e' u l := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨es, una, lna⟩, h2, fee, hf, g, hg, _, _, ec, h3, h4⟩ := h
  have cs := tradeSettle_cp2 hc h2
  have cc := tradeCommit_cp2 cs (ColadaEngine.Percolator.tradeLegs_capital hg) h3
  have hp := tradeCommit_pnl cs.ne cs.hu cs.hl h3
  have hm := tradeLegs_pnl_max hg
  exact tradeAfter_cp2 cc (hpp es una lna fee g ec h2 hf hg h3) (by rw [hp.1]; exact hm.1)
    (by rw [hp.2.1]; exact hm.2) h4

/-- `execute_trade` never creates money: for every engine whose vault covers all capital plus
    insurance and whose `c_tot` contains the user's and the LP's capital (true when
    `c_tot = Σ capital`, `canonical_inv`), every matcher, size, price and slot, a successful
    trade leaves `c_tot + insurance ≤ vault` and both accounts' capital inside `c_tot`.
    Hypotheses: the slab has `MAX_ACCOUNTS` slots (`accounts.size = M`, the engine's array
    type) and the vault is a `u128`; kept: `CommitCounted` for the fill the matcher returns.
    `user ≠ LP` is not assumed: `tradeChecks` refuses it (`colada.rs:3001–3007`). -/
theorem execute_trade_conserved {matcher : MatchingEngine} {l u now o : Nat} {size : Int}
    (hcons : e.c_tot + e.insurance_fund.balance ≤ e.vault) (hv : e.vault < 2 ^ 128)
    (hsz : e.accounts.size = M) (hpair : (acc e u).capital + (acc e l).capital ≤ e.c_tot)
    (hpp : ∀ p x, CommitCounted M { e with current_slot := now } l u now o p x)
    (h : execute_trade M matcher e l u now o size = .ok e') :
    e'.c_tot + e'.insurance_fund.balance ≤ e'.vault ∧
    (acc e' u).capital + (acc e' l).capital ≤ e'.c_tot := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hck, x, _, b, _, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  obtain ⟨hlM, huM, hul, _⟩ := tradeChecks_ok hck
  have c1 : CP2 { e with current_slot := now } u l :=
    ⟨hul, by show u < e.accounts.size; omega, by show l < e.accounts.size; omega, hcons, hv, hpair⟩
  have hres : CP2 e' u l := by
    cases b with
    | false => simp only [Bool.not_false, ite_true] at h; cases h; exact c1
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
      exact tradeFill_cp2 c1 (hpp _ _) h
  exact ⟨hres.cons, hres.pair⟩

end trade

end ColadaEngine.Percolator.Kani
