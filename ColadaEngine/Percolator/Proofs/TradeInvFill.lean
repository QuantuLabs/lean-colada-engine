/-
  `execute_trade` end to end (`colada.rs:2978–3449`): while no `u128` sum saturates (`NoSat`), a
  successful trade keeps the slab invariant, hence conservation.
-/
import ColadaEngine.Percolator.Proofs.TradeInvAfter

namespace ColadaEngine.Percolator.TradeInv
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani

/-- **`NoSat`: no `u128` sum of the trade saturates.** For a fill of `x` at `px` against the
    oracle `o`, starting from `e`:
    `oi` — the open interest has room for two maximal positions (`MAX_POSITION_ABS`,
    `colada.rs:3146`), checkable on the input;
    `settle` — `pnl_pos_tot ≤ 2^127` before each PnL write of the settlement phase (funding of
    both sides, mark of both sides, `colada.rs:3079–3110`);
    `fill` — after settlement, the positive-PnL total plus the positive parts of the two new
    PnL stays below `2^127` (`colada.rs:3186–3194`). -/
structure NoSat (M : Nat) (e : RiskEngine) (l u now o px : Nat) (x : Int) : Prop where
  oi : e.total_open_interest + 2 * MAX_POSITION_ABS ≤ U128_MAX
  settle : ∀ e1 e2 e3, Local.touch_account M e u = .ok e1 → Local.touch_account M e1 l = .ok e2 →
    Local.settle_mark_to_oracle M e2 u o = .ok e3 →
    e.pnl_pos_tot ≤ 2 ^ 127 ∧ e1.pnl_pos_tot ≤ 2 ^ 127 ∧ e2.pnl_pos_tot ≤ 2 ^ 127 ∧
      e3.pnl_pos_tot ≤ 2 ^ 127
  fill : ∀ es una lna fee g, tradeSettle M e l u now o = .ok (es, una, lna) →
    tradeLegs (Local.acc es u) (Local.acc es l) o px fee x = .ok g →
    es.pnl_pos_tot + clamp_pos_i128 g.new_user_pnl + clamp_pos_i128 g.new_lp_pnl < 2 ^ 127

theorem chkI_range {x y : Int} (h : chkI 128 x = some y) : I128_MIN ≤ y ∧ y ≤ I128_MAX := by
  unfold chkI at h
  split at h
  · cases h; unfold I128_MIN I128_MAX; omega
  · cases h

/-- The two PnL a fill computes are `i128` values (checked add and sub, `colada.rs:3160–3175`). -/
theorem tradeLegs_pnl_range {user lp : Account} {o p fee : Nat} {x : Int} {g : TradeLegs}
    (h : tradeLegs user lp o p fee x = .ok g) :
    I128_MIN ≤ g.new_user_pnl ∧ I128_MIN ≤ g.new_lp_pnl := by
  unfold tradeLegs at h
  simp only [ex_bind_ok, okOr_ok] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, _, _, nu, hnu, nl, hnl, _, _, rfl⟩ := h
  unfold i128_checked_add at hnu; unfold i128_checked_sub at hnl
  exact ⟨(chkI_range hnu).1, (chkI_range hnl).1⟩

theorem ne_min_of_abs_le {v : Int} (h : saturating_abs_i128 v ≤ (MAX_POSITION_ABS : Int)) :
    v ≠ I128_MIN := by
  intro hv; rw [hv] at h; unfold saturating_abs_i128 at h; rw [if_pos rfl] at h
  unfold I128_MAX MAX_POSITION_ABS at h; omega

theorem tradeCommit_ppt {e e' : RiskEngine} {l u o fee : Nat} {ou ol : Int} {g : TradeLegs}
    (h : tradeCommit e l u o fee ou ol g = .ok e') :
    e'.pnl_pos_tot = projectPnlPosTot e.pnl_pos_tot (Local.posPart (Local.acc e u).pnl)
      (Local.posPart g.new_user_pnl) (Local.posPart (Local.acc e l).pnl)
      (Local.posPart g.new_lp_pnl) := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  rfl

theorem tradeCommit_pnl {e e' : RiskEngine} {l u o fee : Nat} {ou ol : Int} {g : TradeLegs}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (h : tradeCommit e l u o fee ou ol g = .ok e') :
    (Local.acc e' u).pnl = g.new_user_pnl ∧ (Local.acc e' l).pnl = g.new_lp_pnl := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) u).pnl = _
    rw [acc_setAcc_ne (Ne.symm hul), acc_setAcc_self hu]
  · show (Local.acc (Local.setAcc (Local.setAcc e u _) l _) l).pnl = _
    rw [acc_setAcc_self (by simpa using hl)]

theorem tradeChecks_used {M : Nat} {e : RiskEngine} {l u now o : Nat} {size : Int}
    (h : tradeChecks M e l u now o size = .ok ()) :
    is_used M e l = true ∧ is_used M e u = true ∧ (Local.acc e u).is_user = true := by
  unfold tradeChecks at h
  obtain ⟨_, _, h⟩ := ex_bind_ok.mp h
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i h3
  simp only [not_or, Bool.not_eq_false] at h1 h3
  rw [← tl_is_used_eq]; exact ⟨h1.1, h1.2, h3⟩

/-- **A fill keeps the slab invariant** (`colada.rs:3076–3449`, model `tradeFill`): settlement of
    both sides, the commit of the legs and the fee, then loss settlement, profit conversion and
    warmup updates; every aggregate stays the exact sum over the used slots and the vault still
    covers capital plus insurance.
    Hypotheses: `hinv` — the slab invariant before; `hl`, `hu`, `hul`, `hlp`, `hus` — the checks
    of `execute_trade` (`colada.rs:2995–3016`: both slots used, distinct, an LP and a user);
    `hpos` — neither trader's position is `i128::MIN` (`PerAccountInv` PA2; every position write
    is bounded by `MAX_POSITION_ABS`, `colada.rs:3146`); `hns` — `NoSat`. -/
theorem tradeFill_slab {M : Nat} {e e' : RiskEngine} {l u now o px : Nat} {x : Int}
    (hinv : SlabInv M e) (hl : is_used M e l = true) (hu : is_used M e u = true) (hul : u ≠ l)
    (hlp : (Local.acc e l).is_lp = true) (hus : (Local.acc e u).is_user = true)
    (hpos : (acct e u).position_size ≠ I128_MIN ∧ (acct e l).position_size ≠ I128_MIN)
    (hns : NoSat M e l u now o px x)
    (h : tradeFill M e l u now o px x = .ok e') : SlabInv M e' := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨es, una, lna⟩, hs, fee, _, g, hg, _, _, ec, hc, ha⟩ := h
  have sp := tradeSettle_samePos hs
  have sk := tradeSettle_sameKind hs
  have hinvS := tradeSettle_slab hinv hns.settle hs
  have huS : is_used M es u = true := by unfold is_used; rw [sk.1]; exact hu
  have hlS : is_used M es l = true := by unfold is_used; rw [sk.1]; exact hl
  have hszu : u < es.accounts.size := by rw [hinvS.2.2.2.1]; exact is_used_lt huS
  have hszl : l < es.accounts.size := by rw [hinvS.2.2.2.1]; exact is_used_lt hlS
  have hlpS : (acct es l).is_lp = true := by
    rw [← tl_acc_eq]; unfold Account.is_lp at hlp ⊢; rw [sk.2 l]; exact hlp
  have hnlpS : (acct es u).is_lp = false := by
    have hk := sk.2 u
    rw [← tl_acc_eq]
    simp [Account.is_lp, Account.is_user, AccountKind.as_u8, hk] at hus ⊢
    omega
  obtain ⟨_, _, hbu, hbl, _⟩ := tradeLegs_ok hg
  have hcap := tradeLegs_capital hg
  rw [tl_acc_eq] at hcap
  have hnu := ne_min_of_abs_le hbu
  have hnl := ne_min_of_abs_le hbl
  have hau := sat_abs_toNat hnu
  have hal := sat_abs_toNat hnl
  have hfill := hns.fill es una lna fee g hs hg
  have hpu : (acct es u).position_size ≠ I128_MIN := by
    rw [← tl_acc_eq, sp.pos u, tl_acc_eq]; exact hpos.1
  have hpl : (acct es l).position_size ≠ I128_MIN := by
    rw [← tl_acc_eq, sp.pos l, tl_acc_eq]; exact hpos.2
  have hc' := hc
  rw [← sp.pos u, ← sp.pos l, tl_acc_eq] at hc'
  have hinvC := tradeCommit_slab hinvS huS hlS hul hlpS hnlpS hcap hpu hpl hnu hnl
    (by unfold U128_MAX; omega)
    (by rw [sp.oi]; have := hns.oi; unfold MAX_POSITION_ABS at this hbu hbl; omega) hc'
  obtain ⟨_, hpp2⟩ := pair_le_aggregates hinvS.1 huS hlS hul
  have hppC := tradeCommit_ppt hc
  have hex := projectPnlPosTot_exact (T := es.pnl_pos_tot)
    (b := Local.posPart g.new_user_pnl) (d := Local.posPart g.new_lp_pnl)
    (a := Local.posPart (Local.acc es u).pnl) (c := Local.posPart (Local.acc es l).pnl)
    (by simp only [posPart_eq_clamp, tl_acc_eq]; exact hpp2)
    (by simp only [posPart_eq_clamp]; unfold U128_MAX; omega)
  have hroomC : ec.pnl_pos_tot < 2 ^ 127 := by
    rw [hppC]; simp only [posPart_eq_clamp] at hex hfill ⊢; omega
  obtain ⟨hcu, hcl⟩ := tradeCommit_pnl hul hszu hszl hc
  obtain ⟨hru, hrl⟩ := tradeLegs_pnl_range hg
  exact tradeAfter_slab hinvC hul hroomC (by rw [← tl_acc_eq, hcu]; exact hru)
    (by rw [← tl_acc_eq, hcl]; exact hrl) ha

/-- **`execute_trade` keeps the slab invariant** (`colada.rs:2978`): a successful trade — no fill
    or a fill — leaves every aggregate the exact sum over the used slots, the free list intact and
    the vault covering capital plus insurance.
    Hypotheses: `hinv` — the slab invariant before; `hpos` — PA2 for the two traders (see
    `tradeFill_slab`); `hns` — `NoSat` for the fill the matcher returns, on the engine after the
    slot update (`colada.rs:2990`). -/
theorem execute_trade_slab {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (hinv : SlabInv M e)
    (hpos : (acct e u).position_size ≠ I128_MIN ∧ (acct e l).position_size ≠ I128_MIN)
    (hns : ∀ ex : TradeExecution, matcher (Local.acc e l).matcher_program
      (Local.acc e l).matcher_context (Local.acc e l).account_id o size = .ok ex →
      NoSat M { e with current_slot := now } l u now o ex.price ex.size)
    (h : execute_trade M matcher e l u now o size = .ok e') : SlabInv M e' := by
  have hinv1 : SlabInv M { e with current_slot := now } := hinv
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, hx, b, hb, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  obtain ⟨_, _, hul, hlp⟩ := tradeChecks_ok hc
  obtain ⟨hl, hu, hus⟩ := tradeChecks_used hc
  cases b with
  | false =>
    simp only [Bool.not_false, ite_true] at h
    cases h
    exact hinv1
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    exact tradeFill_slab hinv1 hl hu hul hlp hus hpos (hns x hx) h

/-- **`execute_trade` conserves money** (`colada.rs:2978`): after a successful trade the vault
    still covers all capital plus the insurance fund. Same hypotheses as `execute_trade_slab`. -/
theorem execute_trade_conserved {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int} (hinv : SlabInv M e)
    (hpos : (acct e u).position_size ≠ I128_MIN ∧ (acct e l).position_size ≠ I128_MIN)
    (hns : ∀ ex : TradeExecution, matcher (Local.acc e l).matcher_program
      (Local.acc e l).matcher_context (Local.acc e l).account_id o size = .ok ex →
      NoSat M { e with current_slot := now } l u now o ex.price ex.size)
    (h : execute_trade M matcher e l u now o size = .ok e') : Conserved e' :=
  (execute_trade_slab hinv hpos hns h).2.1

end ColadaEngine.Percolator.TradeInv
