/-
  Kani harness 96 (`tests/kani.rs:4696` `proof_trade_creates_funding_settled_positions`) restated
  for every engine and every value, on the trading model (`Percolator/Trading.lean`, wt/i).
-/
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.Kani.Q7
open ColadaEngine.Percolator ColadaEngine.Percolator.Local

/-- `e'` has the same global funding index, the same slab size and the same funding snapshot in
    every slot as `e`. -/
structure SameFund (e e' : RiskEngine) : Prop where
  fi : e'.funding_index_qpb_e6 = e.funding_index_qpb_e6
  size : e'.accounts.size = e.accounts.size
  snap : ∀ j, (acc e' j).funding_index = (acc e j).funding_index

theorem SameFund.refl (e : RiskEngine) : SameFund e e := ⟨rfl, rfl, fun _ => rfl⟩
theorem SameFund.trans {a b c : RiskEngine} (h1 : SameFund a b) (h2 : SameFund b c) :
    SameFund a c :=
  ⟨h2.fi.trans h1.fi, h2.size.trans h1.size, fun j => (h2.snap j).trans (h1.snap j)⟩

/-- Slot `i` has taken the current global funding snapshot. -/
def Settled (e : RiskEngine) (i : Nat) : Prop := (acc e i).funding_index = e.funding_index_qpb_e6

theorem SameFund.settled {e e' : RiskEngine} {i : Nat} (h : SameFund e e') (hs : Settled e i) :
    Settled e' i := by
  unfold Settled; rw [h.snap, h.fi]; exact hs

section
variable {e : RiskEngine} {i : Nat}

theorem modAcc_sameFund {f : Account → Account} (hf : ∀ a, (f a).funding_index = a.funding_index) :
    SameFund e (modAcc e i f) := by
  refine ⟨rfl, by simp, fun j => ?_⟩
  rw [acc_modAcc]; split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf _
  · rfl

theorem set_pnl_sameFund {p : Int} : SameFund e (set_pnl e i p) := by
  refine ⟨rfl, by simp [set_pnl], fun j => ?_⟩
  unfold set_pnl; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl

theorem set_capital_sameFund {c : Nat} : SameFund e (set_capital e i c) := by
  refine ⟨rfl, by simp [set_capital], fun j => ?_⟩
  unfold set_capital; dsimp only; rw [acc_modAcc]
  by_cases hb : i = j ∧ i < e.accounts.size
  · obtain ⟨rfl, hb2⟩ := hb
    simp only [hb2, and_self, ite_true]; rfl
  · simp only [hb, ite_false]; rfl

theorem creditInsurance_sameFund {p : Nat} : SameFund e (creditInsurance e p) :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem pay_fee_debt_sameFund : SameFund e (pay_fee_debt_from_capital e i) := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · exact (set_capital_sameFund.trans creditInsurance_sameFund).trans
        (modAcc_sameFund fun _ => rfl)
    · exact SameFund.refl _
  · exact SameFund.refl _

theorem lossPayStep_sameFund : SameFund e (lossPayStep e i) := by
  unfold lossPayStep; dsimp only
  split
  · exact set_capital_sameFund.trans set_pnl_sameFund
  · exact SameFund.refl _

theorem settleLossCore_sameFund : SameFund e (settleLossCore e i) := by
  unfold settleLossCore; dsimp only
  split
  · split
    · exact lossPayStep_sameFund.trans set_pnl_sameFund
    · exact lossPayStep_sameFund
  · exact SameFund.refl _

theorem warmupConvertCore_sameFund : SameFund e (warmupConvertCore e i) := by
  unfold warmupConvertCore; dsimp only
  split
  · refine SameFund.trans (SameFund.trans ?_ (modAcc_sameFund ?_)) (modAcc_sameFund ?_)
    rotate_left; (intro _; rfl); (intro _; rfl)
    split
    · exact (set_pnl_sameFund.trans set_capital_sameFund).trans pay_fee_debt_sameFund
    · exact SameFund.refl _
  · exact SameFund.refl _

end

section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem update_warmup_slope_sameFund (h : update_warmup_slope M e i = .ok e') : SameFund e e' := by
  unfold update_warmup_slope at h
  split at h
  · cases h
  · cases h; exact modAcc_sameFund fun _ => rfl

theorem restartWarmupIf_sameFund {b : Bool} (h : restartWarmupIf M e i b = .ok e') :
    SameFund e e' := by
  unfold restartWarmupIf at h
  split at h
  · exact update_warmup_slope_sameFund h
  · cases h; exact SameFund.refl _

theorem settle_loss_only_sameFund (h : settle_loss_only M e i = .ok e') : SameFund e e' := by
  unfold settle_loss_only at h
  split at h
  · cases h
  · cases h; exact settleLossCore_sameFund

theorem settle_warmup_to_capital_sameFund (h : settle_warmup_to_capital M e i = .ok e') :
    SameFund e e' := by
  rw [settle_warmup_to_capital_eq h]
  exact settleLossCore_sameFund.trans warmupConvertCore_sameFund

theorem settle_mark_to_oracle_sameFund {o : Nat} (h : settle_mark_to_oracle M e i o = .ok e') :
    SameFund e e' := by
  unfold settle_mark_to_oracle at h
  split at h
  · cases h
  split at h
  · cases h; exact modAcc_sameFund fun _ => rfl
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact set_pnl_sameFund.trans (modAcc_sameFund fun _ => rfl)

theorem maintenanceFeeCharge_sameFund {now dt : Nat} :
    SameFund e (maintenanceFeeCharge e i now dt).1 := by
  unfold maintenanceFeeCharge; dsimp only
  have h0 : SameFund e (modAcc e i fun a =>
      { a with last_fee_slot := now,
               fee_credits := i128_sat_sub a.fee_credits
                 (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) :=
    modAcc_sameFund fun _ => rfl
  split
  · dsimp only
    exact ((h0.trans set_capital_sameFund).trans creditInsurance_sameFund).trans
      (modAcc_sameFund fun _ => rfl)
  · exact h0

theorem settle_maintenance_fee_sameFund {now o paid : Nat}
    (h : settle_maintenance_fee M e i now o = .ok (e', paid)) : SameFund e e' := by
  unfold settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact SameFund.refl _
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have : e' = (maintenanceFeeCharge e i now (u64_sat_sub now (acc e i).last_fee_slot)).1 := by
      rw [h]
    rw [this]; exact maintenanceFeeCharge_sameFund

theorem fundingPayStep_sameFund {d : Int} (h : fundingPayStep e i d = .ok e') : SameFund e e' := by
  unfold fundingPayStep at h
  split at h
  · simp only [ex_bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at h)
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact set_pnl_sameFund
    · obtain ⟨_, _, _, _, rfl⟩ := h; exact set_pnl_sameFund
  · simp only [ex_pure_ok] at h; subst h; exact SameFund.refl _

/-- `touch_account` leaves the global index and every other slot's snapshot alone, keeps the slab
    size, and the touched slot takes the global snapshot (when it is inside the slab). -/
theorem touch_account_fund (hi : i < e.accounts.size) (h : touch_account M e i = .ok e') :
    e'.funding_index_qpb_e6 = e.funding_index_qpb_e6 ∧ e'.accounts.size = e.accounts.size ∧
    Settled e' i ∧ ∀ j, j ≠ i → (acc e' j).funding_index = (acc e j).funding_index := by
  unfold touch_account at h
  split at h
  · cases h
  unfold settle_account_funding at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, e1, h1, rfl⟩ := h
  have s1 := fundingPayStep_sameFund h1
  refine ⟨s1.fi, by simp [s1.size], ?_, fun j hj => ?_⟩
  · unfold Settled; rw [acc_modAcc]
    simp only [s1.size, hi, and_self, ite_true, modAcc_funding_index_qpb_e6, s1.fi]
  · rw [acc_modAcc, ite_eq_right (fun h => absurd h.1.symm hj), s1.snap]

end

theorem setAcc_sameFund {e : RiskEngine} {i : Nat} {a : Account}
    (ha : a.funding_index = (acc e i).funding_index) : SameFund e (setAcc e i a) := by
  refine ⟨rfl, by simp, fun j => ?_⟩
  rw [acc_setAcc]; split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact ha
  · rfl

theorem setAcc2_sameFund {e : RiskEngine} {i j : Nat} {a b : Account}
    (ha : a.funding_index = (acc e i).funding_index)
    (hb : b.funding_index = (acc e j).funding_index) :
    SameFund e (setAcc (setAcc e i a) j b) := by
  refine (setAcc_sameFund ha).trans (setAcc_sameFund ?_)
  rw [acc_setAcc]; split
  · rename_i h; obtain ⟨rfl, _⟩ := h; rw [hb, ha]
  · exact hb

section
variable {M : Nat} {e e' : RiskEngine}

/-- The settlement stage of a fill (`colada.rs:3079–3122`) leaves both sides funding-settled,
    does not move the global index and keeps the slab size. -/
theorem tradeSettle_settled {l u now o una lna : Nat}
    (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) :
    Settled e' u ∧ Settled e' l ∧ e'.funding_index_qpb_e6 = e.funding_index_qpb_e6 ∧
    e'.accounts.size = e.accounts.size := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  obtain ⟨f1, z1, s1u, -⟩ := touch_account_fund hu h1
  obtain ⟨f2, z2, s2l, o2⟩ := touch_account_fund (z1 ▸ hl) h2
  have s2u : Settled e2 u := by
    by_cases hul : u = l
    · subst hul; exact s2l
    · unfold Settled at s1u ⊢; rw [o2 u hul, f2]; exact s1u
  have rest : SameFund e2 e8 :=
    (settle_mark_to_oracle_sameFund h3).trans <| (settle_mark_to_oracle_sameFund h4).trans <|
    (restartWarmupIf_sameFund h5).trans <| (restartWarmupIf_sameFund h6).trans <|
    (settle_maintenance_fee_sameFund h7).trans (settle_maintenance_fee_sameFund h8)
  exact ⟨rest.settled s2u, rest.settled s2l, by rw [rest.fi, f2, f1],
    by rw [rest.size, z2, z1]⟩

/-- The commit (`colada.rs:3350–3416`) writes positions, PnL, capital and aggregates but no funding
    snapshot and not the global index. -/
theorem tradeCommit_sameFund {l u o fee : Nat} {ou ol : Int} {g : TradeLegs}
    (h : tradeCommit e l u o fee ou ol g = .ok e') : SameFund e e' := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨oi, _, net, _, sa, _, rfl⟩ := h
  have h12 := setAcc2_sameFund (e := e) (i := u) (j := l)
    (a := { acc e u with fee_credits := i128_sat_add (acc e u).fee_credits (u128_as_i128 fee),
                         pnl := g.new_user_pnl, position_size := g.new_user_position,
                         entry_price := o, capital := g.new_user_capital })
    (b := { acc e l with pnl := g.new_lp_pnl, position_size := g.new_lp_position,
                         entry_price := o }) rfl rfl
  exact ⟨h12.fi, h12.size, h12.snap⟩

/-- The after-commit stage (`colada.rs:3418–3449`) changes no funding snapshot. -/
theorem tradeAfter_sameFund {l u una lna : Nat} {g : TradeLegs}
    (h : tradeAfter M e l u g una lna = .ok e') : SameFund e e' := by
  unfold tradeAfter at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  exact (restartWarmupIf_sameFund h1).trans <| (restartWarmupIf_sameFund h2).trans <|
    (settle_loss_only_sameFund h3).trans <|
    (settle_loss_only_sameFund h4).trans <| (settle_warmup_to_capital_sameFund h5).trans <|
    (settle_warmup_to_capital_sameFund h6).trans <| (update_warmup_slope_sameFund h7).trans
    (update_warmup_slope_sameFund h)

theorem tradeFill_settled {l u now o p : Nat} {x : Int}
    (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (h : tradeFill M e l u now o p x = .ok e') :
    Settled e' u ∧ Settled e' l ∧ e'.funding_index_qpb_e6 = e.funding_index_qpb_e6 := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨e2, una, lna⟩, h2, fee, _, g, _, _, _, e3, h3, h4⟩ := h
  obtain ⟨su, sl, fi, -⟩ := tradeSettle_settled hu hl h2
  have r := (tradeCommit_sameFund h3).trans (tradeAfter_sameFund h4)
  exact ⟨r.settled su, r.settled sl, by rw [r.fi, fi]⟩

end

/-- **Harness 96 (`kani.rs:4696`), funding half, for every engine and value.** After a successful
    `execute_trade` that fills (the matcher returned a non-zero size), the user and the LP have
    both paid or received all funding accrued so far: their snapshots equal the global funding
    index, and the trade did not move that index. Nobody can carry an unpaid funding balance
    through a fill, so a later index change charges each side exactly for the time it held the
    new position. When the matcher does not fill, the engine is returned with only its clock
    advanced (no account is settled; nothing else changes either).
    Hypothesis `hM`: part of `RiskEngine.WF` (the slab holds exactly `M` slots). -/
theorem execute_trade_funding_settled {M : Nat} {matcher : MatchingEngine} {e e' : RiskEngine}
    {l u now o : Nat} {size : Int}
    (hM : e.accounts.size = M)
    (h : execute_trade M matcher e l u now o size = .ok e') :
    e' = { e with current_slot := now } ∨
    (Settled e' u ∧ Settled e' l ∧ e'.funding_index_qpb_e6 = e.funding_index_qpb_e6) := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, _, b, _, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  obtain ⟨hl, hu, -, -⟩ := tradeChecks_ok hc
  cases b with
  | false =>
    simp only [Bool.not_false, ite_true] at h
    cases h; exact Or.inl rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    exact Or.inr (tradeFill_settled (e := { e with current_slot := now }) (show u < e.accounts.size by omega) (show l < e.accounts.size by omega) h)

theorem tradeChecks_size_ne {M : Nat} {e : RiskEngine} {l u now o : Nat} {size : Int}
    (h : tradeChecks M e l u now o size = .ok ()) : size ≠ 0 := by
  intro hs; subst hs
  unfold tradeChecks at h
  obtain ⟨_, _, h⟩ := ex_bind_ok.mp h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hc
  exact hc (Or.inl rfl)

/-- **Harness 96 (`kani.rs:4696`) as Kani states it, for every engine, every size and every slot.**
    With the no-op matcher (fill the requested size at the oracle price) a successful
    `execute_trade` always fills: the user's position moves by exactly `size`, the LP's by exactly
    `−size`, and both accounts end funding-settled at an unchanged global index. In particular, from
    flat accounts both sides hold a non-zero position afterwards (`size ≠ 0` is checked by the
    trade itself, colada.rs:3004), which is the harness's non-vacuity assertion.
    Hypothesis `hM`: part of `RiskEngine.WF` (the slab holds exactly `M` slots). -/
theorem execute_trade_noop_settled {M : Nat} {e e' : RiskEngine} {l u now o : Nat} {size : Int}
    (hM : e.accounts.size = M)
    (h : execute_trade M NoOpMatcher e l u now o size = .ok e') :
    size ≠ 0 ∧
    (acc e' u).position_size = (acc e u).position_size + size ∧
    (acc e' l).position_size = (acc e l).position_size - size ∧
    Settled e' u ∧ Settled e' l ∧ e'.funding_index_qpb_e6 = e.funding_index_qpb_e6 := by
  unfold execute_trade at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, _, hc, x, hx, b, hb, h⟩ := h
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  unfold NoOpMatcher at hx
  cases hx
  obtain ⟨hl, hu, hul, -⟩ := tradeChecks_ok hc
  have hs := tradeChecks_size_ne hc
  have hv := validateExecution_ok hb
  cases b with
  | false => exact absurd (hv.1 rfl) hs
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
    have hu' : u < e.accounts.size := by omega
    have hl' : l < e.accounts.size := by omega
    obtain ⟨-, hpu, hpl, -⟩ :=
      tradeFill_pos (e := { e with current_slot := now }) hul hu' hl' h
    obtain ⟨su, sl, fi⟩ := tradeFill_settled (e := { e with current_slot := now }) hu' hl' h
    exact ⟨hs, hpu, hpl, su, sl, fi⟩

end ColadaEngine.Percolator.Kani.Q7
