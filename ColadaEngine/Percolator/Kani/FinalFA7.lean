/-
  Kani harness 29 `fast_valid_preserved_by_withdraw` (`kani.rs:1684`): a successful withdrawal by
  a flat account keeps every clause of Kani's `valid_state` (`kani.rs:187`): the structural fields
  (bitmap, account count, cursors, free-list head) are untouched and the account's reserved PnL
  stays covered by its positive PnL. Other accounts are untouched (`withdraw_frame`, Part1c).
-/
import ColadaEngine.Percolator.Kani.Part1P2d
import ColadaEngine.Percolator.Kani.FinalFA5

namespace ColadaEngine.Percolator.Kani.FinalFA7
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani.Part1P2d ColadaEngine.Percolator.Kani.FinalFA5
set_option autoImplicit false

/-- Account `i` is flat, its reserved PnL is covered, and the structural fields are `S`. -/
def P (i : Nat) (S : Nat × Array Nat × Nat × Nat × Nat × Nat) (e : RiskEngine) : Prop :=
  ResOK (Local.acc e i) ∧ (Local.acc e i).position_size = 0 ∧ Structural e = S

theorem P_modAcc {i : Nat} {S : Nat × Array Nat × Nat × Nat × Nat × Nat} {e : RiskEngine}
    (f : Account → Account)
    (hf : ∀ a, (f a).reserved_pnl = a.reserved_pnl ∧ (f a).pnl = a.pnl ∧
      (f a).position_size = a.position_size)
    (h : P i S e) : P i S (Local.modAcc e i f) :=
  ⟨(rp_modAcc e i f (fun a => ⟨(hf a).1, (hf a).2.1⟩)).2 h.1,
   ((flat_modAcc 0 e i f (fun a => (hf a).2.2)).2).trans h.2.1, (st_modAcc e i f).trans h.2.2⟩

theorem P_set_capital {i : Nat} {S : Nat × Array Nat × Nat × Nat × Nat × Nat} {e : RiskEngine}
    (c : Nat) (h : P i S e) : P i S (Local.set_capital e i c) :=
  ⟨(rp_set_capital e i c).2 h.1, ((flat_set_capital 0 e i c).2).trans h.2.1,
   (st_set_capital e i c).trans h.2.2⟩

theorem P_credit {i : Nat} {S : Nat × Array Nat × Nat × Nat × Nat × Nat} {e : RiskEngine}
    (p : Nat) (h : P i S e) : P i S (Local.creditInsurance e p) := h

theorem P_pay_fee_debt {i : Nat} {S : Nat × Array Nat × Nat × Nat × Nat × Nat} {e : RiskEngine}
    (h : P i S e) : P i S (Local.pay_fee_debt_from_capital e i) :=
  ⟨rp_pay_fee_debt e i h.1, ((flat_pay_fee_debt 0 e i).2).trans h.2.1,
   (st_pay_fee_debt e i).trans h.2.2⟩

theorem P_touch {M i : Nat} {S : Nat × Array Nat × Nat × Nat × Nat × Nat} {e e' : RiskEngine}
    (hs : Local.touch_account M e i = .ok e') (h : P i S e) : P i S e' := by
  unfold Local.touch_account Local.settle_account_funding at hs
  split at hs
  · cases hs
  simp only [ex_bind_ok] at hs
  obtain ⟨d, -, e2, h2, h3⟩ := hs
  unfold Local.fundingPayStep at h2
  rw [if_neg (by rw [h.2.1]; simp)] at h2
  cases h2
  cases h3
  exact P_modAcc _ (fun _ => ⟨rfl, rfl, rfl⟩) h

theorem P_mark {M i o : Nat} {S : Nat × Array Nat × Nat × Nat × Nat × Nat} {e e' : RiskEngine}
    (hs : Local.settle_mark_to_oracle M e i o = .ok e') (h : P i S e) : P i S e' := by
  unfold Local.settle_mark_to_oracle at hs
  split at hs
  · cases hs
  rw [if_pos h.2.1] at hs
  cases hs
  exact P_modAcc _ (fun _ => ⟨rfl, rfl, rfl⟩) h

theorem P_restart {M i : Nat} {b : Bool} {S : Nat × Array Nat × Nat × Nat × Nat × Nat}
    {e e' : RiskEngine} (hs : Local.restartWarmupIf M e i b = .ok e') (h : P i S e) : P i S e' := by
  unfold Local.restartWarmupIf at hs
  split at hs
  · unfold Local.update_warmup_slope at hs
    split at hs
    · cases hs
    · cases hs
      exact P_modAcc _ (fun _ => ⟨rfl, rfl, rfl⟩) h
  · cases hs; exact h

theorem P_feeCharge {i now dt : Nat} {S : Nat × Array Nat × Nat × Nat × Nat × Nat} {e : RiskEngine}
    (h : P i S e) : P i S (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge
  dsimp only
  generalize hx : Local.modAcc e i _ = x
  have h1 : P i S x := by rw [← hx]; exact P_modAcc _ (fun _ => ⟨rfl, rfl, rfl⟩) h
  split
  · have key : ∀ (c p : Nat) (f : Account → Account),
        (∀ a, (f a).reserved_pnl = a.reserved_pnl ∧ (f a).pnl = a.pnl ∧
          (f a).position_size = a.position_size) →
        P i S (Local.modAcc (Local.creditInsurance (Local.set_capital x i c) p) i f) :=
      fun c p f hf => P_modAcc f hf (P_credit p (P_set_capital c h1))
    exact key _ _ _ (fun _ => ⟨rfl, rfl, rfl⟩)
  · exact h1

theorem P_maint {M i now o p : Nat} {S : Nat × Array Nat × Nat × Nat × Nat × Nat}
    {e e' : RiskEngine} (hs : Local.settle_maintenance_fee M e i now o = .ok (e', p))
    (h : P i S e) : P i S e' := by
  unfold Local.settle_maintenance_fee at hs
  split at hs
  · cases hs
  dsimp only at hs
  split at hs
  · cases hs; exact h
  · split at hs
    · cases hs
    · have hr := congrArg Prod.fst (Except.ok.inj hs)
      subst hr
      exact P_feeCharge h

theorem P_warmup {M i : Nat} {S : Nat × Array Nat × Nat × Nat × Nat × Nat} {e e' : RiskEngine}
    (hs : settle_warmup_to_capital M e i = .ok e') (h : P i S e) : P i S e' := by
  refine ⟨(resOK_iff _).2 (settle_warmup_keeps_reserved hs ((resOK_iff _).1 h.1)), ?_,
    (settle_warmup_structural hs).trans h.2.2⟩
  unfold settle_warmup_to_capital at hs
  split at hs
  · cases hs
  · cases hs
    exact (((flat_settleLoss 0 e i).trans (flat_warmupConvert 0 _ i)).2).trans h.2.1

theorem P_touch_full {M i now o : Nat} {S : Nat × Array Nat × Nat × Nat × Nat × Nat}
    {e e' : RiskEngine} (hs : Local.touch_account_full M e i now o = .ok e') (h : P i S e) :
    P i S e' := by
  unfold Local.touch_account_full at hs
  simp only [ex_bind_ok] at hs
  obtain ⟨e1, h1, hs⟩ := hs
  have p1 : P i S e1 := by
    unfold Local.set_current_slot_monotonic at h1
    split at h1
    · cases h1
    · cases h1; exact h
  obtain ⟨e2, h2, e3, h3, e4, h4, ⟨e5, p5⟩, h5, e6, h6, hs⟩ := hs
  have p7 := P_pay_fee_debt (P_warmup h6 (P_maint h5 (P_restart h4 (P_mark h3 (P_touch h2 p1)))))
  split at hs
  · split at hs
    · cases hs
    · cases hs; exact p7
  · cases hs; exact p7

/-- Harness 29, for every engine, every `MAX_ACCOUNTS`, amount, slot and oracle: a successful
    withdrawal by an account with no position keeps Kani's `valid_state` — the bitmap, account
    count, cursors and free-list head are untouched, and the account's reserved PnL stays covered
    by its positive PnL; no other account changes (`withdraw_frame`, Part1c). Paying out capital can
    never leave the slab or the PnL reservation inconsistent.
    Hypotheses: `hflat` the harness's account holds no position (a fresh user that only
    deposited); `hr` the per-account clause of `valid_state` before the call (the harness's
    `kani::assume(valid_state(&engine))`). -/
theorem withdraw_keeps_valid_flat {M : Nat} {e e' : RiskEngine} {idx amount now o : Nat}
    (h : withdraw M e idx amount now o = .ok e') (hflat : (Local.acc e idx).position_size = 0)
    (hr : ResOK (Local.acc e idx)) :
    ResOK (Local.acc e' idx) ∧ Structural e' = Structural e := by
  have p0 : P idx (Structural e) { e with current_slot := now } := ⟨hr, hflat, rfl⟩
  unfold withdraw at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok] at h
  obtain ⟨_, _, _, _, h⟩ := h
  split at h
  · simp [ex_throw_bind_ok] at h
  simp only [ex_bind_ok] at h
  obtain ⟨et, ht, h⟩ := h
  have pt := P_touch_full ht p0
  unfold withdrawCommit at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · cases h
    have pc := P_set_capital (sub_u128 (Local.acc et idx).capital amount) pt
    exact ⟨pc.1, pc.2.2⟩

end ColadaEngine.Percolator.Kani.FinalFA7
