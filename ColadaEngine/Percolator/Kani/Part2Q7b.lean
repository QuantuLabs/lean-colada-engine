/-
  Kani harness 92 (`tests/kani.rs:4518` `proof_close_account_preserves_inv`), occupancy half:
  `close_account` (wt/g, `Percolator/Fees.lean`) instantiated with the real settlement
  `Local.touch_account_full` (wt/i, `Percolator/Trading.lean`).
-/
import ColadaEngine.Percolator.Kani.Part2

namespace ColadaEngine.Percolator.Kani.Q7b
open ColadaEngine.Percolator

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

/-- `e'` has the same occupancy bitmap, used count and free-list head as `e`. -/
structure SameSlab (e e' : RiskEngine) : Prop where
  used : e'.used = e.used
  num : e'.num_used_accounts = e.num_used_accounts
  head : e'.free_head = e.free_head

theorem SameSlab.refl (e : RiskEngine) : SameSlab e e := ⟨rfl, rfl, rfl⟩
theorem SameSlab.trans {a b c : RiskEngine} (h1 : SameSlab a b) (h2 : SameSlab b c) :
    SameSlab a c := ⟨h2.used.trans h1.used, h2.num.trans h1.num, h2.head.trans h1.head⟩

theorem pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  simp [pure, Except.pure]

section
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem ss_modAcc {f : Account → Account} : SameSlab e (Local.modAcc e i f) := ⟨rfl, rfl, rfl⟩
theorem ss_set_pnl {p : Int} : SameSlab e (Local.set_pnl e i p) := ⟨rfl, rfl, rfl⟩
theorem ss_set_capital {c : Nat} : SameSlab e (Local.set_capital e i c) := ⟨rfl, rfl, rfl⟩

theorem ss_pay_fee_debt : SameSlab e (Local.pay_fee_debt_from_capital e i) := by
  unfold Local.pay_fee_debt_from_capital; dsimp only
  split
  · split
    · exact ⟨rfl, rfl, rfl⟩
    · exact SameSlab.refl _
  · exact SameSlab.refl _

theorem ss_lossPayStep : SameSlab e (lossPayStep e i) := by
  unfold lossPayStep; dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact SameSlab.refl _

theorem ss_settleLossCore : SameSlab e (settleLossCore e i) := by
  unfold settleLossCore; dsimp only
  split
  · split
    · exact ss_lossPayStep.trans ⟨rfl, rfl, rfl⟩
    · exact ss_lossPayStep
  · exact SameSlab.refl _

theorem ss_warmupConvertCore : SameSlab e (warmupConvertCore e i) := by
  unfold warmupConvertCore; dsimp only
  split
  · refine SameSlab.trans (SameSlab.trans ?_ ss_modAcc) ss_modAcc
    split
    · exact (ss_set_pnl.trans ss_set_capital).trans ss_pay_fee_debt
    · exact SameSlab.refl _
  · exact SameSlab.refl _

theorem ss_update_warmup_slope (h : Local.update_warmup_slope M e i = .ok e') : SameSlab e e' := by
  unfold Local.update_warmup_slope at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

theorem ss_restartWarmupIf {b : Bool} (h : Local.restartWarmupIf M e i b = .ok e') :
    SameSlab e e' := by
  unfold Local.restartWarmupIf at h
  split at h
  · exact ss_update_warmup_slope h
  · cases h; exact SameSlab.refl _

theorem ss_settle_warmup_to_capital (h : settle_warmup_to_capital M e i = .ok e') :
    SameSlab e e' := by
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  · cases h; exact ss_settleLossCore.trans ss_warmupConvertCore

theorem ss_settle_mark_to_oracle {o : Nat} (h : Local.settle_mark_to_oracle M e i o = .ok e') :
    SameSlab e e' := by
  unfold Local.settle_mark_to_oracle at h
  split at h
  · cases h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  cases h; exact ⟨rfl, rfl, rfl⟩

theorem ss_fundingPayStep {d : Int} (h : Local.fundingPayStep e i d = .ok e') : SameSlab e e' := by
  unfold Local.fundingPayStep at h
  split at h
  · simp only [bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    all_goals (simp only [bind_ok, pure_ok] at h)
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := h; exact ss_set_pnl
    · obtain ⟨_, _, _, _, rfl⟩ := h; exact ss_set_pnl
  · simp only [pure_ok] at h; subst h; exact SameSlab.refl _

theorem ss_touch_account (h : Local.touch_account M e i = .ok e') : SameSlab e e' := by
  unfold Local.touch_account at h
  split at h
  · cases h
  unfold Local.settle_account_funding at h
  obtain ⟨_, _, h⟩ := bind_ok.mp h
  obtain ⟨e1, h1, h⟩ := bind_ok.mp h
  cases h; exact (ss_fundingPayStep h1).trans ⟨rfl, rfl, rfl⟩

theorem ss_maintenanceFeeCharge {now dt : Nat} :
    SameSlab e (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge; dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem ss_settle_maintenance_fee {now o paid : Nat}
    (h : Local.settle_maintenance_fee M e i now o = .ok (e', paid)) : SameSlab e e' := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact SameSlab.refl _
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have : e' = (Local.maintenanceFeeCharge e i now (u64_sat_sub now (Local.acc e i).last_fee_slot)).1 := by
      rw [h]
    rw [this]; exact ss_maintenanceFeeCharge

/-- The full settlement `touch_account_full` (`colada.rs:2604`) never opens or frees a slot: the
    occupancy bitmap, the used count and the free-list head are those it was given. -/
theorem ss_touch_account_full {now o : Nat}
    (h : Local.touch_account_full M e i now o = .ok e') : SameSlab e e' := by
  unfold Local.touch_account_full at h
  simp only [bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, ⟨e5, p5⟩, h5, e6, h6, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  have s : SameSlab e (Local.pay_fee_debt_from_capital e6 i) :=
    (SameSlab.trans (show SameSlab e { e with current_slot := now } from ⟨rfl, rfl, rfl⟩)
      (ss_touch_account h2)).trans <|
      (ss_settle_mark_to_oracle h3).trans <| (ss_restartWarmupIf h4).trans <|
      (ss_settle_maintenance_fee h5).trans <| (ss_settle_warmup_to_capital h6).trans ss_pay_fee_debt
  split at h
  · split at h
    · cases h
    · simp only [pure_ok] at h; exact h ▸ s
  · simp only [pure_ok] at h; exact h ▸ s

end

/-- A successful close ends with `free_slot` applied to a state whose bitmap is the settled one. -/
theorem close_account_shape {M : Nat} {touch : RiskEngine → Nat → Nat → Nat → Result RiskEngine}
    {e e' : RiskEngine} {idx now o cap : Nat}
    (h : close_account M touch e idx now o = .ok (e', cap)) :
    ∃ e1 e2 E, set_current_slot_monotonic e now = .ok e1 ∧ touch e1 idx now o = .ok e2 ∧
      e' = free_slot E idx ∧ E.used = e2.used := by
  unfold close_account at h
  split at h
  · cases h
  rename_i e1 h1
  split at h
  · cases h
  split at h
  · cases h
  rename_i e2 h2
  split at h
  · cases h
  dsimp only at h
  by_cases hneg : (acct e2 idx).fee_credits < 0
  · rw [if_pos hneg] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e1, e2, _, h1, h2, rfl, rfl⟩
  · rw [if_neg hneg] at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨e1, e2, _, h1, h2, rfl, rfl⟩

/-- **Harness 92 (`kani.rs:4518`), occupancy half, for every engine and every `MAX_ACCOUNTS`.**
    A successful `close_account` with the engine's real settlement frees exactly the closed slot:
    afterwards the slot is no longer in use, it heads the free list, and the used count is one less
    than before the call (saturating `u16`, as `free_slot` writes it). So a closed account can never
    be closed or paid out twice, and the slab count never drifts from the bitmap by a close.
    Hypothesis `hsz`: part of `RiskEngine.WF` (the bitmap has `BITMAP_WORDS M` words). -/
theorem close_account_frees_slot {M : Nat} {e e' : RiskEngine} {idx now o cap : Nat}
    (hsz : e.used.size = BITMAP_WORDS M)
    (h : close_account M (Local.touch_account_full M) e idx now o = .ok (e', cap)) :
    is_used M e' idx = false ∧ e'.free_head = idx ∧
    e'.num_used_accounts = u16_sat_sub e.num_used_accounts 1 := by
  obtain ⟨e1, e2, h1, h2, hfh, hnum⟩ := close_account_free_head h
  obtain ⟨e1', e2', E, h1', h2', rfl, hE⟩ := close_account_shape h
  have he1 : e1' = e1 := by have := h1'.symm.trans h1; cases this; rfl
  subst he1
  have he2 : e2' = e2 := by have := h2'.symm.trans h2; cases this; rfl
  subst he2
  obtain ⟨_, _, -, hidx, -⟩ := close_account_ok h
  have s2 := ss_touch_account_full h2
  unfold set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  refine ⟨?_, hfh, by rw [hnum, s2.num]⟩
  have hsz' : (setAcct E idx empty_account).used.size = BITMAP_WORDS M := by
    show E.used.size = _; rw [hE, s2.used]; exact hsz
  show is_used M (clear_used (setAcct E idx empty_account) idx) idx = false
  rw [is_used_clear_used M _ idx idx hidx hsz']
  simp

end ColadaEngine.Percolator.Kani.Q7b
