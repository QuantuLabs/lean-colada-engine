/-
  Kani harnesses 1–49, lane P3: harness 11 `pnl_withdrawal_requires_warmup` (`kani.rs:936`), second
  half, over the vault model of wt/i (`Vault.lean`, `Trading.lean`, `Proofs/Trading.lean`).
-/
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.Kani.Part1P3
open ColadaEngine.Percolator ColadaEngine.Percolator.Local
set_option autoImplicit false

/-- While settling account `idx` at slot `now`: it has no capital, its warmup clock starts no
    earlier than `now`, the engine clock is `now`, and the warmup period is positive. -/
structure G (idx now : Nat) (e : RiskEngine) : Prop where
  cap : (acc e idx).capital = 0
  start : now ≤ (acc e idx).warmup_started_at_slot
  slot : e.current_slot = now
  period : 0 < e.params.warmup_period_slots

section
variable {idx now : Nat} {e : RiskEngine}

/-- Helper: this step keeps `G`. -/
theorem G_modAcc {f : Account → Account} (hf : ∀ a : Account, a.capital = 0 → now ≤ a.warmup_started_at_slot →
    (f a).capital = 0 ∧ now ≤ (f a).warmup_started_at_slot) (h : G idx now e) : G idx now (modAcc e idx f) := by
  refine ⟨?_, ?_, h.slot, h.period⟩
  · rw [acc_modAcc]; split
    · exact (hf _ h.cap h.start).1
    · exact h.cap
  · rw [acc_modAcc]; split
    · exact (hf _ h.cap h.start).2
    · exact h.start

/-- Helper: this step keeps `G`. -/
theorem G_set_pnl {p : Int} (h : G idx now e) : G idx now (set_pnl e idx p) := by
  unfold set_pnl; dsimp only
  exact G_modAcc (fun a h1 h2 => ⟨h1, h2⟩) ⟨h.cap, h.start, h.slot, h.period⟩

/-- Helper: this step keeps `G`. -/
theorem G_set_capital {c : Nat} (hc : c ≤ (acc e idx).capital) (h : G idx now e) : G idx now (set_capital e idx c) := by
  unfold set_capital; dsimp only
  have hc0 : c = 0 := by have := h.cap; omega
  exact G_modAcc (fun a _ h2 => ⟨hc0, h2⟩) ⟨h.cap, h.start, h.slot, h.period⟩

/-- Helper: this step keeps `G`. -/
theorem G_credit {p : Nat} (h : G idx now e) : G idx now (creditInsurance e p) := ⟨h.cap, h.start, h.slot, h.period⟩

/-- Helper: this step keeps `G`. -/
theorem G_pay_fee_debt (h : G idx now e) : G idx now (pay_fee_debt_from_capital e idx) := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · rename_i hc; exact absurd h.cap hc.2
  · exact h

/-- Helper: this step keeps `G`. -/
theorem G_lossPay (h : G idx now e) : G idx now (lossPayStep e idx) := by
  unfold lossPayStep; dsimp only
  split
  · rename_i hp; rw [h.cap] at hp; simp at hp
  · exact h

/-- Helper: this step keeps `G`. -/
theorem G_settleLoss (h : G idx now e) : G idx now (settleLossCore e idx) := by
  unfold settleLossCore; dsimp only
  split
  · split
    · exact G_set_pnl (G_lossPay h)
    · exact G_lossPay h
  · exact h

/-- Helper: this step keeps `G`. -/
theorem G_convert (h : G idx now e) : G idx now (warmupConvertCore e idx) := by
  unfold warmupConvertCore; dsimp only
  split
  · have hel : u64_sat_sub e.current_slot (acc e idx).warmup_started_at_slot = 0 := by
      have := h.slot; have := h.start
      unfold u64_sat_sub satU; split <;> (try split) <;> omega
    have hx : ∀ av, min av (warmup_cap_for e av (acc e idx).warmup_slope_per_step
        (u64_sat_sub e.current_slot (acc e idx).warmup_started_at_slot)) = 0 := by
      intro av
      rw [hel]; unfold warmup_cap_for
      have hp := h.period
      have hm := @mul_u128_le (acc e idx).warmup_slope_per_step 0
      split
      · simp
      · rw [if_neg (by omega)]; simp only [Nat.mul_zero, Nat.le_zero] at hm; rw [hm]; simp
    rw [hx]
    simp only [Nat.lt_irrefl, ite_false]
    refine G_modAcc (fun a h1 h2 => ⟨h1, h2⟩) (G_modAcc (fun a h1 _ => ⟨h1, ?_⟩) h)
    rw [h.slot]; exact Nat.le_refl _
  · exact h
end

section
variable {idx now M : Nat} {e e' : RiskEngine}

/-- Helper: this step keeps `G`. -/
theorem G_fundingPay {d : Int} (h : G idx now e) (hs : fundingPayStep e idx d = .ok e') : G idx now e' := by
  unfold fundingPayStep at hs
  split at hs
  · simp only [ex_bind_ok] at hs
    obtain ⟨_, _, hs⟩ := hs
    split at hs
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at hs)
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := hs; exact G_set_pnl h
    · obtain ⟨_, _, _, _, rfl⟩ := hs; exact G_set_pnl h
  · simp only [ex_pure_ok] at hs; subst hs; exact h

/-- Helper: this step keeps `G`. -/
theorem G_touch (h : G idx now e) (hs : touch_account M e idx = .ok e') : G idx now e' := by
  unfold touch_account at hs
  split at hs
  · cases hs
  · unfold settle_account_funding at hs
    simp only [ex_bind_ok, ex_pure_ok] at hs
    obtain ⟨_, _, e1, h1, rfl⟩ := hs
    exact G_modAcc (fun a h1 h2 => ⟨h1, h2⟩) (G_fundingPay h h1)

/-- Helper: this step keeps `G`. -/
theorem G_mark {o : Nat} (h : G idx now e) (hs : settle_mark_to_oracle M e idx o = .ok e') : G idx now e' := by
  unfold settle_mark_to_oracle at hs
  split at hs
  · cases hs
  split at hs
  · cases hs; exact G_modAcc (fun a h1 h2 => ⟨h1, h2⟩) h
  simp only [ex_bind_ok, ex_pure_ok] at hs
  obtain ⟨_, _, _, _, rfl⟩ := hs
  exact G_modAcc (fun a h1 h2 => ⟨h1, h2⟩) (G_set_pnl h)

/-- Helper: this step keeps `G`. -/
theorem G_restart {b : Bool} (h : G idx now e) (hs : restartWarmupIf M e idx b = .ok e') : G idx now e' := by
  unfold restartWarmupIf at hs
  split at hs
  · unfold update_warmup_slope at hs
    split at hs
    · cases hs
    · cases hs
      exact G_modAcc (fun a h1 _ => ⟨h1, by rw [h.slot]; exact Nat.le_refl _⟩) h
  · cases hs; exact h

/-- Helper: this step keeps `G`. -/
theorem G_maint {o p : Nat} (h : G idx now e) (hs : settle_maintenance_fee M e idx now o = .ok (e', p)) :
    G idx now e' := by
  unfold settle_maintenance_fee at hs
  split at hs
  · cases hs
  dsimp only at hs
  split at hs
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hs; rw [← hs.1]; exact h
  split at hs
  · cases hs
  · simp only [Except.ok.injEq] at hs
    have he : e' = (maintenanceFeeCharge e idx now (u64_sat_sub now (acc e idx).last_fee_slot)).1 := by
      rw [hs]
    rw [he]
    unfold maintenanceFeeCharge; dsimp only
    have h0 := G_modAcc (idx := idx) (now := now) (e := e) (f := fun a =>
      { a with last_fee_slot := now,
               fee_credits := i128_sat_sub a.fee_credits
                 (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot
                   (u64_sat_sub now (acc e idx).last_fee_slot))) }) (fun a h1 h2 => ⟨h1, h2⟩) h
    split
    · dsimp only
      exact G_modAcc (fun a h1 h2 => ⟨h1, h2⟩) (G_credit (G_set_capital u128_sat_sub_le h0))
    · exact h0

/-- Helper: this step keeps `G`. -/
theorem G_warmup (h : G idx now e) (hs : settle_warmup_to_capital M e idx = .ok e') : G idx now e' := by
  rw [settle_warmup_to_capital_eq hs]
  exact G_convert (G_settleLoss h)

/-- `touch_account_full` (`colada.rs:2604`) keeps `G`: with no capital and no slot elapsed since the
    warmup clock started, settlement (funding, mark, fee, losses, warmup conversion, fee sweep)
    never creates capital. -/
theorem G_touch_full {o : Nat} (h : G idx now e) (hs : touch_account_full M e idx now o = .ok e') :
    G idx now e' := by
  unfold touch_account_full at hs
  simp only [ex_bind_ok] at hs
  obtain ⟨e1, h1, hs⟩ := hs
  have g1 : G idx now e1 := by
    unfold set_current_slot_monotonic at h1
    split at h1
    · cases h1
    · cases h1; exact ⟨h.cap, h.start, rfl, h.period⟩
  obtain ⟨e2, h2, e3, h3, e4, h4, ⟨e5, p5⟩, h5, e6, h6, hs⟩ := hs
  have g6 := G_warmup (G_maint (G_restart (G_mark (G_touch g1 h2) h3) h4) h5) h6
  have g7 := G_pay_fee_debt g6
  split at hs
  · split at hs
    · cases hs
    · cases hs; exact g7
  · cases hs; exact g7
end

/-- Harness 11 `pnl_withdrawal_requires_warmup` (`kani.rs:936`), second half, for every engine, PnL,
    position, funding, fee state, amount, slot and oracle: an account with no capital whose
    profit has not had a single slot to vest (warmup clock started at or after `now`) can never
    withdraw anything (`colada.rs:2747`); unvested profit is not money it can take out. Kani's
    error list (`InsufficientBalance` or `PnlNotWarmedUp`) is replaced by "never succeeds".
    Hypotheses: `hM`, `hv` from `RiskEngine.WF` (slab of `MAX_ACCOUNTS` slots, `u128` vault);
    `hcap`, `hstart` the situation of the harness (no principal, warmup started at slot 0 = now);
    `hper` warmup period > 0 (with period 0 the Rust vests everything at once by design,
    `colada.rs:720`); `hamt` a positive amount. -/
theorem withdraw_unvested_refused {M : Nat} {e e' : RiskEngine} {idx amount now o : Nat}
    (hM : e.accounts.size = M) (hv : e.vault < 2 ^ 128)
    (hcap : (acc e idx).capital = 0) (hstart : now ≤ (acc e idx).warmup_started_at_slot)
    (hper : 0 < e.params.warmup_period_slots) (hamt : 0 < amount) :
    withdraw M e idx amount now o ≠ .ok e' := by
  intro h
  obtain ⟨et, ht, ha, _⟩ := withdraw_spec hM hv h
  have g := G_touch_full (e := { e with current_slot := now }) ⟨hcap, hstart, rfl, hper⟩ ht
  rw [g.cap] at ha
  omega

end ColadaEngine.Percolator.Kani.Part1P3
