/-
  Kani harness 125 (`proof_gap5_fee_credits_trade_then_settle_bounded`, kani.rs:6701), trade
  half, with the market's maintenance fee rate left free: the trade happens in the slot where
  both sides' maintenance fee was last settled, so no fee is due and only the trading fee moves
  the credits. Reuses the `Up` step lemmas of `Kani/Part3R5.lean`. See `docs/scope/fg.md`.
-/
import ColadaEngine.Percolator.Kani.Part3R5

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator ColadaEngine.Percolator.Local

/-- Credits never go down, parameters are kept, and no account's `last_fee_slot` moves. -/
def UpL (e e' : RiskEngine) : Prop :=
  Up e e' ∧ ∀ j, (acc e' j).last_fee_slot = (acc e j).last_fee_slot

theorem UpL.refl (e : RiskEngine) : UpL e e := ⟨Up.refl e, fun _ => rfl⟩
theorem UpL.trans {a b c : RiskEngine} (h1 : UpL a b) (h2 : UpL b c) : UpL a c :=
  ⟨h1.1.trans h2.1, fun j => (h2.2 j).trans (h1.2 j)⟩

section steps
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

theorem lfs_modAcc {f : Account → Account} (hf : ∀ a, (f a).last_fee_slot = a.last_fee_slot)
    (j : Nat) : (acc (modAcc e i f) j).last_fee_slot = (acc e j).last_fee_slot := by
  rw [acc_modAcc]
  split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf _
  · rfl

theorem upL_modAcc_same {f : Account → Account} (hf : ∀ a, (f a).fee_credits = a.fee_credits)
    (hl : ∀ a, (f a).last_fee_slot = a.last_fee_slot) : UpL e (modAcc e i f) :=
  ⟨up_modAcc_same hf, lfs_modAcc hl⟩

theorem upL_set_pnl {p : Int} : UpL e (set_pnl e i p) :=
  ⟨up_set_pnl, fun j => by
    unfold set_pnl; dsimp only; rw [acc_modAcc]
    split
    · rename_i h; obtain ⟨rfl, _⟩ := h; rfl
    · rfl⟩

theorem fundingPayStep_upL {d : Int} (hs : fundingPayStep e i d = .ok e') : UpL e e' := by
  unfold fundingPayStep at hs
  split at hs
  · simp only [ex_bind_ok] at hs
    obtain ⟨_, _, hs⟩ := hs
    split at hs
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at hs)
    · obtain ⟨_, _, _, _, np, _, rfl⟩ := hs; exact upL_set_pnl
    · obtain ⟨_, _, np, _, rfl⟩ := hs; exact upL_set_pnl
  · simp only [ex_pure_ok] at hs; subst hs; exact UpL.refl _

theorem touch_account_upL (hs : touch_account M e i = .ok e') : UpL e e' := by
  unfold touch_account at hs
  split at hs
  · cases hs
  unfold settle_account_funding at hs
  simp only [ex_bind_ok, ex_pure_ok] at hs
  obtain ⟨_, _, e1, h1, rfl⟩ := hs
  exact (fundingPayStep_upL h1).trans (upL_modAcc_same (fun _ => rfl) (fun _ => rfl))

theorem settle_mark_to_oracle_upL {o : Nat} (hs : settle_mark_to_oracle M e i o = .ok e') :
    UpL e e' := by
  unfold settle_mark_to_oracle at hs
  split at hs
  · cases hs
  split at hs
  · cases hs; exact upL_modAcc_same (fun _ => rfl) (fun _ => rfl)
  simp only [ex_bind_ok, ex_pure_ok, okOr_ok] at hs
  obtain ⟨_, _, np, _, rfl⟩ := hs
  exact upL_set_pnl.trans (upL_modAcc_same (fun _ => rfl) (fun _ => rfl))

theorem update_warmup_slope_upL (hs : update_warmup_slope M e i = .ok e') : UpL e e' := by
  unfold update_warmup_slope at hs
  split at hs
  · cases hs
  · cases hs; exact upL_modAcc_same (fun _ => rfl) (fun _ => rfl)

theorem restartWarmupIf_upL {b : Bool} (hs : restartWarmupIf M e i b = .ok e') : UpL e e' := by
  unfold restartWarmupIf at hs
  split at hs
  · exact update_warmup_slope_upL hs
  · cases hs; exact UpL.refl _

/-- In the slot where the account's maintenance fee was last settled (or earlier), settling it
    again changes nothing. -/
theorem settle_maintenance_fee_none_due {now o paid : Nat}
    (hnow : now ≤ (acc e i).last_fee_slot)
    (hs : settle_maintenance_fee M e i now o = .ok (e', paid)) : e' = e := by
  unfold settle_maintenance_fee at hs
  split at hs
  · cases hs
  dsimp only at hs
  have hdt : u64_sat_sub now (acc e i).last_fee_slot = 0 := by
    unfold u64_sat_sub satU; split <;> (try split) <;> omega
  rw [if_pos hdt] at hs
  simp only [Except.ok.injEq, Prod.mk.injEq] at hs
  exact hs.1.symm

end steps

section trade
variable {M : Nat} {e e' : RiskEngine}

/-- `tradeSettle` never lowers credits when neither side owes a maintenance fee in this slot. -/
theorem tradeSettle_up_none_due {l u now o una lna : Nat}
    (hu : now ≤ (acc e u).last_fee_slot) (hl : now ≤ (acc e l).last_fee_slot)
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) : Up e e' := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  have u6 := (touch_account_upL h1).trans <| (touch_account_upL h2).trans <|
    (settle_mark_to_oracle_upL h3).trans <| (settle_mark_to_oracle_upL h4).trans <|
    (restartWarmupIf_upL h5).trans (restartWarmupIf_upL h6)
  have h7' := settle_maintenance_fee_none_due (by rw [u6.2 u]; exact hu) h7
  subst h7'
  have h8' := settle_maintenance_fee_none_due (by rw [u6.2 l]; exact hl) h8
  subst h8'
  exact u6.1

theorem tradeFill_up_none_due {l u now o p : Nat} {x : Int}
    (hu : now ≤ (acc e u).last_fee_slot) (hl : now ≤ (acc e l).last_fee_slot)
    (h : tradeFill M e l u now o p x = .ok e') : Up e e' := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨es, una, lna⟩, h2, fee, hf, g, _, _, _, ec, h3, h4⟩ := h
  exact (tradeSettle_up_none_due hu hl h2).trans
    ((tradeCommit_up (tradeFee_lt hf) h3).trans (tradeAfter_up h4))

/-- Harness 125 (`kani.rs:6701`), trade half (`trade_credit >= 0`), for every maintenance fee
    rate, every engine, every pair of accounts, every matcher, size, price and slot, and every
    prior credit balance: when the trade happens no later than the slot in which both sides'
    maintenance fee was last settled, a successful trade never lowers ANY account's
    `fee_credits` and never pushes one outside `i128`. Kept hypotheses: `now_slot ≤
    last_fee_slot` for the user and the LP — in the harness both accounts are opened and funded
    at slot 100 (`add_user`/`add_lp` set `last_fee_slot = current_slot`, `colada.rs:1104, 1165`)
    and the trade is at slot 100; with a later trade slot `execute_trade` first charges the fee
    accrued since then (`colada.rs:3125–3126`) — and the prior balance is an `i128` (the
    field's type). Dropped: fee rate 1, the fixed capitals and amounts, MAX_ACCOUNTS = 4. -/
theorem execute_trade_fee_credits_up_none_due {matcher : MatchingEngine} {l u now o : Nat}
    {size : Int}
    (hu : now ≤ (acc e u).last_fee_slot) (hl : now ≤ (acc e l).last_fee_slot)
    (h : execute_trade M matcher e l u now o size = .ok e') (j : Nat)
    (hj : InR (acc e j).fee_credits) :
    (acc e j).fee_credits ≤ (acc e' j).fee_credits ∧ (acc e' j).fee_credits ≤ I128_MAX := by
  have hup : Up e e' := by
    unfold execute_trade at h
    simp only [ex_bind_ok] at h
    obtain ⟨e1, h1, _, _, x, _, b, _, h⟩ := h
    unfold set_current_slot_monotonic at h1
    split at h1
    · cases h1
    cases h1
    have u1 : Up e { e with current_slot := now } := ⟨fcup_of_eq fun _ => rfl, rfl⟩
    cases b with
    | false => simp only [Bool.not_false, ite_true] at h; cases h; exact u1
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
      exact u1.trans (tradeFill_up_none_due hu hl h)
  obtain ⟨r, m⟩ := hup.1 j hj
  exact ⟨m, r.2⟩

end trade

end ColadaEngine.Percolator.Kani
