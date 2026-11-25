/-
  Kani harness 126 (`proof_gap5_fee_credits_saturating_near_max`), the whole `execute_trade`:
  about wt/i's model (`Percolator/Trading.lean`, `Local` copies) and its step lemmas
  (`Percolator/Proofs/Trading.lean`). See `docs/scope/r5.md`.
-/
import ColadaEngine.Percolator.Kani.Part3R3b

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator ColadaEngine.Percolator.Local

/-! ## Fee credits only go up (when no maintenance fee is charged) -/

/-- An `i128` value. -/
def InR (x : Int) : Prop := I128_MIN ≤ x ∧ x ≤ I128_MAX

/-- No account's `fee_credits` goes down from `e` to `e'`, and every `i128` balance stays one. -/
def FCUp (e e' : RiskEngine) : Prop :=
  ∀ j, InR (acc e j).fee_credits → InR (acc e' j).fee_credits ∧
    (acc e j).fee_credits ≤ (acc e' j).fee_credits

theorem FCUp.refl (e : RiskEngine) : FCUp e e := fun _ h => ⟨h, Int.le_refl _⟩

theorem FCUp.trans {a b c : RiskEngine} (h1 : FCUp a b) (h2 : FCUp b c) : FCUp a c := by
  intro j hj
  obtain ⟨r1, m1⟩ := h1 j hj
  obtain ⟨r2, m2⟩ := h2 j r1
  exact ⟨r2, Int.le_trans m1 m2⟩

theorem fcup_of_eq {e e' : RiskEngine} (h : ∀ j, (acc e' j).fee_credits = (acc e j).fee_credits) :
    FCUp e e' := fun j hj => by rw [h j]; exact ⟨hj, Int.le_refl _⟩

/-- A write to account `i` that keeps (or raises within `i128`) that account's credits. -/
theorem fcup_modAcc {e : RiskEngine} {i : Nat} {f : Account → Account}
    (hf : InR (acc e i).fee_credits → InR (f (acc e i)).fee_credits ∧
      (acc e i).fee_credits ≤ (f (acc e i)).fee_credits) :
    FCUp e (modAcc e i f) := by
  intro j hj
  rw [acc_modAcc]
  split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hf hj
  · exact ⟨hj, Int.le_refl _⟩

theorem fcup_modAcc_same {e : RiskEngine} {i : Nat} {f : Account → Account}
    (hf : ∀ a, (f a).fee_credits = a.fee_credits) : FCUp e (modAcc e i f) :=
  fcup_modAcc (fun h => by rw [hf]; exact ⟨h, Int.le_refl _⟩)

theorem fcup_set_pnl {e : RiskEngine} {i : Nat} {p : Int} : FCUp e (set_pnl e i p) :=
  fcup_of_eq fun _ => fee_credits_set_pnl

theorem fcup_set_capital {e : RiskEngine} {i c : Nat} : FCUp e (set_capital e i c) :=
  fcup_of_eq fun _ => fee_credits_set_capital

theorem fcup_creditInsurance {e : RiskEngine} {p : Nat} : FCUp e (creditInsurance e p) :=
  fcup_of_eq fun _ => rfl

theorem satI_inR (x : Int) : InR (satI 128 x) := by
  unfold InR satI I128_MIN I128_MAX
  simp only [show (128 - 1 : Nat) = 127 from rfl]
  split
  · omega
  · split <;> omega

/-- Paying `pay ≤ debt` of a negative credit balance never lowers it (`as i128` included:
    only `pay = 2^127` wraps, and then the balance is `i128::MIN`). -/
theorem pay_credit_up {fc : Int} {pay : Nat} (hr : InR fc) (hn : fc < 0)
    (hp : pay ≤ neg_i128_to_u128 fc) :
    InR (i128_sat_add fc (u128_as_i128 pay)) ∧ fc ≤ i128_sat_add fc (u128_as_i128 pay) := by
  refine ⟨satI_inR _, ?_⟩
  have hle := neg_i128_to_u128_le hn hr.1
  have hp' : (pay : Int) ≤ -fc := Int.le_trans (Int.ofNat_le.mpr hp) hle
  unfold i128_sat_add u128_as_i128 wrapI wrapU satI
  have hr2 : ((pay : Int) % ((2 ^ 128 : Nat) : Int)).toNat = pay := by
    unfold InR I128_MIN at hr; omega
  rw [hr2]
  unfold InR I128_MIN I128_MAX at hr
  simp only [show (128 - 1 : Nat) = 127 from rfl]
  split
  · split
    · omega
    · split <;> omega
  · split
    · omega
    · split <;> omega

theorem fcup_pay_fee_debt {e : RiskEngine} {i : Nat} : FCUp e (pay_fee_debt_from_capital e i) := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · rename_i hneg _
      refine FCUp.trans (FCUp.trans fcup_set_capital fcup_creditInsurance) (fcup_modAcc ?_)
      intro hr
      have hfc : (acc (creditInsurance (set_capital e i
          (u128_sat_sub (acc e i).capital (min (neg_i128_to_u128 (acc e i).fee_credits)
            (acc e i).capital))) (min (neg_i128_to_u128 (acc e i).fee_credits) (acc e i).capital))
          i).fee_credits = (acc e i).fee_credits := by
        rw [creditInsurance_acc, fee_credits_set_capital]
      rw [hfc] at hr ⊢
      exact pay_credit_up hr hneg.1 (Nat.min_le_left _ _)
    · exact FCUp.refl _
  · exact FCUp.refl _

/-! ### Each step of `execute_trade` -/

section steps
variable {M : Nat} {e e' : RiskEngine} {i : Nat}

/-- A step that keeps every credit balance from going down and leaves the parameters alone. -/
def Up (e e' : RiskEngine) : Prop := FCUp e e' ∧ e'.params = e.params

theorem Up.refl (e : RiskEngine) : Up e e := ⟨FCUp.refl e, rfl⟩
theorem Up.trans {a b c : RiskEngine} (h1 : Up a b) (h2 : Up b c) : Up a c :=
  ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

theorem up_modAcc_same {f : Account → Account} (hf : ∀ a, (f a).fee_credits = a.fee_credits) :
    Up e (modAcc e i f) := ⟨fcup_modAcc_same hf, rfl⟩
theorem up_set_pnl {p : Int} : Up e (set_pnl e i p) := ⟨fcup_set_pnl, rfl⟩
theorem up_set_capital {c : Nat} : Up e (set_capital e i c) := ⟨fcup_set_capital, rfl⟩
theorem up_pay_fee_debt : Up e (pay_fee_debt_from_capital e i) := by
  refine ⟨fcup_pay_fee_debt, ?_⟩
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · rfl
    · rfl
  · rfl

theorem fundingPayStep_up {d : Int} (hs : fundingPayStep e i d = .ok e') : Up e e' := by
  unfold fundingPayStep at hs
  split at hs
  · simp only [ex_bind_ok] at hs
    obtain ⟨_, _, hs⟩ := hs
    split at hs
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at hs)
    · obtain ⟨_, _, _, _, np, _, rfl⟩ := hs; exact up_set_pnl
    · obtain ⟨_, _, np, _, rfl⟩ := hs; exact up_set_pnl
  · simp only [ex_pure_ok] at hs; subst hs; exact Up.refl _

theorem touch_account_up (hs : touch_account M e i = .ok e') : Up e e' := by
  unfold touch_account at hs
  split at hs
  · cases hs
  unfold settle_account_funding at hs
  simp only [ex_bind_ok, ex_pure_ok] at hs
  obtain ⟨_, _, e1, h1, rfl⟩ := hs
  exact (fundingPayStep_up h1).trans (up_modAcc_same fun _ => rfl)

theorem settle_mark_to_oracle_up {o : Nat} (hs : settle_mark_to_oracle M e i o = .ok e') :
    Up e e' := by
  unfold settle_mark_to_oracle at hs
  split at hs
  · cases hs
  split at hs
  · cases hs; exact up_modAcc_same fun _ => rfl
  simp only [ex_bind_ok, ex_pure_ok, okOr_ok] at hs
  obtain ⟨_, _, np, _, rfl⟩ := hs
  exact up_set_pnl.trans (up_modAcc_same fun _ => rfl)

theorem update_warmup_slope_up (hs : update_warmup_slope M e i = .ok e') : Up e e' := by
  unfold update_warmup_slope at hs
  split at hs
  · cases hs
  · cases hs; exact up_modAcc_same fun _ => rfl

theorem restartWarmupIf_up {b : Bool} (hs : restartWarmupIf M e i b = .ok e') : Up e e' := by
  unfold restartWarmupIf at hs
  split at hs
  · exact update_warmup_slope_up hs
  · cases hs; exact Up.refl _

theorem satI_self {x : Int} (h : InR x) : satI 128 x = x := by
  unfold InR I128_MIN I128_MAX at h
  unfold satI
  simp only [show (128 - 1 : Nat) = 127 from rfl]
  split
  · omega
  · split <;> omega

/-- With no maintenance fee rate, the charge step never lowers credits: the charge is 0 and a
    pre-existing debt is only paid down. -/
theorem maintenanceFeeCharge_up {now dt : Nat} (hr : e.params.maintenance_fee_per_slot = 0) :
    Up e (maintenanceFeeCharge e i now dt).1 := by
  unfold maintenanceFeeCharge; dsimp only
  rw [hr]
  have h0 : u128_as_i128 (u128_sat_mul 0 dt) = 0 := by
    unfold u128_sat_mul satU u128_as_i128 wrapI wrapU; simp
  rw [h0]
  generalize hE : (modAcc e i fun a =>
      { a with last_fee_slot := now, fee_credits := i128_sat_sub a.fee_credits 0 }) = E
  have hup : Up e E := by
    subst hE
    refine ⟨fcup_modAcc fun h => ?_, rfl⟩
    show InR (i128_sat_sub (acc e i).fee_credits 0) ∧ _ ≤ i128_sat_sub (acc e i).fee_credits 0
    unfold i128_sat_sub; rw [Int.sub_zero, satI_self h]; exact ⟨h, Int.le_refl _⟩
  split
  · rename_i hneg
    dsimp only
    refine hup.trans ((up_set_capital.trans ⟨fcup_creditInsurance, rfl⟩).trans ⟨fcup_modAcc ?_, rfl⟩)
    intro hrr
    have hfc : (acc (creditInsurance (set_capital E i
        (u128_sat_sub (acc E i).capital (min (neg_i128_to_u128 (acc E i).fee_credits)
          (acc E i).capital))) (min (neg_i128_to_u128 (acc E i).fee_credits) (acc E i).capital))
        i).fee_credits = (acc E i).fee_credits := by
      rw [creditInsurance_acc, fee_credits_set_capital]
    rw [hfc] at hrr ⊢
    exact pay_credit_up hrr hneg (Nat.min_le_left _ _)
  · exact hup

theorem settle_maintenance_fee_up {now o paid : Nat} (hr : e.params.maintenance_fee_per_slot = 0)
    (hs : settle_maintenance_fee M e i now o = .ok (e', paid)) : Up e e' := by
  unfold settle_maintenance_fee at hs
  split at hs
  · cases hs
  dsimp only at hs
  split at hs
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hs; rw [← hs.1]; exact Up.refl _
  split at hs
  · cases hs
  · simp only [Except.ok.injEq] at hs
    have : e' = (maintenanceFeeCharge e i now (u64_sat_sub now (acc e i).last_fee_slot)).1 := by
      rw [hs]
    rw [this]; exact maintenanceFeeCharge_up hr

theorem settleLossCore_up : Up e (settleLossCore e i) := by
  have hl : Up e (lossPayStep e i) := by
    unfold lossPayStep; dsimp only
    split
    · exact up_set_capital.trans up_set_pnl
    · exact Up.refl _
  unfold settleLossCore
  split
  · dsimp only
    split
    · exact hl.trans up_set_pnl
    · exact hl
  · exact Up.refl _

theorem settle_loss_only_up (hs : settle_loss_only M e i = .ok e') : Up e e' := by
  unfold settle_loss_only at hs
  split at hs
  · cases hs
  · cases hs; exact settleLossCore_up

theorem warmupConvertCore_up : Up e (warmupConvertCore e i) := by
  unfold warmupConvertCore
  dsimp only
  split
  · refine Up.trans ?_ (up_modAcc_same fun _ => rfl)
    refine Up.trans ?_ (up_modAcc_same fun _ => rfl)
    split
    · exact (up_set_pnl.trans up_set_capital).trans up_pay_fee_debt
    · exact Up.refl _
  · exact Up.refl _

theorem settle_warmup_to_capital_up (hs : settle_warmup_to_capital M e i = .ok e') : Up e e' := by
  unfold settle_warmup_to_capital at hs
  split at hs
  · cases hs
  · cases hs; exact settleLossCore_up.trans warmupConvertCore_up

end steps

/-! ### The trade -/

section trade
variable {M : Nat} {e e' : RiskEngine}

theorem tradeSettle_up {l u now o una lna : Nat} (hr : e.params.maintenance_fee_per_slot = 0)
    (h : tradeSettle M e l u now o = .ok (e', una, lna)) : Up e e' := by
  unfold tradeSettle at h
  simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := h
  subst he
  have u6 := (touch_account_up h1).trans <| (touch_account_up h2).trans <|
    (settle_mark_to_oracle_up h3).trans <| (settle_mark_to_oracle_up h4).trans <|
    (restartWarmupIf_up h5).trans (restartWarmupIf_up h6)
  have u7 := settle_maintenance_fee_up (by rw [u6.2]; exact hr) h7
  have u8 := settle_maintenance_fee_up (by rw [u7.2, u6.2]; exact hr) h8
  exact u6.trans (u7.trans u8)

/-- The commit credits the trading fee (`< 2^127`, so `fee as i128` is the fee) to the user's
    credits with a saturating add, and copies every other balance. -/
theorem tradeCommit_up {l u o fee : Nat} {ou ol : Int} {g : TradeLegs} (hf : fee < 2 ^ 127)
    (h : tradeCommit e l u o fee ou ol g = .ok e') : Up e e' := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨oi, _, net, _, sa, _, rfl⟩ := h
  refine ⟨fun j hj => ?_, rfl⟩
  show InR (acc (setAcc (setAcc e u _) l _) j).fee_credits ∧
    (acc e j).fee_credits ≤ (acc (setAcc (setAcc e u _) l _) j).fee_credits
  rw [acc_setAcc]
  split
  · rename_i hh; obtain ⟨rfl, _⟩ := hh; exact ⟨hj, Int.le_refl _⟩
  · rw [acc_setAcc]
    split
    · rename_i hh; obtain ⟨rfl, _⟩ := hh
      dsimp only
      rw [u128_as_i128_small hf]
      refine ⟨satI_inR _, ?_⟩
      unfold InR I128_MIN I128_MAX at hj
      unfold i128_sat_add satI
      simp only [show (128 - 1 : Nat) = 127 from rfl]
      split
      · omega
      · split <;> omega
    · exact ⟨hj, Int.le_refl _⟩

theorem tradeAfter_up {l u una lna : Nat} {g : TradeLegs}
    (h : tradeAfter M e l u g una lna = .ok e') : Up e e' := by
  unfold tradeAfter at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  exact (restartWarmupIf_up h1).trans <| (restartWarmupIf_up h2).trans <|
    (settle_loss_only_up h3).trans <| (settle_loss_only_up h4).trans <|
    (settle_warmup_to_capital_up h5).trans <| (settle_warmup_to_capital_up h6).trans <|
    (update_warmup_slope_up h7).trans (update_warmup_slope_up h)

theorem tradeFill_up {l u now o p : Nat} {x : Int} (hr : e.params.maintenance_fee_per_slot = 0)
    (h : tradeFill M e l u now o p x = .ok e') : Up e e' := by
  unfold tradeFill at h
  simp only [ex_bind_ok] at h
  obtain ⟨⟨es, una, lna⟩, h2, fee, hf, g, _, _, _, ec, h3, h4⟩ := h
  exact (tradeSettle_up hr h2).trans ((tradeCommit_up (tradeFee_lt hf) h3).trans (tradeAfter_up h4))

/-- Harness 126 (`kani.rs:6766`), whole `execute_trade`, for every engine, every pair of
    accounts, every matcher, size, price and slot, and every prior credit balance: a successful
    trade never lowers ANY account's `fee_credits` (in particular the user's, which receives the
    trading fee) and never pushes one outside `i128` (no wrap at `i128::MAX`). Kept hypotheses:
    the market charges no maintenance fee (`maintenance_fee_per_slot = 0`, Kani's `test_params`,
    `kani.rs:46`; with a nonzero fee the trade first settles the maintenance fee accrued since
    `last_fee_slot`, `colada.rs:3125`, before adding the trading fee, `colada.rs:3350`) — and
    the prior balance is an `i128` (the field's type). Dropped: credits = i128::MAX − 100, size 50,
    price 10^6, the fixed capitals, MAX_ACCOUNTS = 4. -/
theorem execute_trade_fee_credits_up {matcher : MatchingEngine} {l u now o : Nat} {size : Int}
    (hr : e.params.maintenance_fee_per_slot = 0)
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
      exact u1.trans (tradeFill_up hr h)
  obtain ⟨r, m⟩ := hup.1 j hj
  exact ⟨m, r.2⟩

end trade

end ColadaEngine.Percolator.Kani
