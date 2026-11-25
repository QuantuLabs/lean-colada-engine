/-
  Kani harness 11 `pnl_withdrawal_requires_warmup` (`kani.rs:936`), the last step: the full
  settlement `touch_account_full` (`colada.rs:2604`) of a used, flat account whose funding
  snapshot equals the global index (the harness's fresh account) always succeeds, so the
  withdrawal's error is `InsufficientBalance` with only the harness's own setup as hypotheses.
-/
import ColadaEngine.Percolator.Kani.FinalFA4

namespace ColadaEngine.Percolator.Kani.FinalFA5
open ColadaEngine.Percolator ColadaEngine.Percolator.Local ColadaEngine.Percolator.Kani.Part1P3
set_option autoImplicit false

/-- A step that keeps account `i`'s slot occupancy and its position. -/
def Flat (M i : Nat) (e e' : RiskEngine) : Prop :=
  is_used M e' i = is_used M e i ∧ (acc e' i).position_size = (acc e i).position_size

theorem Flat.rfl' {M i : Nat} {e : RiskEngine} : Flat M i e e := ⟨rfl, rfl⟩

theorem Flat.trans {M i : Nat} {a b c : RiskEngine} (h1 : Flat M i a b) (h2 : Flat M i b c) :
    Flat M i a c := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem flat_modAcc (M : Nat) (e : RiskEngine) (i : Nat) (f : Account → Account)
    (hf : ∀ a, (f a).position_size = a.position_size) : Flat M i e (modAcc e i f) := by
  refine ⟨rfl, ?_⟩
  rw [acc_modAcc]
  split
  · exact hf _
  · rfl

theorem flat_set_capital (M : Nat) (e : RiskEngine) (i c : Nat) : Flat M i e (set_capital e i c) :=
  Flat.trans ⟨rfl, rfl⟩ (flat_modAcc M _ _ _ (fun _ => rfl))

theorem flat_set_pnl (M : Nat) (e : RiskEngine) (i : Nat) (p : Int) : Flat M i e (set_pnl e i p) :=
  Flat.trans ⟨rfl, rfl⟩ (flat_modAcc M _ _ _ (fun _ => rfl))

theorem flat_credit (M : Nat) (e : RiskEngine) (i p : Nat) : Flat M i e (creditInsurance e p) :=
  ⟨rfl, rfl⟩

theorem flat_pay_fee_debt (M : Nat) (e : RiskEngine) (i : Nat) :
    Flat M i e (pay_fee_debt_from_capital e i) := by
  unfold pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · exact (flat_set_capital M _ _ _).trans ((flat_credit M _ i _).trans
        (flat_modAcc M _ _ _ (fun _ => rfl)))
    · exact Flat.rfl'
  · exact Flat.rfl'

theorem flat_settleLoss (M : Nat) (e : RiskEngine) (i : Nat) : Flat M i e (settleLossCore e i) := by
  unfold settleLossCore lossPayStep
  dsimp only
  split
  · have key : ∀ x, Flat M i e x →
        Flat M i e (if (acc x i).pnl < 0 then set_pnl x i 0 else x) := fun x hx => by
      split
      · exact hx.trans (flat_set_pnl M _ _ _)
      · exact hx
    apply key
    split
    · exact (flat_set_capital M _ _ _).trans (flat_set_pnl M _ _ _)
    · exact Flat.rfl'
  · exact Flat.rfl'

theorem flat_warmupConvert (M : Nat) (e : RiskEngine) (i : Nat) :
    Flat M i e (warmupConvertCore e i) := by
  unfold warmupConvertCore
  dsimp only
  split
  · refine Flat.trans ?_ (flat_modAcc M _ _ _ (fun _ => rfl))
    refine Flat.trans ?_ (flat_modAcc M _ _ _ (fun _ => rfl))
    split
    · exact (flat_set_pnl M _ _ _).trans ((flat_set_capital M _ _ _).trans (flat_pay_fee_debt M _ _))
    · exact Flat.rfl'
  · exact Flat.rfl'

theorem flat_feeCharge (M : Nat) (e : RiskEngine) (i now dt : Nat) :
    Flat M i e (maintenanceFeeCharge e i now dt).1 := by
  unfold maintenanceFeeCharge
  dsimp only
  generalize hx : modAcc e i _ = x
  have k1 : Flat M i e x := by rw [← hx]; exact flat_modAcc M _ _ _ (fun _ => rfl)
  split
  · have key : ∀ (c p : Nat) (f : Account → Account), (∀ a, (f a).position_size = a.position_size) →
        Flat M i e (modAcc (creditInsurance (set_capital x i c) p) i f) := fun c p f hf =>
      k1.trans ((flat_set_capital M x i c).trans ((flat_credit M _ i p).trans (flat_modAcc M _ i f hf)))
    exact key _ _ _ (fun _ => rfl)
  · exact k1

/-- The situation: slot `i` is used and its account holds no position. -/
def U (M i : Nat) (e : RiskEngine) : Prop :=
  is_used M e i = true ∧ (acc e i).position_size = 0

theorem U.of_flat {M i : Nat} {e e' : RiskEngine} (h : U M i e) (k : Flat M i e e') : U M i e' :=
  ⟨k.1.trans h.1, k.2.trans h.2⟩

/-- `is_used` is false past `MAX_ACCOUNTS`. -/
theorem lt_of_used {M i : Nat} {e : RiskEngine} (h : is_used M e i = true) : i < M := by
  unfold is_used at h
  split at h
  · cases h
  · omega

/-- Harness 11's remaining step: for every engine, every `MAX_ACCOUNTS`, slot and oracle, the full
    settlement of a used, flat account whose funding snapshot equals the global index (no funding
    owed) succeeds. A user without a position can always be settled.
    Hypotheses: `hu` the slot is used and flat (the harness's freshly added account);
    `hfi` its funding snapshot is the global index and the index is an `i128` (both 0 on a new
    engine). -/
theorem touch_full_flat_ok (M idx now o : Nat) (e : RiskEngine) (hu : U M idx e)
    (hfi : (acc e idx).funding_index = e.funding_index_qpb_e6) (hfw : InI 128 e.funding_index_qpb_e6) :
    ∃ et, touch_account_full M { e with current_slot := now } idx now o = .ok et := by
  have hM := lt_of_used hu.1
  have hs : set_current_slot_monotonic { e with current_slot := now } now =
      .ok { e with current_slot := now } := by
    unfold set_current_slot_monotonic; rw [if_neg (Nat.lt_irrefl _)]
  generalize hE1 : ({ e with current_slot := now } : RiskEngine) = E1 at hs
  have hu1 : U M idx E1 := by rw [← hE1]; exact hu
  have hfi1 : (acc E1 idx).funding_index = E1.funding_index_qpb_e6 := by rw [← hE1]; exact hfi
  have hfw1 : InI 128 E1.funding_index_qpb_e6 := by rw [← hE1]; exact hfw
  -- funding: a zero index move pays nothing
  have h2 : touch_account M E1 idx =
      .ok (modAcc E1 idx fun a => { a with funding_index := E1.funding_index_qpb_e6 }) := by
    unfold touch_account settle_account_funding
    rw [if_neg (by simp [hu1.1])]
    have hz : i128_checked_sub E1.funding_index_qpb_e6 (acc E1 idx).funding_index = some 0 := by
      rw [hfi1]; unfold i128_checked_sub chkI; simp only [Int.sub_self]; rfl
    simp only [hz, okOr, bind, Except.bind]
    unfold fundingPayStep
    rw [if_neg (by simp)]
    rfl
  generalize hE2 : modAcc E1 idx (fun a => { a with funding_index := E1.funding_index_qpb_e6 }) = E2 at h2
  have hu2 : U M idx E2 := hu1.of_flat (by rw [← hE2]; exact flat_modAcc M _ _ _ (fun _ => rfl))
  -- mark settlement of a flat position only moves the entry price
  have h3 : settle_mark_to_oracle M E2 idx o =
      .ok (modAcc E2 idx fun a => { a with entry_price := o }) := by
    unfold settle_mark_to_oracle
    rw [if_neg (by simp [hu2.1]; omega), if_pos hu2.2]
  generalize hE3 : modAcc E2 idx (fun a => { a with entry_price := o }) = E3 at h3
  have hu3 : U M idx E3 := hu2.of_flat (by rw [← hE3]; exact flat_modAcc M _ _ _ (fun _ => rfl))
  -- warmup restart, whatever the PnL did
  have h4 : ∀ b : Bool, ∃ E4, restartWarmupIf M E3 idx b = .ok E4 ∧ U M idx E4 := by
    intro b
    unfold restartWarmupIf
    cases b
    · exact ⟨E3, rfl, hu3⟩
    · rw [if_pos rfl]
      unfold Local.update_warmup_slope
      rw [if_neg (by simp [hu3.1])]
      exact ⟨_, rfl, hu3.of_flat (flat_modAcc M _ _ _ (fun _ => rfl))⟩
  obtain ⟨E4, h4, hu4⟩ := h4 (decide (availGross (acc E3 idx) > availGross (acc E2 idx)))
  -- the maintenance fee of a flat account never trips the margin check
  have h5 : ∃ E5 p, Local.settle_maintenance_fee M E4 idx now o = .ok (E5, p) ∧ U M idx E5 := by
    unfold Local.settle_maintenance_fee
    rw [if_neg (by simp [hu4.1]; omega)]
    dsimp only
    split
    · exact ⟨E4, 0, rfl, hu4⟩
    · have k := flat_feeCharge M E4 idx now (u64_sat_sub now (acc E4 idx).last_fee_slot)
      have hu5 := hu4.of_flat k
      rw [if_neg (by rw [hu5.2]; simp)]
      exact ⟨_, _, rfl, hu5⟩
  obtain ⟨E5, p5, h5, hu5⟩ := h5
  have h6 : settle_warmup_to_capital M E5 idx = .ok (warmupConvertCore (settleLossCore E5 idx) idx) := by
    unfold settle_warmup_to_capital
    rw [if_neg (by simp [hu5.1])]
  have hu7 : U M idx (pay_fee_debt_from_capital (warmupConvertCore (settleLossCore E5 idx) idx) idx) :=
    hu5.of_flat ((flat_settleLoss M _ _).trans ((flat_warmupConvert M _ _).trans (flat_pay_fee_debt M _ _)))
  refine ⟨pay_fee_debt_from_capital (warmupConvertCore (settleLossCore E5 idx) idx) idx, ?_⟩
  unfold touch_account_full
  simp only [hs, h2, h3, h4, h5, h6, bind, Except.bind]
  rw [if_neg (by rw [hu7.2]; simp)]
  rfl

/-- Harness 11, error variant, with only the harness's own setup: for every engine, every
    `MAX_ACCOUNTS`, PnL, amount and slot, a used, flat account with no capital, no funding owed and
    a warmup clock starting no earlier than `now` that asks for a positive amount under valid
    guards is refused with exactly `InsufficientBalance`: unvested profit is never paid out.
    Hypotheses: `hu`, `hfi`, `hfw` as in `touch_full_flat_ok`; `hcap`, `hstart`, `hper`, `hamt`,
    `hcs`, `ho`, `hfresh`, `hsweep` as in `withdraw_unvested_insufficient` (the harness: new
    engine at slot 0, capital 0, oracle 10^6, amount in (0, 10 000)). -/
theorem withdraw_unvested_insufficient_flat {M : Nat} {e : RiskEngine} {idx amount now o : Nat}
    (hu : U M idx e) (hfi : (acc e idx).funding_index = e.funding_index_qpb_e6)
    (hfw : InI 128 e.funding_index_qpb_e6)
    (hcap : (acc e idx).capital = 0) (hstart : now ≤ (acc e idx).warmup_started_at_slot)
    (hper : 0 < e.params.warmup_period_slots) (hamt : 0 < amount)
    (hcs : e.current_slot ≤ now) (ho : ¬(o = 0 ∨ o > MAX_ORACLE_PRICE))
    (hfresh : require_fresh_crank { e with current_slot := now } now = .ok ())
    (hsweep : require_recent_full_sweep { e with current_slot := now } now = .ok ()) :
    withdraw M e idx amount now o = .error .InsufficientBalance := by
  obtain ⟨et, ht⟩ := touch_full_flat_ok M idx now o e hu hfi hfw
  exact FinalFA4.withdraw_unvested_insufficient hcap hstart hper hamt hcs ho hfresh hsweep hu.1 ht

end ColadaEngine.Percolator.Kani.FinalFA5
