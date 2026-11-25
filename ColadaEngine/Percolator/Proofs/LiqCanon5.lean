/-
  `liquidate_at_oracle` (colada.rs:2242) keeps the canonical invariant for every state and every
  `MAX_ACCOUNTS`, under the liquidation hypothesis `LiqHyp`: the slot update, the liquidation touch,
  the margin check, the full close or the partial slice, the liquidation fee, the fallback close
  with its second fee, and the lifetime counter.
-/
import ColadaEngine.Percolator.Proofs.LiqCanon4
namespace ColadaEngine.Percolator.FR
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.FS
/-- Moving the engine clock forward (`set_current_slot_monotonic`, colada.rs:711) touches no
    balance: the invariant, the accounts, the used bitmap and the positive-PnL total are unchanged. -/
theorem slot_canon {M : Nat} {e e0 : RiskEngine} {now : Nat} (hinv : CanonInv M e)
    (h : set_current_slot_monotonic e now = .ok e0) :
    CanonInv M e0 ∧ e0.accounts = e.accounts ∧ e0.used = e.used ∧ e0.pnl_pos_tot = e.pnl_pos_tot := by
  unfold set_current_slot_monotonic at h
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h; subst h; exact ⟨hinv, rfl, rfl, rfl⟩

/-- Writing an account's capital leaves its PnL and its reserved PnL unchanged. -/
theorem set_capital_res (e : RiskEngine) (idx c : Nat) :
    (acct (set_capital e idx c) idx).reserved_pnl = (acct e idx).reserved_pnl ∧
      (acct (set_capital e idx c) idx).pnl = (acct e idx).pnl := by
  by_cases hsz : idx < e.accounts.size
  · unfold set_capital; dsimp only; rw [acct_setAcct_same (by exact hsz)]; exact ⟨rfl, rfl⟩
  · have : acct (set_capital e idx c) idx = acct e idx := by
      unfold set_capital acct setAcct
      simp [Array.getD_eq_getD_getElem?, hsz]
    rw [this]; exact ⟨rfl, rfl⟩

/-- The liquidation fee (`charge_liquidation_fee_delta`, colada.rs:2011) only moves capital to the
    insurance fund: the account's PnL, its reserved PnL and the used bitmap are unchanged. -/
theorem fee_frame {e e' : RiskEngine} {idx t o p f : Nat}
    (h : (charge_liquidation_fee_delta idx t o p).exec e = (.ok f, e')) :
    (acct e' idx).reserved_pnl = (acct e idx).reserved_pnl ∧ e'.used = e.used ∧
      (acct e' idx).pnl = (acct e idx).pnl := by
  unfold charge_liquidation_fee_delta at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  rw [exec_bind] at h
  cases hs : liquidation_fee_for_abs e t o with
  | none => rw [hs] at h; cases h
  | some fee =>
    rw [hs] at h
    dsimp only [strict] at h
    rw [exec_pure] at h
    dsimp only at h
    split at h
    · rw [exec_pure] at h; cases h; exact ⟨rfl, rfl, rfl⟩
    · split at h
      · rw [exec_pure] at h; cases h; exact ⟨rfl, rfl, rfl⟩
      · rw [exec_bind, exec_set] at h
        dsimp only at h
        rw [exec_pure] at h
        cases h
        exact ⟨(set_capital_res _ _ _).1, rfl, (set_capital_res _ _ _).2⟩

/-- Counting one more liquidation (`lifetime_liquidations`) moves no money: the invariant is unchanged. -/
theorem fin_modify {M : Nat} {E e' : RiskEngine} {b : Bool} (hc : CanonInv M E)
    (h : (do modify (fun e : RiskEngine => { e with lifetime_liquidations := u64_sat_add e.lifetime_liquidations 1 })
             pure true : EngM Bool).exec E = (.ok b, e')) : CanonInv M e' := by
  obtain ⟨_, E5, h5, h⟩ := Kani.Q7c.ok_bind h
  rw [exec_pure] at h; simp only [Prod.mk.injEq] at h; rw [← h.2]
  have h6 : E5 = { E with lifetime_liquidations := u64_sat_add E.lifetime_liquidations 1 } :=
    (congrArg Prod.snd h5).symm
  rw [h6]; exact hc

/-- The liquidation hypothesis, stated once on the starting engine `e` for account `idx`, slot
    `now` and oracle price `o`, on the states the liquidation itself reaches:
    * after the slot update `e0`: the account's PnL is an `i128` (the Rust field type) and the
      positive-PnL total has room (`PnlPosRoom`, before and after `touch_account`);
    * after the liquidation touch `et`: the settled PnL keeps PA1/PA2 (`PnlOk`); the account holds
      no reserved PnL (only `set_reserved_pnl`, colada.rs:1407, writes it, and no step of the
      liquidation calls it); its position is below `2^127` in absolute value (the `i128` field;
      every position is at most `MAX_POSITION_ABS`); the open interest and the LP
      totals fit their `u128`/`i128` fields; the LP room `LpRoom` holds; and no close saturates the
      positive-PnL total (`CloseRoom` for the full close and for every slice);
    * after the first close and its fee: the fallback full close does not saturate it either.
    The slot update and the fee change none of these quantities (`slot_canon`, `fee_frame`); the
    closes keep the reserve at 0 and the PnL an `i128` (`close_core_canon`, `slice_core_canon`). -/
def LiqHyp (M idx now o : Nat) (e : RiskEngine) : Prop :=
  ∀ e0, set_current_slot_monotonic e now = .ok e0 →
    I128_MIN ≤ (acct e0 idx).pnl ∧ (acct e0 idx).pnl < 2 ^ 127 ∧ PnlPosRoom e0 ∧
    (∀ ef, Percolator.touch_account M e0 idx = .ok ef → PnlPosRoom ef) ∧
    ∀ u et, (KeeperLocal.touch_account_for_liquidation M idx now o).exec e0 = (.ok u, et) →
      PnlOk e0 idx (acct et idx).pnl ∧ (acct et idx).reserved_pnl = 0 ∧
      (acct et idx).position_size.natAbs < 2 ^ 127 ∧
      et.total_open_interest ≤ U128_MAX ∧ et.lp_sum_abs ≤ U128_MAX ∧ InI 128 et.net_lp_pos ∧
      LpRoom et idx ∧ CloseRoom et idx (fullCloseMark et idx o) ∧
      (∀ c, CloseRoom et idx (sliceMark et idx o c)) ∧
      ∀ r E1 t f E2, ((oracle_close_position_core M idx o).exec et = (.ok r, E1) ∨
          ∃ c, (oracle_close_position_slice_core M idx o c).exec et = (.ok r, E1)) →
        (charge_liquidation_fee_delta idx t o 0).exec E1 = (.ok f, E2) →
        CloseRoom E2 idx (fullCloseMark E2 idx o)

/-- **A liquidation keeps the canonical invariant** (`liquidate_at_oracle`, colada.rs:2242): from
    any engine satisfying `CanonInv` for any `MAX_ACCOUNTS`, a liquidation at the oracle that
    succeeds (whatever it returns: nothing to do, a full close, a partial close, with or without
    the fallback close) leaves an engine satisfying `CanonInv`: the vault, the capital and PnL
    totals, the open interest and LP aggregates, and every account's PnL, reserve and position
    still agree. Hypothesis: `LiqHyp`. -/
theorem liquidate_canon {M : Nat} {e e' : RiskEngine} {idx now o : Nat} {b : Bool}
    (hinv : CanonInv M e) (hyp : LiqHyp M idx now o e)
    (h : (liquidate_at_oracle M idx now o).exec e = (.ok b, e')) : CanonInv M e' := by
  unfold liquidate_at_oracle at h
  obtain ⟨_, e0, h0, h⟩ := Kani.Q7c.ok_bind h
  have hs0 := Kani.Q7c.liftStep_ok h0
  rw [exec_bind, exec_get] at h
  dsimp only at h
  rw [keeper_set_current_slot_monotonic_copy_eq] at hs0
  obtain ⟨hc0, -, -, -⟩ := slot_canon hinv hs0
  rw [keeper_acct_copy_eq, keeper_is_used_copy_eq] at h
  by_cases hg : idx ≥ M ∨ (!is_used M e0 idx) = true
  · simp only [hg, ↓reduceIte] at h
    rw [exec_pure] at h; simp only [Prod.mk.injEq] at h; rw [← h.2]; exact hc0
  simp only [hg, ↓reduceIte] at h
  have hu0 : is_used M e0 idx = true := by
    revert hg; cases is_used M e0 idx <;> simp
  by_cases ho : o = 0 ∨ o > MAX_ORACLE_PRICE
  · simp only [ho, ↓reduceIte] at h
    obtain ⟨_, _, hx, -⟩ := Kani.Q7c.ok_bind h
    cases hx
  simp only [ho, ↓reduceIte] at h
  by_cases hp0 : (acct e0 idx).position_size = 0
  · simp only [hp0, ↓reduceIte] at h
    rw [exec_pure] at h; simp only [Prod.mk.injEq] at h; rw [← h.2]; exact hc0
  simp only [hp0, ↓reduceIte] at h
  obtain ⟨u, et, ht, h⟩ := Kani.Q7c.ok_bind h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  obtain ⟨hpmin, hpw0, hr0, hrf0, hT⟩ := hyp e0 hs0
  obtain ⟨ef, -, -, hf, -⟩ := liq_touch_steps ht
  obtain ⟨hok, hres, hpw, hoiw, hlaw, hnetw, hlp, hfull, hslice, hpost⟩ := hT u et ht
  obtain ⟨hct, hut⟩ := touch_for_liquidation_canon hc0 hpmin hpw0 hf hr0 (hrf0 ef hf) ht hok
  have hAeq : (saturating_abs_i128 (acct et idx).position_size).toNat =
      (acct et idx).position_size.natAbs := TradeInv.sat_abs_toNat (hct.2.2 idx hut).2.2.1
  have hIn : InI 128 (acct et idx).position_size := by unfold InI; simp only [Nat.add_one_sub_one]; omega
  by_cases hm : KeeperLocal.is_above_maintenance_margin_mtm et (acct et idx) o = true
  · simp only [hm, ↓reduceIte] at h
    rw [exec_pure] at h; simp only [Prod.mk.injEq] at h; rw [← h.2]; exact hct
  simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
  generalize hca : compute_liquidation_close_amount et (acct et idx) o = ca at h
  obtain ⟨c, full⟩ := ca
  dsimp only at h
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte] at h
    rw [exec_pure] at h; simp only [Prod.mk.injEq] at h; rw [← h.2]; exact hct
  simp only [hc, ↓reduceIte] at h
  obtain ⟨hcle, -, -, hpart⟩ := liquidation_close_amount_spec et (acct et idx) o c full hIn hca
  rw [hAeq] at hcle hpart
  have hA0 : (acct et idx).position_size.natAbs ≠ 0 := by omega
  have hpos : (acct et idx).position_size ≠ 0 := by
    intro h0; rw [h0] at hA0; exact hA0 rfl
  cases full
  case' true =>
    simp only [↓reduceIte] at h
    obtain ⟨r, E1, h1, h⟩ := Kani.Q7c.ok_bind h
    have h1' : (oracle_close_position_core M idx o).exec et = (.ok r, E1) ∨
        ∃ c, (oracle_close_position_slice_core M idx o c).exec et = (.ok r, E1) := Or.inl h1
    obtain ⟨hE1, hu1, hres1, -, -, -, -, hrc⟩ := close_core_canon hct hut hpos hres hfull h1
  case' false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨l, E1, hl, h⟩ := Kani.Q7c.ok_bind h
    rw [exec_tryR] at hl
    have hlt := (hpart rfl hA0).1
    generalize hsl : (oracle_close_position_slice_core M idx o c).exec et = P at hl
    obtain ⟨res, s⟩ := P
    cases res
    · exact absurd (slice_no_error hct hut (by omega) hlt hpw hoiw hlaw hnetw hlp hsl) id
    rename_i r
    dsimp only at hl
    simp only [Prod.mk.injEq] at hl
    obtain ⟨hl1, hl2⟩ := hl
    cases hl1; subst hl2
    dsimp only at h
    rw [exec_bind, exec_pure] at h
    dsimp only at h
    have h1' : (oracle_close_position_core M idx o).exec et = (.ok r, s) ∨
        ∃ c, (oracle_close_position_slice_core M idx o c).exec et = (.ok r, s) := Or.inr ⟨c, hsl⟩
    obtain ⟨hE1, hu1, hres1, -, -, -, -, hrc⟩ :=
      slice_core_canon hct hut (by omega) hlt hpw hres (hslice c) hsl
  all_goals
    simp only [hrc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨f, E2, hfe, h⟩ := Kani.Q7c.ok_bind h
    have hu1' : is_used M _ idx = true := (is_used_congr hu1 idx).trans hut
    have hc2 := FM.liquidation_fee_canon hE1 hu1' hfe
    obtain ⟨hres2, hused2, -⟩ := fee_frame hfe
    have hu2 : is_used M E2 idx = true := (is_used_congr hused2 idx).trans hu1'
    have hroom2 := hpost _ _ _ _ _ h1' hfe
    rw [exec_bind, exec_get] at h
    dsimp only at h
    by_cases hp2 : (acct E2 idx).position_size = 0
    · simp only [hp2, ne_eq, not_true_eq_false, ↓reduceIte] at h
      exact fin_modify hc2 h
    simp only [hp2, ne_eq, not_false_eq_true, ↓reduceIte] at h
    by_cases hb : (!KeeperLocal.is_above_margin_bps_mtm E2 (acct E2 idx) o
        (u64_sat_add E2.params.maintenance_margin_bps E2.params.liquidation_buffer_bps)) = true
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨r2, E3, h3, h⟩ := Kani.Q7c.ok_bind h
      obtain ⟨hE3, hu3, -, -, -, -, -, hrc3⟩ :=
        close_core_canon hc2 hu2 hp2 (hres2.trans hres1) hroom2 h3
      simp only [hrc3, ↓reduceIte] at h
      obtain ⟨_, E4, h4, h⟩ := Kani.Q7c.ok_bind h
      have hu3' : is_used M E3 idx = true := (is_used_congr hu3 idx).trans hu2
      have hc4 := FM.liquidation_fee_canon hE3 hu3' h4
      exact fin_modify hc4 h
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      exact fin_modify hc2 h
/-- The size of a signed sum is at most the sum of the sizes. -/
theorem natAbs_sum_le (L : List Nat) (f : Nat → Int) :
    ((L.map f).sum).natAbs ≤ (L.map (fun i => (f i).natAbs)).sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- In a canonical engine the net LP position is at most the LP gross position, which is at most
    the total open interest. -/
theorem lp_abs_le_oi {M : Nat} {e : RiskEngine} (hinv : CanonInv M e) :
    e.net_lp_pos.natAbs ≤ e.lp_sum_abs ∧ e.lp_sum_abs ≤ e.total_open_interest := by
  obtain ⟨-, -, hoi, hnet, hla, -, -⟩ := hinv.1.1
  rw [hnet, hla, hoi]
  unfold sum_lp_pos sum_lp_abs sum_abs_pos slotSumI slotSum
  refine ⟨?_, TradeInv.sum_map_le (fun x _ => by dsimp only; split <;> omega)⟩
  refine Nat.le_trans (natAbs_sum_le _ _) (Nat.le_of_eq ?_)
  congr 1; apply List.map_congr_left; intro i _; dsimp only; split <;> rfl

/-- **Discharge of the size conjuncts of `LiqHyp` from one simple bound.** In a canonical engine
    whose total open interest is below `2^126` units (with every position at most
    `MAX_POSITION_ABS = 10^20 < 2^67`, this holds for any `MAX_ACCOUNTS < 2^59`), a used account's
    position is below `2^127` in absolute value, the open interest and the LP gross position fit a
    `u128`, the net LP position fits an `i128`, and the LP room `LpRoom` holds. The liquidation
    touch keeps the invariant (`touch_for_liquidation_canon`), so this applies to the state after
    the touch. -/
theorem liqHyp_bounds {M : Nat} {e : RiskEngine} {idx : Nat} (hinv : CanonInv M e)
    (hu : is_used M e idx = true) (hoi : e.total_open_interest < 2 ^ 126) :
    (acct e idx).position_size.natAbs < 2 ^ 127 ∧ e.total_open_interest ≤ U128_MAX ∧
      e.lp_sum_abs ≤ U128_MAX ∧ InI 128 e.net_lp_pos ∧ LpRoom e idx := by
  obtain ⟨hn, hl⟩ := lp_abs_le_oi hinv
  have hp : (acct e idx).position_size.natAbs ≤ e.total_open_interest := by
    rw [hinv.1.1.2.2.1]; exact le_slotSum M e idx (fun a => a.position_size.natAbs) hu
  unfold LpRoom InI Percolator.U128_MAX
  refine ⟨by omega, by omega, by omega, ⟨by omega, by omega⟩, fun _ => ⟨by omega, by omega⟩⟩
end ColadaEngine.Percolator.FR
