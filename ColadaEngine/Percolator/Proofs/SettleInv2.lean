/-
  The full settlement `touch_account_full` (colada.rs:2604) of an account that holds a position
  keeps Kani's `canonical_inv` (`CanonInv`, `Part2Q3.lean`), and so does `withdraw`
  (colada.rs:2747) from such an account.
-/
import ColadaEngine.Percolator.Proofs.SettleInv

namespace ColadaEngine.Percolator.FS
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3

/-- A settlement step of the shape of `touch_account` / `settle_mark_to_oracle` (a PnL write,
    then a field write that keeps PnL and reserve) keeps the reserve and keeps PnL an `i128`. -/
theorem pnlStep_acct {e e1 : RiskEngine} {i : Nat} {f : Account → Account}
    (hsz : i < e.accounts.size) (hw : PnlWrite e e1 i)
    (hf : ∀ a, (f a).pnl = a.pnl ∧ (f a).reserved_pnl = a.reserved_pnl) :
    (acct (Local.modAcc e1 i f) i).reserved_pnl = (acct e i).reserved_pnl ∧
      (I128_MIN ≤ (acct e i).pnl → (acct e i).pnl < 2 ^ 127 →
        I128_MIN ≤ (acct (Local.modAcc e1 i f) i).pnl ∧
          (acct (Local.modAcc e1 i f) i).pnl < 2 ^ 127) := by
  have hfr := pnlWrite_frame hsz hw
  have hsz1 : i < e1.accounts.size := by
    rcases hfr with h' | rfl
    · rw [h'.2.1]; exact hsz
    · exact hsz
  rw [acct_modAcc_self hsz1, (hf _).1, (hf _).2]
  rcases hfr with ⟨-, -, -, -, -, -, -, -, -, hr, -, -, -, -, -, -, -, hin⟩ | rfl
  · exact ⟨hr, fun _ _ => ⟨hin.1, hin.2⟩⟩
  · exact ⟨rfl, fun h1 h2 => ⟨h1, h2⟩⟩

theorem touch_account_acct {M : Nat} {e e' : RiskEngine} {i : Nat} (hsz : i < e.accounts.size)
    (h : Local.touch_account M e i = .ok e') :
    (acct e' i).reserved_pnl = (acct e i).reserved_pnl ∧
      (I128_MIN ≤ (acct e i).pnl → (acct e i).pnl < 2 ^ 127 →
        I128_MIN ≤ (acct e' i).pnl ∧ (acct e' i).pnl < 2 ^ 127) := by
  obtain ⟨-, e1, hw, rfl⟩ := touch_account_shape h
  exact pnlStep_acct hsz hw (fun _ => ⟨rfl, rfl⟩)

theorem settle_mark_acct {M : Nat} {e e' : RiskEngine} {i o : Nat} (hsz : i < e.accounts.size)
    (h : Local.settle_mark_to_oracle M e i o = .ok e') :
    (acct e' i).reserved_pnl = (acct e i).reserved_pnl ∧
      (I128_MIN ≤ (acct e i).pnl → (acct e i).pnl < 2 ^ 127 →
        I128_MIN ≤ (acct e' i).pnl ∧ (acct e' i).pnl < 2 ^ 127) := by
  obtain ⟨-, e1, hw, rfl⟩ := settle_mark_shape h
  exact pnlStep_acct hsz hw (fun _ => ⟨rfl, rfl⟩)

/-- Restarting the warmup clock with a slope at most the account's positive PnL keeps the whole
    canonical invariant. -/
theorem slope_write_canon {M : Nat} {e : RiskEngine} {i S cs : Nat} (hinv : CanonInv M e)
    (hu : is_used M e i = true) (hw : (acct e i).pnl < 2 ^ 127)
    (hS : S ≤ clamp_pos_i128 (acct e i).pnl) :
    CanonInv M (Local.modAcc e i fun a =>
      { a with warmup_slope_per_step := S, warmup_started_at_slot := cs }) := by
  rw [Q6.local_modAcc_eq]
  refine ⟨setAcct_inert_inv hinv.1 hu rfl rfl rfl rfl, hinv.2.1, PAI_setAcct hinv.2.2 fun hu' => ?_⟩
  have hpa := hinv.2.2 i hu'
  refine ⟨hpa.1, hpa.2.1, hpa.2.2.1, ?_⟩
  show S ≠ U128_MAX
  unfold clamp_pos_i128 at hS; unfold U128_MAX
  split at hS <;> omega

/-- `colada.rs:2354` `update_warmup_slope` (and the conditional restart around it) keeps the whole
    canonical invariant and moves no PnL, reserve, capital or aggregate. -/
theorem restartWarmupIf_canon {M : Nat} {e e' : RiskEngine} {i : Nat} {b : Bool}
    (hinv : CanonInv M e) (hu : is_used M e i = true) (hw : (acct e i).pnl < 2 ^ 127)
    (h : Local.restartWarmupIf M e i b = .ok e') :
    CanonInv M e' ∧ is_used M e' i = true ∧ e'.pnl_pos_tot = e.pnl_pos_tot ∧
      (acct e' i).pnl = (acct e i).pnl ∧ (acct e' i).reserved_pnl = (acct e i).reserved_pnl := by
  have hsz : i < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  unfold Local.restartWarmupIf at h
  split at h
  · unfold Local.update_warmup_slope at h
    split at h
    · cases h
    simp only [Except.ok.injEq] at h
    subst h
    have hS : (if e.params.warmup_period_slots > 0 then
          sub_u128 (clamp_pos_i128 (Local.acc e i).pnl) (Local.acc e i).reserved_pnl /
            e.params.warmup_period_slots
        else sub_u128 (clamp_pos_i128 (Local.acc e i).pnl) (Local.acc e i).reserved_pnl) ≤
        clamp_pos_i128 (acct e i).pnl := by
      rw [acc_eq_acct]
      have h1 := u128_sat_sub_le (clamp_pos_i128 (acct e i).pnl) (acct e i).reserved_pnl
      unfold sub_u128
      split
      · exact Nat.le_trans (Nat.div_le_self _ _) h1
      · exact h1
    refine ⟨slope_write_canon hinv hu hw hS, hu, rfl, ?_, ?_⟩
    · rw [acct_modAcc_self hsz]
    · rw [acct_modAcc_self hsz]
  · simp only [Except.ok.injEq] at h
    subst h
    exact ⟨hinv, hu, rfl, rfl, rfl⟩


/-! ## Between the PnL writes of one settlement

The funding and mark steps write the settled account's PnL twice before the loss settlement or
profit conversion; PA1/PA2 of that account matter only for the PnL that reaches the conversion.
`CanonBut M e i` is `canonical_inv` with account `i`'s PA1/PA2 left open. -/

/-- `canonical_inv` except PA1/PA2 (`reserved_pnl ≤ max(pnl, 0)`, `pnl ≠ i128::MIN`) of account
    `i`: the slab invariant, the cursors, every other account's per-account invariant, and
    account `i`'s position and warmup slope clauses (PA2 for the position, PA4). -/
def CanonBut (M : Nat) (e : RiskEngine) (i : Nat) : Prop :=
  SlabInv M e ∧ CrankBounds M e ∧ (∀ j, is_used M e j = true → j ≠ i → PerAcct (acct e j)) ∧
    (acct e i).position_size ≠ I128_MIN ∧ (acct e i).warmup_slope_per_step ≠ U128_MAX

theorem canonBut_of_canon {M : Nat} {e : RiskEngine} {i : Nat} (h : CanonInv M e)
    (hu : is_used M e i = true) : CanonBut M e i :=
  ⟨h.1, h.2.1, fun j hj _ => h.2.2 j hj, (h.2.2 i hu).2.2.1, (h.2.2 i hu).2.2.2⟩

theorem canon_of_canonBut {M : Nat} {e : RiskEngine} {i : Nat} (h : CanonBut M e i)
    (hr : (acct e i).reserved_pnl ≤ clamp_pos_i128 (acct e i).pnl)
    (hm : (acct e i).pnl ≠ I128_MIN) : CanonInv M e := by
  refine ⟨h.1, h.2.1, fun j hj => ?_⟩
  by_cases hji : j = i
  · subst hji; exact ⟨hr, hm, h.2.2.2.1, h.2.2.2.2⟩
  · exact h.2.2.1 j hj hji

theorem setAcct_canonBut {M : Nat} {e : RiskEngine} {i : Nat} {a : Account} (h : CanonBut M e i)
    (hu : is_used M e i = true) (hc : a.capital = (acct e i).capital) (hp : a.pnl = (acct e i).pnl)
    (hpos : a.position_size = (acct e i).position_size) (hk : a.kind = (acct e i).kind)
    (hs : a.warmup_slope_per_step ≠ U128_MAX) : CanonBut M (setAcct e i a) i := by
  have hsz : i < e.accounts.size := h.1.2.2.2.1 ▸ is_used_lt hu
  refine ⟨setAcct_inert_inv h.1 hu hc hp hpos hk, h.2.1, fun j hj hji => ?_, ?_, ?_⟩
  · rw [acct_setAcct_ne _ _ _ _ hji]; exact h.2.2.1 j hj hji
  · rw [acct_setAcct_same hsz, hpos]; exact h.2.2.2.1
  · rw [acct_setAcct_same hsz]; exact hs

theorem pnlWrite_canonBut {M : Nat} {e e1 : RiskEngine} {i : Nat} (h : CanonBut M e i)
    (hu : is_used M e i = true) (hroom : PnlPosRoom e) (hw : PnlWrite e e1 i) :
    CanonBut M e1 i := by
  rcases hw with rfl | ⟨p, hp, rfl⟩
  · exact h
  · have hsz : i < e.accounts.size := h.1.2.2.2.1 ▸ is_used_lt hu
    rw [Q6.local_set_pnl_eq]
    have ha : acct (Percolator.set_pnl e i p) i = { acct e i with pnl := p } := by
      unfold Percolator.set_pnl; dsimp only; rw [acct_setAcct_same (by exact hsz)]; rfl
    refine ⟨set_pnl_inv h.1 hu ?_, h.2.1, fun j hj hji => ?_, ?_, ?_⟩
    · have h127 : p < 2 ^ 127 := hp.2
      unfold PnlPosRoom at hroom
      unfold clamp_pos_i128 U128_MAX
      split <;> omega
    · have : acct (Percolator.set_pnl e i p) j = acct e j := by
        unfold Percolator.set_pnl; exact acct_setAcct_ne _ _ _ _ hji
      rw [this]; exact h.2.2.1 j hj hji
    · rw [ha]; exact h.2.2.2.1
    · rw [ha]; exact h.2.2.2.2

/-- The funding step keeps `CanonBut` (no condition on the PnL it writes). -/
theorem touch_account_canonBut {M : Nat} {e e' : RiskEngine} {i : Nat} (h : CanonBut M e i)
    (hroom : PnlPosRoom e) (ht : Local.touch_account M e i = .ok e') :
    CanonBut M e' i ∧ is_used M e' i = true := by
  obtain ⟨hu, e1, hw, rfl⟩ := touch_account_shape ht
  have hsz : i < e.accounts.size := h.1.2.2.2.1 ▸ is_used_lt hu
  have hfr := pnlWrite_frame hsz hw
  have hu1 : is_used M e1 i = true := by
    rcases hfr with h' | rfl
    · rw [is_used_congr h'.1]; exact hu
    · exact hu
  have c1 := pnlWrite_canonBut h hu hroom hw
  rw [Q6.local_modAcc_eq]
  exact ⟨setAcct_canonBut c1 hu1 rfl rfl rfl rfl c1.2.2.2.2, hu1⟩

/-- The mark step keeps `CanonBut` (no condition on the PnL it writes). -/
theorem settle_mark_canonBut {M : Nat} {e e' : RiskEngine} {i o : Nat} (h : CanonBut M e i)
    (hroom : PnlPosRoom e) (ht : Local.settle_mark_to_oracle M e i o = .ok e') :
    CanonBut M e' i ∧ is_used M e' i = true := by
  obtain ⟨hu, e1, hw, rfl⟩ := settle_mark_shape ht
  have hsz : i < e.accounts.size := h.1.2.2.2.1 ▸ is_used_lt hu
  have hfr := pnlWrite_frame hsz hw
  have hu1 : is_used M e1 i = true := by
    rcases hfr with h' | rfl
    · rw [is_used_congr h'.1]; exact hu
    · exact hu
  have c1 := pnlWrite_canonBut h hu hroom hw
  rw [Q6.local_modAcc_eq]
  exact ⟨setAcct_canonBut c1 hu1 rfl rfl rfl rfl c1.2.2.2.2, hu1⟩

/-- The warmup restart keeps `CanonBut` and moves no PnL, reserve or aggregate. -/
theorem restartWarmupIf_canonBut {M : Nat} {e e' : RiskEngine} {i : Nat} {b : Bool}
    (h : CanonBut M e i) (hu : is_used M e i = true) (hw : (acct e i).pnl < 2 ^ 127)
    (hr : Local.restartWarmupIf M e i b = .ok e') :
    CanonBut M e' i ∧ is_used M e' i = true ∧ e'.pnl_pos_tot = e.pnl_pos_tot ∧
      (acct e' i).pnl = (acct e i).pnl ∧ (acct e' i).reserved_pnl = (acct e i).reserved_pnl := by
  have hsz : i < e.accounts.size := h.1.2.2.2.1 ▸ is_used_lt hu
  unfold Local.restartWarmupIf at hr
  split at hr
  · unfold Local.update_warmup_slope at hr
    split at hr
    · cases hr
    simp only [Except.ok.injEq] at hr
    subst hr
    have hS : (if e.params.warmup_period_slots > 0 then
          sub_u128 (clamp_pos_i128 (Local.acc e i).pnl) (Local.acc e i).reserved_pnl /
            e.params.warmup_period_slots
        else sub_u128 (clamp_pos_i128 (Local.acc e i).pnl) (Local.acc e i).reserved_pnl) ≤
        clamp_pos_i128 (acct e i).pnl := by
      rw [acc_eq_acct]
      have h1 := u128_sat_sub_le (clamp_pos_i128 (acct e i).pnl) (acct e i).reserved_pnl
      unfold sub_u128
      split
      · exact Nat.le_trans (Nat.div_le_self _ _) h1
      · exact h1
    refine ⟨?_, hu, rfl, ?_, ?_⟩
    · rw [Q6.local_modAcc_eq]
      refine setAcct_canonBut h hu rfl rfl rfl rfl ?_
      have key : ∀ S, S ≤ clamp_pos_i128 (acct e i).pnl → S ≠ U128_MAX := by
        intro S hS'
        unfold clamp_pos_i128 at hS'; unfold U128_MAX
        split at hS' <;> omega
      exact key _ hS
    · rw [acct_modAcc_self hsz]
    · rw [acct_modAcc_self hsz]
  · simp only [Except.ok.injEq] at hr
    subst hr
    exact ⟨h, hu, rfl, rfl, rfl⟩

theorem charge_slope {e : RiskEngine} {i now dt : Nat} (hi : i < e.accounts.size) :
    (acct (charge_maintenance_fee e i now dt).1 i).warmup_slope_per_step =
      (acct e i).warmup_slope_per_step := by
  unfold charge_maintenance_fee; dsimp only
  split
  · simp [set_capital, setAcct, acct, Array.getD_eq_getD_getElem?, hi]
  · simp [setAcct, acct, Array.getD_eq_getD_getElem?, hi]

/-- The maintenance-fee charge keeps `CanonBut` (it moves capital, fee credits and insurance). -/
theorem charge_canonBut {M : Nat} {e : RiskEngine} {i now dt : Nat} (h : CanonBut M e i)
    (hu : is_used M e i = true) : CanonBut M (charge_maintenance_fee e i now dt).1 i := by
  have hsz : i < e.accounts.size := h.1.2.2.2.1 ▸ is_used_lt hu
  obtain ⟨fu, -, fo⟩ := charge_maintenance_fee_frame e i now dt
  refine ⟨charge_maintenance_fee_inv h.1 hu, ?_, fun j hj hji => ?_, ?_, ?_⟩
  · unfold charge_maintenance_fee; dsimp only
    split
    · exact h.2.1
    · exact h.2.1
  · rw [fo j hji]; exact h.2.2.1 j (by rw [is_used_congr fu] at hj; exact hj) hji
  · rw [(charge_maintenance_fee_keeps e i now dt).2.1]; exact h.2.2.2.1
  · rw [charge_slope hsz]; exact h.2.2.2.2

/-- Paying a loss from capital (colada.rs:3498–3505) keeps the slab invariant for every loss down
    to `i128::MIN`: the PnL written back is never positive, so `pnl_pos_tot` does not move. -/
theorem lossPayStep_slab {M : Nat} {e : RiskEngine} {i : Nat} (hinv : SlabInv M e)
    (hu : is_used M e i = true) (hP : e.pnl_pos_tot ≤ U128_MAX)
    (hmin : I128_MIN ≤ (acct e i).pnl) (hneg : (acct e i).pnl < 0) :
    SlabInv M (lossPayStep e i) ∧ (lossPayStep e i).pnl_pos_tot ≤ U128_MAX := by
  obtain ⟨hle, -⟩ := neg_i128_to_u128_le hmin hneg
  unfold lossPayStep; dsimp only
  split
  · rw [local_set_capital_eq, Q6.local_set_pnl_eq]
    rw [acc_eq_acct] at *
    have hpay : min (neg_i128_to_u128 (acct e i).pnl) (acct e i).capital ≤
        neg_i128_to_u128 (acct e i).pnl := Nat.min_le_left _ _
    generalize min (neg_i128_to_u128 (acct e i).pnl) (acct e i).capital = pay at *
    have h1 := Q6.set_capital_down_inv (c := (acct e i).capital - pay) hinv hu (Nat.sub_le _ _)
    have hu1 : is_used M (Percolator.set_capital e i ((acct e i).capital - pay)) i = true := by
      rw [is_used_set_capital]; exact hu
    have hnew : i128_sat_add (acct e i).pnl (u128_as_i128 pay) ≤ 0 := by
      apply satI_nonpos
      have := wrapI_le_nat pay
      unfold u128_as_i128
      omega
    refine ⟨set_pnl_inv h1 hu1 ?_, u128_sat_sub_le_max _ _⟩
    have hc0 : clamp_pos_i128 (i128_sat_add (acct e i).pnl (u128_as_i128 pay)) = 0 := by
      unfold clamp_pos_i128; rw [if_neg (by omega)]
    rw [hc0]
    exact hP
  · exact ⟨hinv, hP⟩

/-- Loss settlement (colada.rs:3496–3511): pay from capital, write off the rest; the slab
    invariant holds after it for every loss down to `i128::MIN`. -/
theorem settleLossCore_slab {M : Nat} {e : RiskEngine} {i : Nat} (hinv : SlabInv M e)
    (hu : is_used M e i = true) (hP : e.pnl_pos_tot ≤ U128_MAX)
    (hmin : I128_MIN ≤ (acct e i).pnl) (hneg : (acct e i).pnl < 0) :
    SlabInv M (settleLossCore e i) := by
  obtain ⟨h1, hP1⟩ := lossPayStep_slab hinv hu hP hmin hneg
  have hu1 : is_used M (lossPayStep e i) i = true := by
    rw [is_used_congr Q6.lossPayStep_used]; exact hu
  unfold settleLossCore
  rw [if_pos (by rw [acc_eq_acct]; exact hneg)]
  dsimp only
  split
  · rw [Q6.local_set_pnl_eq]
    refine set_pnl_inv h1 hu1 ?_
    unfold clamp_pos_i128; simpa using hP1
  · exact h1

/-- **Settling a loss restores the whole canonical invariant** (`settle_warmup_to_capital`,
    colada.rs:3490, loss branch): the account's loss is paid from its capital and the rest is
    written off, so its PnL ends at 0, for every loss down to `i128::MIN`. Before the step only the
    other accounts' bounds and the account's position and slope bounds are needed (`CanonBut`),
    with its reserve covered.
    Hypotheses: `hc` — `canonical_inv` except account `i`'s PA1/PA2; `hP`, `hmin` —
    `RiskEngine.WF` (`pnl_pos_tot` a `u128`, PnL an `i128`); `hneg` — the account has a loss (the
    branch this lemma covers); `hres` — PA1: the PnL covers the reserve (for a loss: the reserve
    is 0). -/
theorem settle_warmup_loss_canon {M : Nat} {e e' : RiskEngine} {i : Nat}
    (hc : CanonBut M e i) (hu : is_used M e i = true) (hP : e.pnl_pos_tot ≤ U128_MAX)
    (hmin : I128_MIN ≤ (acct e i).pnl) (hneg : (acct e i).pnl < 0)
    (hres : ReserveOk e i (acct e i).pnl)
    (h : settle_warmup_to_capital M e i = .ok e') : CanonInv M e' ∧ e'.used = e.used := by
  have hs : e.accounts.size = M := hc.1.2.2.2.1
  have hsz : i < e.accounts.size := hs ▸ is_used_lt hu
  have hp0 := (settleLossCore_negative e i hsz (by rw [acc_eq_acct]; exact hmin)
    (by rw [acc_eq_acct]; exact hneg)).1
  have he' : e' = settleLossCore e i := by
    unfold settle_warmup_to_capital at h
    split at h
    · cases h
    cases h
    unfold warmupConvertCore; dsimp only; rw [if_neg (by omega)]
  subst he'
  obtain ⟨hnn, hk1, hsl1, -⟩ := settleLossCore_nonneg_keeps (e := e) (i := i) hsz
  have hres0 : (Local.acc e i).reserved_pnl = 0 := by
    have := hres; unfold ReserveOk clamp_pos_i128 at this; rw [acc_eq_acct]
    split at this <;> omega
  refine ⟨⟨settleLossCore_slab hc.1 hu hP hmin hneg, Q6.settleLossCore_bounds hc.2.1,
    fun j hj => ?_⟩, hk1.1⟩
  have hj' : is_used M e j = true := by rw [is_used_congr hk1.1] at hj; exact hj
  rw [← acc_eq_acct]
  by_cases hji : j = i
  · rw [hji]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hk1.2.2.2.1, hres0]; exact Nat.zero_le _
    · unfold I128_MIN; omega
    · rw [hk1.2.2.2.2, acc_eq_acct]; exact hc.2.2.2.1
    · rw [hsl1, acc_eq_acct]; exact hc.2.2.2.2
  · rw [hk1.2.2.1 j hji, acc_eq_acct]; exact hc.2.2.1 j hj' hji

/-- **Full settlement of an account that holds a position keeps the whole canonical invariant**
    (Kani harness 138, `proof_touch_account_full_preserves_inv`, kani.rs:7327, and the settlement
    half of harness 83 with a position): funding, mark-to-oracle, warmup restart, maintenance fee,
    loss settlement or profit conversion and the fee-debt sweep keep `c_tot + insurance ≤ vault`,
    the exact aggregates, the free list, the cursors and every account's per-account invariant, for
    every state, position, slot and oracle price; the vault does not move.
    `ef` and `em` are the states after the funding step and after the mark step.
    Hypotheses: `hinv` — `canonical_inv` before (assumed by the harness); `hmin`, `hw` —
    `RiskEngine.WF` (the account's PnL an `i128`); `hr`, `hrf`, `hrm` — no saturation of the
    positive-PnL aggregate (`PnlPosRoom`) at the three states whose PnL the settlement writes
    (before funding, before mark, before the profit conversion); `hokm` — PA1 for the PnL after
    mark, the one the loss settlement or profit conversion starts from: it covers the account's
    reserve. Nothing is assumed of the PnL between the steps (a loss down to `i128::MIN` is settled
    to 0). In the harness the reserve is 0, `pnl_pos_tot` starts at 1 000, `|pos| ≤ 200` and the
    oracle is within 10 % of the entry price, so every one of these holds. -/
theorem touch_account_full_canon {M : Nat} {e et ef em : RiskEngine} {i now o : Nat}
    (hinv : CanonInv M e) (hmin : I128_MIN ≤ (acct e i).pnl) (hw : (acct e i).pnl < 2 ^ 127)
    (hf : Local.touch_account M { e with current_slot := now } i = .ok ef)
    (hm : Local.settle_mark_to_oracle M ef i o = .ok em)
    (hr : PnlPosRoom e) (hrf : PnlPosRoom ef) (hrm : PnlPosRoom em)
    (hokm : ReserveOk e i (acct em i).pnl)
    (h : Local.touch_account_full M e i now o = .ok et) :
    CanonInv M et ∧ is_used M et i = true ∧ et.vault = e.vault := by
  have hs : e.accounts.size = M := hinv.1.2.2.2.1
  have hvt : et.vault = e.vault := touch_account_full_vault h
  unfold Local.touch_account_full at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, ⟨e5, p5⟩, h5, e6, h6, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  have he1 : e1 = { e with current_slot := now } := (Except.ok.inj h1).symm
  rw [he1] at h2
  have he2 : e2 = ef := by rw [hf] at h2; exact (Except.ok.inj h2).symm
  rw [he2] at h3 h4
  have he3 : e3 = em := by rw [hm] at h3; exact (Except.ok.inj h3).symm
  rw [he3] at h4
  have hu : is_used M e i = true := (touch_account_shape hf).1
  have hsz0 : i < ({ e with current_slot := now } : RiskEngine).accounts.size := by
    show i < e.accounts.size
    exact hs ▸ is_used_lt hu
  -- funding
  obtain ⟨c2, hu2⟩ := touch_account_canonBut (e := { e with current_slot := now })
    (canonBut_of_canon hinv hu) hr hf
  obtain ⟨hrsf, hbf⟩ := touch_account_acct hsz0 hf
  obtain ⟨hminf, hwf⟩ := hbf hmin hw
  -- mark
  have hsz2 : i < ef.accounts.size := c2.1.2.2.2.1 ▸ is_used_lt hu2
  obtain ⟨c3, hu3⟩ := settle_mark_canonBut c2 hrf hm
  obtain ⟨hrsm, hbm⟩ := settle_mark_acct hsz2 hm
  obtain ⟨hminm, hwm⟩ := hbm hminf hwf
  -- warmup restart
  obtain ⟨c4, hu4, hP4, hp4, hr4⟩ := restartWarmupIf_canonBut c3 hu3 hwm h4
  -- maintenance fee
  have hsz4 : i < e4.accounts.size := c4.1.2.2.2.1 ▸ is_used_lt hu4
  have h5' : ∃ dt, e5 = e4 ∨ e5 = (charge_maintenance_fee e4 i now dt).1 := by
    unfold Local.settle_maintenance_fee at h5
    split at h5
    · cases h5
    dsimp only at h5
    split at h5
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h5; exact ⟨0, Or.inl h5.1.symm⟩
    split at h5
    · cases h5
    simp only [Except.ok.injEq] at h5
    rw [FD.maintenanceFeeCharge_eq hsz4] at h5
    exact ⟨_, Or.inr (congrArg Prod.fst h5).symm⟩
  obtain ⟨dt, h5e⟩ := h5'
  dsimp only at h6
  have c5 : CanonBut M e5 i ∧ is_used M e5 i = true ∧ (acct e5 i).pnl = (acct e4 i).pnl ∧
      (acct e5 i).reserved_pnl = (acct e4 i).reserved_pnl ∧ e5.pnl_pos_tot = e4.pnl_pos_tot := by
    rcases h5e with rfl | rfl
    · exact ⟨c4, hu4, rfl, rfl, rfl⟩
    · obtain ⟨fu, fp, -⟩ := charge_maintenance_fee_frame e4 i now dt
      exact ⟨charge_canonBut c4 hu4, by rw [is_used_congr fu]; exact hu4,
        (charge_maintenance_fee_keeps e4 i now dt).1, (charge_maintenance_fee_keeps e4 i now dt).2.2,
        fp⟩
  obtain ⟨c5, hu5, hp5, hr5, hP5⟩ := c5
  have hp5m : (acct e5 i).pnl = (acct em i).pnl := by rw [hp5, hp4]
  have hr5e : (acct e5 i).reserved_pnl = (acct e i).reserved_pnl := by
    rw [hr5, hr4, hrsm, hrsf]; rfl
  have hres5 : (acct e5 i).reserved_pnl ≤ clamp_pos_i128 (acct e5 i).pnl := by
    rw [hr5e, hp5m]; exact hokm
  have hs5 : e5.accounts.size = M := c5.1.2.2.2.1
  have hP5m : e5.pnl_pos_tot = em.pnl_pos_tot := by rw [hP5, hP4]
  have hw5 : (acct e5 i).pnl < 2 ^ 127 := by rw [hp5m]; exact hwm
  -- loss settlement or profit conversion
  have c6 : CanonInv M e6 ∧ e6.used = e5.used := by
    by_cases hn : 0 ≤ (acct e5 i).pnl
    · have c5' : CanonInv M e5 := canon_of_canonBut c5 hres5 (by unfold I128_MIN; omega)
      refine ⟨Q6.settle_warmup_positive_canon c5' hu5 hs5 ?_ hn hw5 h6,
        (settle_warmup_to_capital_perAccount c5'.2.2 hu5 hs5 hw5 h6).2.1⟩
      unfold PnlPosRoom at hrm
      rw [hP5m]; unfold clamp_pos_i128 U128_MAX
      split <;> omega
    · refine settle_warmup_loss_canon c5 hu5 ?_ (by rw [hp5m]; exact hminm) (by omega) hres5 h6
      unfold PnlPosRoom at hrm; unfold U128_MAX
      rw [hP5m]; omega
  obtain ⟨c6, hused6⟩ := c6
  have hu6 : is_used M e6 i = true := by
    rw [is_used_congr hused6]
    exact hu5
  -- fee-debt sweep, then the margin check (which only refuses)
  have hfin : et = Local.pay_fee_debt_from_capital e6 i := by
    split at h
    · split at h
      · cases h
      · simp only [ex_pure_ok] at h; exact h.symm
    · simp only [ex_pure_ok] at h; exact h.symm
  subst hfin
  rw [Q6.local_pay_fee_debt_eq] at hvt ⊢
  exact ⟨⟨pay_fee_debt_from_capital_inv c6.1 hu6, FD.pay_fee_debt_crankBounds c6.2.1,
    pay_fee_debt_from_capital_PAI c6.2.2⟩, by rw [is_used_congr (Q6.pay_fee_debt_used _ _)]; exact hu6,
    hvt⟩

end ColadaEngine.Percolator.FS
