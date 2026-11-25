/-
  `percolator/tests/kani.rs` harness 87 (`proof_settle_warmup_preserves_inv`, kani.rs:4325), its
  `canonical_inv` assertion: converting matured profit to capital keeps wt/g's slab invariant
  (in particular `c_tot + insurance ≤ vault`: the haircut never credits more than the vault
  surplus), the account cap and cursors, and the per-account invariant.
-/
import ColadaEngine.Percolator.Kani.Part2Q6d

namespace ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3

theorem local_modAcc_eq (e : RiskEngine) (i : Nat) (f : Account → Account) :
    Local.modAcc e i f = setAcct e i (f (acct e i)) := by
  unfold Local.modAcc Local.setAcc setAcct; rw [acc_eq_acct]

/-- wt/i's local fee-debt sweep (`colada.rs:1319`) is wt/g's. -/
theorem local_pay_fee_debt_eq (e : RiskEngine) (i : Nat) :
    Local.pay_fee_debt_from_capital e i = Percolator.pay_fee_debt_from_capital e i := by
  unfold Local.pay_fee_debt_from_capital Percolator.pay_fee_debt_from_capital Local.creditInsurance
  simp only [acc_eq_acct, local_set_capital_eq, local_modAcc_eq]

theorem pos_le_ppt {M : Nat} {e : RiskEngine} {i : Nat} (h : AggregatesExact M e)
    (hu : is_used M e i = true) : clamp_pos_i128 (acct e i).pnl ≤ e.pnl_pos_tot :=
  h.2.1 ▸ le_slotSum M e i (fun a => clamp_pos_i128 a.pnl) hu

/-- **The haircut share never exceeds the vault surplus**: converting `x ≤ pnl_pos_tot` of
    matured profit credits at most `vault − (c_tot + insurance)` to capital (`haircut_ratio`,
    colada.rs:938: `h_num = min(residual, pnl_pos_tot)`, `h_den = pnl_pos_tot`). -/
theorem haircut_share_le_residual (e : RiskEngine) (x : Nat) (hx : x ≤ e.pnl_pos_tot)
    (hcons : e.c_tot + e.insurance_fund.balance ≤ e.vault) (hv : e.vault ≤ U128_MAX) :
    (if (Local.haircut_ratio e).2 = 0 then x
      else mul_u128 x (Local.haircut_ratio e).1 / (Local.haircut_ratio e).2) ≤
      e.vault - (e.c_tot + e.insurance_fund.balance) := by
  unfold Local.haircut_ratio Local.signed_residual
  by_cases h0 : e.pnl_pos_tot = 0
  · have hx0 : x = 0 := by omega
    subst hx0
    simp only [h0, ite_true]
    show (if (1 : Nat) = 0 then 0 else mul_u128 0 1 / 1) ≤ _
    have : mul_u128 0 1 = 0 := by unfold mul_u128 u128_sat_mul satU; simp
    simp [this]
  · simp only [h0, ite_false]
    have hob : u128_sat_add e.c_tot e.insurance_fund.balance = e.c_tot + e.insurance_fund.balance := by
      unfold u128_sat_add satU; split <;> (try split) <;> unfold Percolator.U128_MAX at hv <;> omega
    rw [hob, if_pos (show e.vault ≥ e.c_tot + e.insurance_fund.balance from hcons)]
    simp only [ite_true]
    have hpos : 0 < e.pnl_pos_tot := Nat.pos_of_ne_zero h0
    have hm := Nat.min_le_left (e.vault - (e.c_tot + e.insurance_fund.balance)) e.pnl_pos_tot
    generalize min (e.vault - (e.c_tot + e.insurance_fund.balance)) e.pnl_pos_tot = h1 at *
    have h2 : mul_u128 x h1 ≤ e.pnl_pos_tot * h1 :=
      Nat.le_trans (u128_sat_mul_le _ _) (Nat.mul_le_mul_right _ hx)
    have h3 : mul_u128 x h1 / e.pnl_pos_tot ≤ h1 := Nat.div_le_of_le_mul h2
    omega

theorem pay_fee_debt_used (e : RiskEngine) (i : Nat) :
    (Percolator.pay_fee_debt_from_capital e i).used = e.used := by
  unfold Percolator.pay_fee_debt_from_capital; dsimp only
  split
  · split <;> rfl
  · rfl

/-- The conversion step (`colada.rs:3527–3543`) keeps the slab invariant: PnL down by `x`,
    capital and `c_tot` up by the haircut share `y ≤ vault − (c_tot + insurance)`, then the fee-debt
    sweep. -/
theorem convert_inv {c : Prop} [Decidable c] {M : Nat} {e : RiskEngine} {i x y : Nat}
    (hinv : SlabInv M e) (hu : is_used M e i = true)
    (hpp : e.pnl_pos_tot + clamp_pos_i128 (acct e i).pnl ≤ U128_MAX)
    (hx : x ≤ (Local.acc e i).pnl.toNat) (hw : (acct e i).pnl < 2 ^ 127)
    (hy : y ≤ e.vault - (e.c_tot + e.insurance_fund.balance)) :
    SlabInv M (if c then Local.pay_fee_debt_from_capital (Local.set_capital (Local.set_pnl e i ((Local.acc e i).pnl - u128_as_i128 x)) i (add_u128 (Local.acc (Local.set_pnl e i ((Local.acc e i).pnl - u128_as_i128 x)) i).capital y)) i else e) ∧
    is_used M (if c then Local.pay_fee_debt_from_capital (Local.set_capital (Local.set_pnl e i ((Local.acc e i).pnl - u128_as_i128 x)) i (add_u128 (Local.acc (Local.set_pnl e i ((Local.acc e i).pnl - u128_as_i128 x)) i).capital y)) i else e) i = true := by
  by_cases hc : c
  · rw [if_pos hc, local_pay_fee_debt_eq, local_set_capital_eq, local_set_pnl_eq, acc_eq_acct,
      acc_eq_acct]
    rw [acc_eq_acct] at hx
    have hsz : i < e.accounts.size := by rw [hinv.2.2.2.1]; exact is_used_lt hu
    have hxs : u128_as_i128 x = x := u128_as_i128_small (by omega)
    rw [hxs]
    have hcons : e.c_tot + e.insurance_fund.balance ≤ e.vault := hinv.2.1
    have hvm : e.vault ≤ U128_MAX := hinv.2.2.2.2.2.2
    have hcapct : (acct e i).capital ≤ e.c_tot := cap_le_c_tot hinv.1 hu
    have hS1 := set_pnl_inv (new := (acct e i).pnl - x) hinv hu (by
      have : clamp_pos_i128 ((acct e i).pnl - x) ≤ clamp_pos_i128 (acct e i).pnl := by
        unfold clamp_pos_i128; split <;> split <;> omega
      omega)
    have hu1 : is_used M (Percolator.set_pnl e i ((acct e i).pnl - x)) i = true := hu
    have hsz1 : i < (Percolator.set_pnl e i ((acct e i).pnl - x)).accounts.size := by
      unfold Percolator.set_pnl; dsimp only; rw [setAcct_size]; exact hsz
    have hcap1 : (acct (Percolator.set_pnl e i ((acct e i).pnl - x)) i).capital = (acct e i).capital := by
      rw [acct_set_pnl_self _ _ _ hsz]
    have hadd : add_u128 (acct (Percolator.set_pnl e i ((acct e i).pnl - x)) i).capital y =
        (acct e i).capital + y := by
      rw [hcap1]; unfold add_u128 u128_sat_add satU
      split <;> (try split) <;> unfold Percolator.U128_MAX at hvm <;> omega
    rw [hadd]
    generalize hS1e : Percolator.set_pnl e i ((acct e i).pnl - x) = S1 at hS1 hu1 hsz1 hcap1
    have hS1c : S1.c_tot = e.c_tot := by rw [← hS1e]; rfl
    have hS1i : S1.insurance_fund = e.insurance_fund := by rw [← hS1e]; rfl
    have hS1v : S1.vault = e.vault := by rw [← hS1e]; rfl
    have hct2 : (Percolator.set_capital S1 i ((acct e i).capital + y)).c_tot = e.c_tot + y := by
      unfold Percolator.set_capital; dsimp only
      rw [if_pos (by omega), hcap1, hS1c]
      show u128_sat_add e.c_tot ((acct e i).capital + y - (acct e i).capital) = e.c_tot + y
      unfold u128_sat_add satU
      split <;> (try split) <;> unfold Percolator.U128_MAX at hvm <;> omega
    have hS2 : SlabInv M (Percolator.set_capital S1 i ((acct e i).capital + y)) := by
      refine SlabInv_frame hS1 (set_capital_aggregates hsz1 hu1 hS1.1 (by omega) (fun _ => by omega))
        ?_ rfl rfl rfl (size_set_capital _ _ _) rfl
      show (Percolator.set_capital S1 i ((acct e i).capital + y)).c_tot + S1.insurance_fund.balance ≤ S1.vault
      rw [hct2, hS1i, hS1v]; omega
    have hu2 : is_used M (Percolator.set_capital S1 i ((acct e i).capital + y)) i = true := by
      rw [is_used_set_capital]; exact hu1
    refine ⟨pay_fee_debt_from_capital_inv hS2 hu2, ?_⟩
    rw [is_used_congr (pay_fee_debt_used _ _)]; exact hu2
  · rw [if_neg hc]; exact ⟨hinv, hu⟩

/-- The warmup restart (`colada.rs:3545–3562`) writes only the start slot and slope. -/
theorem finish_inv {M : Nat} {E1 : RiskEngine} {i cs S : Nat} (hinv : SlabInv M E1)
    (hu : is_used M E1 i = true) :
    SlabInv M (Local.modAcc (Local.modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i
      fun a => { a with warmup_slope_per_step := S }) := by
  rw [local_modAcc_eq, local_modAcc_eq]
  have h1 := setAcct_inert_inv (a := { acct E1 i with warmup_started_at_slot := cs }) hinv hu
    rfl rfl rfl rfl
  exact setAcct_inert_inv h1 hu rfl rfl rfl rfl

theorem bounds_ite {c : Prop} [Decidable c] {M : Nat} {A B : RiskEngine} (ha : CrankBounds M A)
    (hb : CrankBounds M B) : CrankBounds M (if c then A else B) := by
  by_cases hc : c
  · rw [if_pos hc]; exact ha
  · rw [if_neg hc]; exact hb

theorem bounds_sp {M : Nat} {E : RiskEngine} {i : Nat} {p : Int} (h : CrankBounds M E) :
    CrankBounds M (Local.set_pnl E i p) := h

theorem bounds_sc {M : Nat} {E : RiskEngine} {i c : Nat} (h : CrankBounds M E) :
    CrankBounds M (Local.set_capital E i c) := h

theorem bounds_pfd {M : Nat} {E : RiskEngine} {i : Nat} (h : CrankBounds M E) :
    CrankBounds M (Local.pay_fee_debt_from_capital E i) := by
  unfold Local.pay_fee_debt_from_capital; dsimp only
  split
  · split
    · exact h
    · exact h
  · exact h

theorem bounds_mm {M : Nat} {E : RiskEngine} {i : Nat} {f g : Account → Account}
    (h : CrankBounds M E) : CrankBounds M (Local.modAcc (Local.modAcc E i f) i g) := h

theorem warmupConvertCore_bounds {M : Nat} {e : RiskEngine} {i : Nat} (h : CrankBounds M e) :
    CrankBounds M (warmupConvertCore e i) := by
  unfold warmupConvertCore; dsimp only
  split
  · exact bounds_mm (bounds_ite (bounds_pfd (bounds_sc (bounds_sp h))) h)
  · exact h

/-- **Converting matured profit keeps the whole canonical invariant** (harness 87, the
    `canonical_inv` assertion): wt/g's slab invariant — in particular `c_tot + insurance ≤ vault`,
    because the haircut never credits more than the vault surplus — the account cap and cursors,
    and the per-account invariant, for every state and value (not only vault 100 000 / capital
    5 000 / PnL 1 000).
    Hypotheses: `hinv` — Kani's `canonical_inv` before (assumed by the harness); `hs`, `hw` —
    `RiskEngine.WF` (slab length `MAX_ACCOUNTS`, PnL an `i128`); `hp` — no loss (the harness's
    case; the loss case is `settle_warmup_negative_canon`); `hpp` — headroom for the saturating
    add in `set_pnl` (`pnl_pos_tot + max(pnl,0) ≤ u128::MAX`, colada.rs:894): with less headroom the
    Rust's `saturating_add` would clip `pnl_pos_tot` and the exact-aggregate part of the invariant
    would not be restored (out of range only above ~1.7e38 units of profit). -/
theorem settle_warmup_positive_canon {M : Nat} {e e' : RiskEngine} {i : Nat}
    (hinv : CanonInv M e) (hu : is_used M e i = true) (hs : e.accounts.size = M)
    (hpp : e.pnl_pos_tot + clamp_pos_i128 (acct e i).pnl ≤ U128_MAX)
    (hp : 0 ≤ (acct e i).pnl) (hw : (acct e i).pnl < 2 ^ 127)
    (h : settle_warmup_to_capital M e i = .ok e') : CanonInv M e' := by
  obtain ⟨hslab, hcb, hpa⟩ := hinv
  have hsz : i < e.accounts.size := hs ▸ is_used_lt hu
  have hpac := (settle_warmup_to_capital_perAccount hpa hu hs hw h).1
  have he' : e' = warmupConvertCore e i := by
    unfold settle_warmup_to_capital at h
    split at h
    · cases h
    cases h
    rw [(settleLossCore_nonneg_keeps hsz).2.2.2 (by rw [acc_eq_acct]; exact hp)]
  subst he'
  refine ⟨?_, warmupConvertCore_bounds hcb, hpac⟩
  have hcons : e.c_tot + e.insurance_fund.balance ≤ e.vault := hslab.2.1
  have hvm : e.vault ≤ U128_MAX := hslab.2.2.2.2.2.2
  have hppt := pos_le_ppt hslab.1 hu
  unfold warmupConvertCore
  dsimp only
  split
  · rename_i hpos
    have hx : min (u128_sat_sub (Local.acc e i).pnl.toNat (Local.acc e i).reserved_pnl)
        (warmup_cap_for e (u128_sat_sub (Local.acc e i).pnl.toNat (Local.acc e i).reserved_pnl)
          (Local.acc e i).warmup_slope_per_step
          (u64_sat_sub e.current_slot (Local.acc e i).warmup_started_at_slot))
        ≤ (Local.acc e i).pnl.toNat :=
      Nat.le_trans (Nat.min_le_left _ _) (u128_sat_sub_le _ _)
    have h1 : (Local.acc e i).pnl.toNat ≤ e.pnl_pos_tot := by
      rw [acc_eq_acct]; rw [acc_eq_acct] at hpos
      unfold clamp_pos_i128 at hppt; rw [if_pos hpos] at hppt; exact hppt
    have hxp := Nat.le_trans hx h1
    refine finish_inv ?_ ?_
    · exact (convert_inv hslab hu hpp hx hw (haircut_share_le_residual e _ hxp hcons hvm)).1
    · exact (convert_inv hslab hu hpp hx hw (haircut_share_le_residual e _ hxp hcons hvm)).2
  · exact hslab

end ColadaEngine.Percolator.Q6
