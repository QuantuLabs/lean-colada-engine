/-
  `percolator/tests/kani.rs` harness 87 (`proof_settle_warmup_preserves_inv`, kani.rs:4325), its
  "capital + pnl unchanged" assertion, over wt/i's `settle_warmup_to_capital` (`Trading.lean`,
  colada.rs:3490). Restated: the harness's expected value holds only within its bounds (its vault backs
  all positive PnL, so the conversion is not haircut); what holds for every state and value is proven
  here: on an account without loss, `capital + pnl` never rises. Builds on the Q3 per-account lemmas (`Part2Q3b`).
-/
import ColadaEngine.Percolator.Kani.Part2Q6

namespace ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator ColadaEngine.Percolator.Local ColadaEngine.Percolator.Q3

/-- Slot `i`'s capital plus PnL. -/
def tot (e : RiskEngine) (i : Nat) : Int := ((acc e i).capital : Int) + (acc e i).pnl

theorem set_pnl_capital {e : RiskEngine} {i : Nat} {p : Int} (hi : i < e.accounts.size) :
    (acc (Local.set_pnl e i p) i).capital = (acc e i).capital := by
  unfold Local.set_pnl; dsimp only
  rw [modAcc_acc _ i _ i (by exact hi), if_pos rfl]; rfl

theorem set_capital_capital {e : RiskEngine} {i c : Nat} (hi : i < e.accounts.size) :
    (acc (Local.set_capital e i c) i).capital = c := by
  unfold Local.set_capital; dsimp only
  rw [modAcc_acc _ i _ i (by exact hi), if_pos rfl]

/-- The fee-debt sweep never raises the account's capital. -/
theorem pay_fee_debt_capital_le {e : RiskEngine} {i : Nat} (hi : i < e.accounts.size) :
    (acc (Local.pay_fee_debt_from_capital e i) i).capital ≤ (acc e i).capital := by
  unfold Local.pay_fee_debt_from_capital; dsimp only
  split
  · split
    · have h1 := set_capital_keepsPnl (c := u128_sat_sub (acc e i).capital
        (min (neg_i128_to_u128 (acc e i).fee_credits) (acc e i).capital)) hi
      have hs1 : i < (creditInsurance (Local.set_capital e i (u128_sat_sub (acc e i).capital
        (min (neg_i128_to_u128 (acc e i).fee_credits) (acc e i).capital))) (min (neg_i128_to_u128 (acc e i).fee_credits) (acc e i).capital)).accounts.size := by
        show i < (Local.set_capital e i _).accounts.size
        rw [h1.1.2.1]; exact hi
      rw [modAcc_acc _ i _ i hs1, if_pos rfl]
      show (acc (Local.set_capital e i _) i).capital ≤ _
      rw [set_capital_capital hi]
      exact u128_sat_sub_le _ _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem u128_sat_mul_le (a b : Nat) : u128_sat_mul a b ≤ a * b := by
  unfold u128_sat_mul satU; split <;> (try split) <;> omega

/-- The haircut share never exceeds the matured profit: `h_num ≤ h_den` (`haircut_ratio`,
    colada.rs:~940). -/
theorem haircut_share_le (e : RiskEngine) (x : Nat) :
    (if (haircut_ratio e).2 = 0 then x else mul_u128 x (haircut_ratio e).1 / (haircut_ratio e).2) ≤ x := by
  have hle : (haircut_ratio e).1 ≤ (haircut_ratio e).2 := by
    unfold haircut_ratio; split
    · exact Nat.le_refl _
    · exact Nat.min_le_right _ _
  split
  · exact Nat.le_refl _
  · rename_i h0
    have hm : mul_u128 x (haircut_ratio e).1 ≤ x * (haircut_ratio e).2 :=
      Nat.le_trans (u128_sat_mul_le _ _) (Nat.mul_le_mul_left _ hle)
    exact (Nat.div_le_iff_le_mul_add_pred (Nat.pos_of_ne_zero h0)).2 (by rw [Nat.mul_comm]; omega)

/-- The conversion step (`colada.rs:3527–3543`) never raises `capital + pnl`: PnL drops by `x`,
    capital rises by at most `y ≤ x`, then fee debt may lower it. -/
theorem convert_tot {c : Prop} [Decidable c] {e : RiskEngine} {i x y : Nat}
    (hi : i < e.accounts.size) (hxy : y ≤ x) (hx : x < 2 ^ 127) :
    i < (if c then Local.pay_fee_debt_from_capital (Local.set_capital (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i (add_u128 (acc (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i).capital y)) i else e).accounts.size ∧
    tot (if c then Local.pay_fee_debt_from_capital (Local.set_capital (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i (add_u128 (acc (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i).capital y)) i else e) i ≤ tot e i := by
  by_cases hc : c
  · rw [if_pos hc]
    have hxs : u128_as_i128 x = x := u128_as_i128_small hx
    have h1 := set_pnl_keeps (p := (acc e i).pnl - u128_as_i128 x) hi
    have hp1 := set_pnl_acc (p := (acc e i).pnl - u128_as_i128 x) hi
    have hc1 := set_pnl_capital (p := (acc e i).pnl - u128_as_i128 x) hi
    have hi1 : i < (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)).accounts.size := by
      rw [h1.2.1]; exact hi
    have h2 := set_capital_keepsPnl (c := add_u128 (acc (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i).capital y) hi1
    have hc2 := set_capital_capital (c := add_u128 (acc (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i).capital y) hi1
    have hi2 := h2.1.2.1.symm ▸ hi1
    have h3 := pay_fee_debt_keepsPnl hi2
    have hc3 := pay_fee_debt_capital_le hi2
    have hadd : add_u128 (acc (Local.set_pnl e i ((acc e i).pnl - u128_as_i128 x)) i).capital y ≤
        (acc e i).capital + y := by
      rw [hc1]; unfold add_u128 u128_sat_add satU; split <;> (try split) <;> omega
    refine ⟨by rw [h3.1.2.1, h2.1.2.1]; exact hi1, ?_⟩
    unfold tot
    rw [h3.2.1, h2.2.1, hp1, hxs]
    rw [hc2] at hc3
    rw [hxs] at hc3 hadd
    omega
  · rw [if_neg hc]; exact ⟨hi, Int.le_refl _⟩

/-- The warmup restart (`colada.rs:3545–3562`) only writes the start slot and the slope. -/
theorem finish_tot {E1 : RiskEngine} {i cs S : Nat} (hi : i < E1.accounts.size) :
    tot (modAcc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i
      fun a => { a with warmup_slope_per_step := S }) i = tot E1 i := by
  have hi2 : i < (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }).accounts.size := by
    rw [modAcc_size]; exact hi
  unfold tot
  rw [modAcc_acc _ i _ i hi2, if_pos rfl]
  show ((acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i).capital : Int) +
    (acc (modAcc E1 i fun a => { a with warmup_started_at_slot := cs }) i).pnl = _
  rw [modAcc_acc _ i _ i hi, if_pos rfl]

theorem eq_trans_le {a b c : Int} (h : a = b) (h2 : b ≤ c) : a ≤ c := h ▸ h2

theorem warmupConvertCore_tot {e : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hw : (acc e i).pnl < 2 ^ 127) : tot (warmupConvertCore e i) i ≤ tot e i := by
  unfold warmupConvertCore
  dsimp only
  split
  · rename_i hpos
    have hle : (acc e i).pnl.toNat ≤ U128_MAX := by unfold Percolator.U128_MAX; omega
    have hx : min (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
        (warmup_cap_for e (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
          (acc e i).warmup_slope_per_step (u64_sat_sub e.current_slot (acc e i).warmup_started_at_slot))
        < 2 ^ 127 := by
      have := Nat.min_le_left (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
        (warmup_cap_for e (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
          (acc e i).warmup_slope_per_step (u64_sat_sub e.current_slot (acc e i).warmup_started_at_slot))
      have := u128_sat_sub_le (acc e i).pnl.toNat (acc e i).reserved_pnl
      omega
    refine eq_trans_le (finish_tot ?_) ?_
    · exact (convert_tot hi (haircut_share_le e _) hx).1
    · exact (convert_tot hi (haircut_share_le e _) hx).2
  · exact Int.le_refl _

/-- **Settling warmup never raises an account's capital + PnL** (harness 87, the assertion that
    holds): converting matured profit moves it from PnL to capital at the haircut ratio
    `h_num / h_den ≤ 1` and then sweeps fee debt, so the account can never come out with more
    than it had; it gets less exactly when the conversion is haircut (`h_num < h_den`) or fee debt
    is paid.
    For every state and value. Hypotheses: `hi` — the slot is inside the slab (`RiskEngine.WF`;
    `settle_warmup_to_capital` refuses unused slots); `hp` — the account has no loss (the harness's
    positive-PnL case; a loss is paid from capital and the uncovered rest written off, which is
    harness 88); `hw` — PnL fits `i128` (`I128` field). -/
theorem settle_warmup_to_capital_tot {M : Nat} {e e' : RiskEngine} {i : Nat}
    (hi : i < e.accounts.size) (hp : 0 ≤ (acc e i).pnl) (hw : (acc e i).pnl < 2 ^ 127)
    (h : settle_warmup_to_capital M e i = .ok e') : tot e' i ≤ tot e i := by
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  cases h
  rw [(settleLossCore_nonneg_keeps hi).2.2.2 hp]
  exact warmupConvertCore_tot hi hw

end ColadaEngine.Percolator.Q6
