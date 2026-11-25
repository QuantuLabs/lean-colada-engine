/-
  `percolator/tests/kani.rs` harness 88 (`proof_settle_warmup_negative_pnl_immediate`,
  kani.rs:4368), its `canonical_inv` assertion: settling a loss keeps wt/g's slab invariant, the
  account cap and cursors, and the per-account invariant. Model: wt/i's `settle_warmup_to_capital`
  (`Trading.lean`, colada.rs:3490), whose setters are wt/g's (`local_set_capital_eq`,
  `local_set_pnl_eq`).
-/
import ColadaEngine.Percolator.Kani.Part2Q6c
import ColadaEngine.Percolator.Kani.Part2

namespace ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3

/-- wt/i's local `set_pnl` (`colada.rs:894`) is wt/g's. -/
theorem local_set_pnl_eq (e : RiskEngine) (i : Nat) (p : Int) :
    Local.set_pnl e i p = Percolator.set_pnl e i p := by
  unfold Local.set_pnl Percolator.set_pnl Local.modAcc Local.setAcc setAcct Local.posPart
  simp only [acc_eq_acct]

theorem set_capital_c_tot_le {e : RiskEngine} {i c : Nat} (hct : e.c_tot ≤ U128_MAX)
    (hle : c ≤ (acct e i).capital) : (Percolator.set_capital e i c).c_tot ≤ e.c_tot := by
  unfold Percolator.set_capital; dsimp only
  split
  · have h0 : c - (acct e i).capital = 0 := by omega
    show u128_sat_add e.c_tot (c - (acct e i).capital) ≤ e.c_tot
    rw [h0]; unfold u128_sat_add satU; split <;> (try split) <;> omega
  · exact u128_sat_sub_le _ _

/-- Lowering one used account's capital keeps the slab invariant (`c_tot` falls with it). -/
theorem set_capital_down_inv {M : Nat} {e : RiskEngine} {i c : Nat} (hinv : SlabInv M e)
    (hu : is_used M e i = true) (hle : c ≤ (acct e i).capital) :
    SlabInv M (Percolator.set_capital e i c) := by
  have hcons : Conservation e := hinv.2.1
  have hvm : e.vault ≤ U128_MAX := hinv.2.2.2.2.2.2
  unfold Conservation at hcons
  have hct : e.c_tot ≤ U128_MAX := by omega
  have hsz : i < e.accounts.size := by rw [hinv.2.2.2.1]; exact is_used_lt hu
  refine SlabInv_frame hinv (set_capital_aggregates hsz hu hinv.1 hct (fun h => by omega)) ?_ rfl rfl
    rfl (size_set_capital _ _ _) rfl
  have := set_capital_c_tot_le (i := i) hct hle
  show (Percolator.set_capital e i c).c_tot + e.insurance_fund.balance ≤ e.vault
  omega

theorem lossPayStep_used {e : RiskEngine} {i : Nat} : (lossPayStep e i).used = e.used := by
  unfold lossPayStep; dsimp only; split <;> rfl

/-- Paying a loss from capital keeps the slab invariant (harness 88). The PnL written is never
    positive, so `pnl_pos_tot` does not move. -/
theorem lossPayStep_inv {M : Nat} {e : RiskEngine} {i : Nat} (hinv : SlabInv M e)
    (hu : is_used M e i = true) (hP : e.pnl_pos_tot ≤ U128_MAX)
    (hmin : I128_MIN < (acct e i).pnl) (hneg : (acct e i).pnl < 0) :
    SlabInv M (lossPayStep e i) ∧ (lossPayStep e i).pnl_pos_tot ≤ U128_MAX := by
  have hsz : i < e.accounts.size := by rw [hinv.2.2.2.1]; exact is_used_lt hu
  unfold lossPayStep; dsimp only
  split
  · rw [local_set_capital_eq, local_set_pnl_eq]
    rw [acc_eq_acct] at *
    obtain ⟨hle, -⟩ := neg_i128_to_u128_le (Int.le_of_lt hmin) hneg
    have hpay : min (neg_i128_to_u128 (acct e i).pnl) (acct e i).capital ≤
        neg_i128_to_u128 (acct e i).pnl := Nat.min_le_left _ _
    generalize min (neg_i128_to_u128 (acct e i).pnl) (acct e i).capital = pay at *
    have h1 := set_capital_down_inv (c := (acct e i).capital - pay) hinv hu (Nat.sub_le _ _)
    have hu1 : is_used M (Percolator.set_capital e i ((acct e i).capital - pay)) i = true := by
      rw [is_used_set_capital]; exact hu
    have hsmall : pay < 2 ^ 127 := by unfold I128_MIN at hmin; omega
    have hnew : i128_sat_add (acct e i).pnl (u128_as_i128 pay) ≤ 0 := by
      rw [u128_as_i128_small hsmall]
      unfold i128_sat_add satI
      split
      · omega
      · split <;> omega
    refine ⟨set_pnl_inv h1 hu1 ?_, u128_sat_sub_le_max _ _⟩
    have hc0 : clamp_pos_i128 (i128_sat_add (acct e i).pnl (u128_as_i128 pay)) = 0 := by
      unfold clamp_pos_i128; rw [if_neg (by omega)]
    rw [hc0]
    exact hP
  · exact ⟨hinv, hP⟩

/-- Loss settlement (`colada.rs:3462–3478`): pay from capital, write off the rest; the slab
    invariant holds after it. -/
theorem settleLossCore_inv {M : Nat} {e : RiskEngine} {i : Nat} (hinv : SlabInv M e)
    (hu : is_used M e i = true) (hP : e.pnl_pos_tot ≤ U128_MAX)
    (hmin : I128_MIN < (acct e i).pnl) (hneg : (acct e i).pnl < 0) :
    SlabInv M (settleLossCore e i) := by
  obtain ⟨h1, hP1⟩ := lossPayStep_inv hinv hu hP hmin hneg
  have hu1 : is_used M (lossPayStep e i) i = true := by
    rw [is_used_congr lossPayStep_used]; exact hu
  unfold settleLossCore
  rw [if_pos (by rw [acc_eq_acct]; exact hneg)]
  dsimp only
  split
  · rw [local_set_pnl_eq]
    refine set_pnl_inv h1 hu1 ?_
    unfold clamp_pos_i128; simpa using hP1
  · exact h1

theorem settleLossCore_bounds {M : Nat} {e : RiskEngine} {i : Nat} (h : CrankBounds M e) :
    CrankBounds M (settleLossCore e i) := by
  unfold settleLossCore lossPayStep; dsimp only
  repeat' split
  all_goals exact h

/-- **Settling a loss keeps the whole canonical invariant** (harness 88, the `canonical_inv`
    assertion; its N1 and capital-decrease assertions are `settle_warmup_to_capital_negative`,
    `docs/scope/q.md`): wt/g's slab invariant (exact aggregates, free list, `c_tot + insurance ≤
    vault`), the account cap and cursors, and every account's per-account invariant, for every
    state, capital and loss — not only Kani's capital 5 000 / PnL −2 000.
    Hypotheses: `hinv` — Kani's `canonical_inv` before (the harness assumes it); `hs`, `hP`,
    `hmin` — `RiskEngine.WF` (slab length `MAX_ACCOUNTS`, `pnl_pos_tot` a `u128`, PnL an `i128`);
    `hneg` — the account has a loss (the case the harness tests; the profit case is harness 87). -/
theorem settle_warmup_negative_canon {M : Nat} {e e' : RiskEngine} {i : Nat}
    (hinv : CanonInv M e) (hu : is_used M e i = true) (hs : e.accounts.size = M)
    (hP : e.pnl_pos_tot ≤ U128_MAX) (hmin : I128_MIN ≤ (acct e i).pnl) (hneg : (acct e i).pnl < 0)
    (h : settle_warmup_to_capital M e i = .ok e') : CanonInv M e' := by
  obtain ⟨hslab, hcb, hpa⟩ := hinv
  have hmin' : I128_MIN < (acct e i).pnl := by have := (hpa i hu).2.1; omega
  have hsz : i < e.accounts.size := hs ▸ is_used_lt hu
  have hpac := (settle_warmup_to_capital_perAccount hpa hu hs (by omega) h).1
  have he' : e' = settleLossCore e i := by
    unfold settle_warmup_to_capital at h
    split at h
    · cases h
    cases h
    have hp0 := (settleLossCore_negative e i hsz (by rw [acc_eq_acct]; exact hmin)
      (by rw [acc_eq_acct]; exact hneg)).1
    unfold warmupConvertCore; dsimp only; rw [if_neg (by omega)]
  subst he'
  exact ⟨settleLossCore_inv hslab hu hP hmin' hneg, settleLossCore_bounds hcb, hpac⟩

end ColadaEngine.Percolator.Q6
