/-
  `execute_trade` after the commit (`colada.rs:3428–3449`, model `tradeAfter`): warmup restarts,
  loss settlement, profit conversion and slope updates for both sides keep the slab invariant,
  and none of them raises `pnl_pos_tot`.
-/
import ColadaEngine.Percolator.Proofs.TradeInvPhases
import ColadaEngine.Percolator.Kani.Part2Q7b
import ColadaEngine.Percolator.Kani.Part3e

namespace ColadaEngine.Percolator.TradeInv
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani

/-- When one account's positive PnL does not grow and no other account changes, the exact
    total of positive PnL does not grow. -/
theorem ppt_le_of_slot {M : Nat} {e e' : RiskEngine} {i : Nat} (ha : AggregatesExact M e)
    (ha' : AggregatesExact M e') (hU : e'.used = e.used) (hoth : OthersFixed i e e')
    (hi : clamp_pos_i128 (acct e' i).pnl ≤ clamp_pos_i128 (acct e i).pnl) :
    e'.pnl_pos_tot ≤ e.pnl_pos_tot := by
  rw [ha'.2.1, ha.2.1]; unfold sum_pos_pnl slotSum; rw [usedSlots_congr hU]
  refine sum_map_le (fun j _ => ?_)
  show clamp_pos_i128 (acct e' j).pnl ≤ clamp_pos_i128 (acct e j).pnl
  by_cases hj : j = i
  · subst hj; exact hi
  · have := hoth j hj; rw [tl_acc_eq] at this; rw [this]; exact Nat.le_refl _

theorem settle_loss_only_core {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : settle_loss_only M e i = .ok e') : is_used M e i = true ∧ e' = settleLossCore e i := by
  unfold settle_loss_only at h
  rw [tl_is_used_eq] at h
  cases hu : is_used M e i with
  | false => simp [hu] at h
  | true =>
    simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
    exact ⟨rfl, h.symm⟩

theorem settle_warmup_core {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : settle_warmup_to_capital M e i = .ok e') :
    is_used M e i = true ∧ e' = warmupConvertCore (settleLossCore e i) i := by
  unfold settle_warmup_to_capital at h
  rw [tl_is_used_eq] at h
  cases hu : is_used M e i with
  | false => simp [hu] at h
  | true =>
    simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
    exact ⟨rfl, h.symm⟩

/-- **Settling a loss never raises the positive-PnL total** (`colada.rs:3458`): a negative PnL
    is paid from capital and the rest written off to zero; a non-negative one is left as is.
    Hypotheses: `hP` — the total is a `u128` (`RiskEngine.WF`); `hlo` — the PnL is an `i128`
    (`Account.WF`). -/
theorem settle_loss_only_ppt_le {M : Nat} {e e' : RiskEngine} {i : Nat} (hinv : SlabInv M e)
    (hP : e.pnl_pos_tot ≤ U128_MAX) (hlo : I128_MIN ≤ (acct e i).pnl)
    (h : settle_loss_only M e i = .ok e') : e'.pnl_pos_tot ≤ e.pnl_pos_tot := by
  have hinv' := (settle_loss_only_slab hinv hP hlo h).1
  obtain ⟨hu, rfl⟩ := settle_loss_only_core h
  have hsz : i < e.accounts.size := by rw [hinv.2.2.2.1]; exact is_used_lt hu
  by_cases hp : 0 ≤ (acct e i).pnl
  · rw [(settleLossCore_nonneg_keeps hsz).2.2.2 (by rw [acc_eq_acct]; exact hp)]
    exact Nat.le_refl _
  · have hz := (settleLossCore_negative e i hsz (by rw [tl_acc_eq]; exact hlo)
      (by rw [tl_acc_eq]; omega)).1
    refine ppt_le_of_slot hinv.1 hinv'.1 (sameSlab_settleLossCore e i).1
      (of_settleLossCore (OthersFixed.refl i e)) ?_
    rw [tl_acc_eq] at hz; rw [hz]; unfold clamp_pos_i128; simp

theorem sub_matured_bounds {p : Int} {x : Nat} (h0 : 0 ≤ p) (hw : p < 2 ^ 127)
    (hx : x ≤ p.toNat) : 0 ≤ p - u128_as_i128 x ∧ p - u128_as_i128 x ≤ p := by
  rw [Q3.u128_as_i128_small (by omega)]; omega

/-- Converting matured profit leaves a PnL between zero and its previous value. -/
theorem warmupConvertCore_pnl_le (e : RiskEngine) (i : Nat) (h0 : 0 ≤ (Local.acc e i).pnl)
    (hw : (Local.acc e i).pnl < 2 ^ 127) :
    0 ≤ (Local.acc (warmupConvertCore e i) i).pnl ∧
      (Local.acc (warmupConvertCore e i) i).pnl ≤ (Local.acc e i).pnl := by
  unfold warmupConvertCore
  dsimp only
  split
  · rw [pnl_modAcc, pnl_modAcc]
    rotate_left
    · intro _; rfl
    · intro _; rfl
    split
    · rw [pnl_pay_fee_debt, set_capital_pnl, pnl_set_pnl_self]
      split
      · exact sub_matured_bounds h0 hw (Nat.le_trans (Nat.min_le_left _ _) (u128_sat_sub_le _ _))
      · exact ⟨Int.le_refl 0, h0⟩
    · exact ⟨h0, Int.le_refl _⟩
  · exact ⟨h0, Int.le_refl _⟩

/-- **Profit conversion keeps the slab invariant and never raises the positive-PnL total**
    (`colada.rs:3490–3565`, `settle_warmup_to_capital` on a settled account): the matured profit
    leaves PnL and at most the vault surplus enters capital.
    Hypotheses: `hroom` — `pnl_pos_tot < 2^127` (`NoSat`: the conversion rewrites the PnL through
    the saturating `set_pnl`, `colada.rs:898`); `hp` — the account's loss is already settled (the
    trade runs `settle_loss_only` on both sides first, `colada.rs:3439–3440`). -/
theorem settle_warmup_slab {M : Nat} {e e' : RiskEngine} {i : Nat} (hinv : SlabInv M e)
    (hroom : e.pnl_pos_tot < 2 ^ 127) (hp : 0 ≤ (acct e i).pnl)
    (h : settle_warmup_to_capital M e i = .ok e') :
    SlabInv M e' ∧ e'.pnl_pos_tot ≤ e.pnl_pos_tot ∧ 0 ≤ (acct e' i).pnl := by
  obtain ⟨hu, he'⟩ := settle_warmup_core h
  have hsz : i < e.accounts.size := by rw [hinv.2.2.2.1]; exact is_used_lt hu
  rw [(settleLossCore_nonneg_keeps hsz).2.2.2 (by rw [acc_eq_acct]; exact hp)] at he'
  subst he'
  have hcons : e.c_tot + e.insurance_fund.balance ≤ e.vault := hinv.2.1
  have hvm : e.vault ≤ U128_MAX := hinv.2.2.2.2.2.2
  have hppt := pos_le_ppt hinv.1 hu
  have hcl : clamp_pos_i128 (acct e i).pnl = (acct e i).pnl.toNat := by
    unfold clamp_pos_i128; split <;> omega
  have hw : (acct e i).pnl < 2 ^ 127 := by omega
  have hpp : e.pnl_pos_tot + clamp_pos_i128 (acct e i).pnl ≤ U128_MAX := by
    unfold U128_MAX; omega
  have hslab : SlabInv M (warmupConvertCore e i) := by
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
      · exact (convert_inv hinv hu hpp hx hw (haircut_share_le_residual e _ hxp hcons hvm)).1
      · exact (convert_inv hinv hu hpp hx hw (haircut_share_le_residual e _ hxp hcons hvm)).2
    · exact hinv
  have hpl := warmupConvertCore_pnl_le e i (by rw [tl_acc_eq]; exact hp)
    (by rw [tl_acc_eq]; exact hw)
  rw [tl_acc_eq] at hpl
  refine ⟨hslab, ppt_le_of_slot hinv.1 hslab.1 (Q7b.ss_warmupConvertCore (e := e) (i := i)).used
    (of_warmupConvertCore (OthersFixed.refl i e)) ?_, hpl.1⟩
  unfold clamp_pos_i128; split <;> split <;> omega

theorem restartWarmupIf_pnl {M : Nat} {e e' : RiskEngine} {i : Nat} {b : Bool}
    (h : Local.restartWarmupIf M e i b = .ok e') (j : Nat) : (acct e' j).pnl = (acct e j).pnl := by
  rw [← tl_acc_eq]
  unfold Local.restartWarmupIf at h
  split at h
  · unfold Local.update_warmup_slope at h
    split at h
    · cases h
    · cases h; rw [acc_modAcc]; split
      · rename_i h; obtain ⟨rfl, _⟩ := h; rfl
      · rfl
  · cases h; rfl

/-- **The after-commit phase of a trade keeps the slab invariant** (`colada.rs:3428–3449`):
    restart both warmups, settle both losses, convert both matured profits, update both slopes.
    Hypotheses: `hinv` — the slab invariant after the commit (`tradeCommit_slab`); `hul` — two
    distinct accounts (`colada.rs:2999`); `hroom` — `pnl_pos_tot < 2^127` after the commit
    (`NoSat`; no later step raises it); `hlu`, `hll` — both PnL are `i128` (`Account.WF`; the
    commit writes them through checked arithmetic, `colada.rs:3136–3184`). -/
theorem tradeAfter_slab {M : Nat} {e e' : RiskEngine} {l u una lna : Nat} {g : TradeLegs}
    (hinv : SlabInv M e) (hul : u ≠ l) (hroom : e.pnl_pos_tot < 2 ^ 127)
    (hlu : I128_MIN ≤ (acct e u).pnl) (hll : I128_MIN ≤ (acct e l).pnl)
    (h : tradeAfter M e l u g una lna = .ok e') : SlabInv M e' := by
  unfold tradeAfter at h; simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  obtain ⟨s1, p1, _⟩ := restartWarmupIf_slab hinv h1
  obtain ⟨s2, p2, _⟩ := restartWarmupIf_slab s1 h2
  have hP2 : e2.pnl_pos_tot ≤ U128_MAX := by unfold U128_MAX; omega
  have hlu2 : I128_MIN ≤ (acct e2 u).pnl := by
    rw [restartWarmupIf_pnl h2, restartWarmupIf_pnl h1]; exact hlu
  have hll2 : I128_MIN ≤ (acct e2 l).pnl := by
    rw [restartWarmupIf_pnl h2, restartWarmupIf_pnl h1]; exact hll
  obtain ⟨s3, n3⟩ := settle_loss_only_slab s2 hP2 hlu2 h3
  have q3 := settle_loss_only_ppt_le s2 hP2 hlu2 h3
  have hl3 : (acct e3 l).pnl = (acct e2 l).pnl := by
    rw [(settle_loss_only_core h3).2, ← acc_eq_acct, ← acc_eq_acct,
      of_settleLossCore (OthersFixed.refl u e2) l (Ne.symm hul)]
  have hP3 : e3.pnl_pos_tot ≤ U128_MAX := by unfold U128_MAX; omega
  have hll3 : I128_MIN ≤ (acct e3 l).pnl := by rw [hl3]; exact hll2
  obtain ⟨s4, n4⟩ := settle_loss_only_slab s3 hP3 hll3 h4
  have q4 := settle_loss_only_ppt_le s3 hP3 hll3 h4
  have hu4 : (acct e4 u).pnl = (acct e3 u).pnl := by
    rw [(settle_loss_only_core h4).2, ← acc_eq_acct, ← acc_eq_acct,
      of_settleLossCore (OthersFixed.refl l e3) u hul]
  obtain ⟨s5, q5, _⟩ := settle_warmup_slab s4 (by omega) (by rw [hu4]; exact n3) h5
  have hl5 : (acct e5 l).pnl = (acct e4 l).pnl := by
    rw [← acc_eq_acct, ← acc_eq_acct, settle_warmup_others_fixed h5 l (Ne.symm hul)]
  obtain ⟨s6, _, _⟩ := settle_warmup_slab s5 (by omega) (by rw [hl5]; exact n4) h6
  exact (update_warmup_slope_slab (update_warmup_slope_slab s6 h7).1 h).1

end ColadaEngine.Percolator.TradeInv
