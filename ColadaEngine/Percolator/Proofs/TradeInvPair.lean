/-
  `execute_trade` (`colada.rs:2978–3470`, model `Percolator/Trading.lean`): the two traders are
  inside the exact aggregates at every stage, and the steps of `tradeAfter` (`colada.rs:3418–3449`)
  keep the slab invariant one account after the other.
-/
import ColadaEngine.Percolator.Kani.Part2Q6e
import ColadaEngine.Percolator.Kani.Part3d

namespace ColadaEngine.Percolator.TradeInv
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani

theorem le_sum_map_of_mem {L : List Nat} {x : Nat} (hx : x ∈ L) (f : Nat → Nat) :
    f x ≤ (L.map f).sum := by
  induction L with
  | nil => cases hx
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · omega
    · have := ih hx'; omega

theorem two_le_sum_map {L : List Nat} (hn : L.Nodup) {u l : Nat} (hu : u ∈ L) (hl : l ∈ L)
    (hne : u ≠ l) (f : Nat → Nat) : f u + f l ≤ (L.map f).sum := by
  induction L with
  | nil => cases hu
  | cons a L ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hu with rfl | hu'
    · rcases List.mem_cons.1 hl with rfl | hl'
      · exact absurd rfl hne
      · have := le_sum_map_of_mem hl' f; omega
    · rcases List.mem_cons.1 hl with rfl | hl'
      · have := le_sum_map_of_mem hu' f; omega
      · have := ih hn.2 hu' hl'; omega

/-- **Both traders are inside the totals.** While the aggregates are exact, the capital of the user
    and of the LP together is part of `c_tot`, and their positive PnL together is part of
    `pnl_pos_tot`: a step on one side can never use up the other side's share of either total.
    Hypotheses: `h` — exact aggregates (`AggregatesExact`, part of `SlabInv`); `hu`, `hl` — both
    slots used (`execute_trade` refuses otherwise, `colada.rs:2995`); `hne` — two different slots
    (the LP must have the LP kind and the user the user kind, `colada.rs:3011–3016`, so they
    cannot be one slot; `user_lp_distinct`). -/
theorem pair_le_aggregates {M : Nat} {e : RiskEngine} {u l : Nat} (h : AggregatesExact M e)
    (hu : is_used M e u = true) (hl : is_used M e l = true) (hne : u ≠ l) :
    (acct e u).capital + (acct e l).capital ≤ e.c_tot ∧
    clamp_pos_i128 (acct e u).pnl + clamp_pos_i128 (acct e l).pnl ≤ e.pnl_pos_tot := by
  have hn := nodup_filter_range M (is_used M e)
  constructor
  · rw [h.1]
    exact two_le_sum_map hn (mem_usedSlots.2 hu) (mem_usedSlots.2 hl) hne
      (fun i => (acct e i).capital)
  · rw [h.2.1]
    exact two_le_sum_map hn (mem_usedSlots.2 hu) (mem_usedSlots.2 hl) hne
      (fun i => clamp_pos_i128 (acct e i).pnl)

/-- The user and the LP of a trade that passed the kind checks are two different slots. -/
theorem user_lp_distinct {a b : Account} (hl : a.is_lp = true) (hu : b.is_user = true) :
    a ≠ b := by
  intro h
  subst h
  unfold Account.is_lp at hl
  unfold Account.is_user at hu
  simp only [beq_iff_eq] at hl hu
  rw [hl] at hu
  exact absurd hu (by decide)

/-! ## Slab shape of the per-account steps -/

/-- The slab shape (occupancy, free list, slab length) that `SlabInv_frame` needs unchanged. -/
def SameSlab (e e' : RiskEngine) : Prop :=
  e'.used = e.used ∧ e'.next_free = e.next_free ∧ e'.free_head = e.free_head ∧
  e'.accounts.size = e.accounts.size ∧ e'.vault = e.vault

theorem SameSlab.trans {a b c : RiskEngine} (h1 : SameSlab a b) (h2 : SameSlab b c) :
    SameSlab a c := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩

theorem sameSlab_setAcc (e : RiskEngine) (i : Nat) (a : Account) :
    SameSlab e (Local.setAcc e i a) :=
  ⟨rfl, rfl, rfl, by simp [Local.setAcc], rfl⟩

theorem sameSlab_modAcc (e : RiskEngine) (i : Nat) (f : Account → Account) :
    SameSlab e (Local.modAcc e i f) := sameSlab_setAcc _ _ _

theorem sameSlab_set_pnl (e : RiskEngine) (i : Nat) (p : Int) :
    SameSlab e (Local.set_pnl e i p) := by
  unfold Local.set_pnl
  exact (show SameSlab e { e with pnl_pos_tot := _ } from ⟨rfl, rfl, rfl, rfl, rfl⟩).trans
    (sameSlab_modAcc _ _ _)

theorem sameSlab_set_capital (e : RiskEngine) (i c : Nat) :
    SameSlab e (Local.set_capital e i c) := by
  unfold Local.set_capital
  exact (show SameSlab e { e with c_tot := _ } from ⟨rfl, rfl, rfl, rfl, rfl⟩).trans
    (sameSlab_modAcc _ _ _)

theorem sameSlab_settleLossCore (e : RiskEngine) (i : Nat) : SameSlab e (settleLossCore e i) := by
  have hstep : SameSlab e (lossPayStep e i) := by
    unfold lossPayStep; dsimp only
    split
    · exact (sameSlab_set_capital _ _ _).trans (sameSlab_set_pnl _ _ _)
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  unfold settleLossCore; dsimp only
  split
  · split
    · exact hstep.trans (sameSlab_set_pnl _ _ _)
    · exact hstep
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem set_pnl_ppt_le_max (E : RiskEngine) (i : Nat) (p : Int) :
    (Local.set_pnl E i p).pnl_pos_tot ≤ U128_MAX := by
  unfold Local.set_pnl
  exact u128_sat_sub_le_max _ _

theorem settleLossCore_ppt_le_max {e : RiskEngine} {i : Nat} (hP : e.pnl_pos_tot ≤ U128_MAX) :
    (settleLossCore e i).pnl_pos_tot ≤ U128_MAX := by
  have hs : (lossPayStep e i).pnl_pos_tot ≤ U128_MAX := by
    unfold lossPayStep; dsimp only
    split
    · exact set_pnl_ppt_le_max _ _ _
    · exact hP
  unfold settleLossCore; dsimp only
  split
  · split
    · exact set_pnl_ppt_le_max _ _ _
    · exact hs
  · exact hP

/-! ## The steps of `tradeAfter`, each keeping `SlabInv` -/

/-- The warmup restart writes only the slope and start slot of a used account. -/
theorem update_warmup_slope_slab {M : Nat} {e e' : RiskEngine} {i : Nat} (hinv : SlabInv M e)
    (h : Local.update_warmup_slope M e i = .ok e') :
    SlabInv M e' ∧ e'.pnl_pos_tot = e.pnl_pos_tot ∧ is_used M e' i = is_used M e i := by
  unfold Local.update_warmup_slope at h
  split at h
  · cases h
  · rename_i hu
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hu
    rw [tl_is_used_eq] at hu
    cases h
    rw [local_modAcc_eq]
    exact ⟨setAcct_inert_inv hinv hu rfl rfl rfl rfl, rfl, rfl⟩

/-- `if grew { update_warmup_slope(idx)? }` keeps the slab invariant. -/
theorem restartWarmupIf_slab {M : Nat} {e e' : RiskEngine} {i : Nat} {b : Bool}
    (hinv : SlabInv M e) (h : Local.restartWarmupIf M e i b = .ok e') :
    SlabInv M e' ∧ e'.pnl_pos_tot = e.pnl_pos_tot ∧ is_used M e' i = is_used M e i := by
  unfold Local.restartWarmupIf at h
  split at h
  · exact update_warmup_slope_slab hinv h
  · cases h; exact ⟨hinv, rfl, rfl⟩

/-- **Loss settlement keeps the slab invariant** (`colada.rs:3458`, `settle_loss_only`): the
    loss leaves capital, the uncovered rest is written off, every aggregate stays exact and the
    vault still covers capital plus insurance. Hypothesis: `hlo` — the PnL is an `i128`
    (`Account.WF`). -/
theorem settle_loss_only_slab {M : Nat} {e e' : RiskEngine} {i : Nat} (hinv : SlabInv M e)
    (hP : e.pnl_pos_tot ≤ U128_MAX) (hlo : I128_MIN ≤ (acct e i).pnl)
    (h : settle_loss_only M e i = .ok e') : SlabInv M e' ∧ 0 ≤ (acct e' i).pnl := by
  have hu : is_used M e i = true := by
    unfold settle_loss_only at h
    rw [tl_is_used_eq] at h
    cases hu : is_used M e i with
    | false => simp [hu] at h
    | true => rfl
  have hsz : i < e.accounts.size := by rw [hinv.2.2.2.1]; exact is_used_lt hu
  have hcons : Conservation e := hinv.2.1
  have hct : e.c_tot ≤ U128_MAX := by
    have := hinv.2.2.2.2.2.2; unfold Conservation at hcons; omega
  obtain ⟨_, _, _, hagg, hp0, hc⟩ := settle_loss_only_inv h hsz hinv.1 hct hP hlo
  have he : e' = settleLossCore e i := by
    unfold settle_loss_only at h
    rw [tl_is_used_eq, hu] at h
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
    exact h.symm
  obtain ⟨s1, s2, s3, s4, s5⟩ := sameSlab_settleLossCore e i
  rw [← he] at s1 s2 s3 s4 s5
  exact ⟨SlabInv_frame hinv hagg (hc hcons) s1 s2 s3 s4 s5, hp0⟩

/-- **The two loss settlements of a trade compose** (`colada.rs:3439–3440`): settling the user's
    loss and then the LP's keeps the slab invariant, whatever the order of magnitudes — the LP's
    capital and PnL are still inside the (exact) totals after the user's step.
    Hypotheses: both PnL are `i128` (`Account.WF`); `pnl_pos_tot` is a `u128` (`RiskEngine.WF`). -/
theorem settle_loss_pair_slab {M : Nat} {e e1 e2 : RiskEngine} {u l : Nat} (hinv : SlabInv M e)
    (hne : u ≠ l) (hP : e.pnl_pos_tot ≤ U128_MAX) (hlu : I128_MIN ≤ (acct e u).pnl)
    (hll : I128_MIN ≤ (acct e l).pnl)
    (h1 : settle_loss_only M e u = .ok e1) (h2 : settle_loss_only M e1 l = .ok e2) :
    SlabInv M e2 ∧ 0 ≤ (acct e2 l).pnl := by
  obtain ⟨hinv1, _⟩ := settle_loss_only_slab hinv hP hlu h1
  have he1 : e1 = settleLossCore e u := by
    unfold settle_loss_only at h1
    split at h1
    · cases h1
    · cases h1; rfl
  have hl1 : (acct e1 l).pnl = (acct e l).pnl := by
    have := of_settleLossCore (idx := u) (OthersFixed.refl u e) l (Ne.symm hne)
    rw [he1, ← acc_eq_acct, ← acc_eq_acct, this]
  have hP1 : e1.pnl_pos_tot ≤ U128_MAX := by rw [he1]; exact settleLossCore_ppt_le_max hP
  exact settle_loss_only_slab hinv1 hP1 (hl1 ▸ hll) h2

end ColadaEngine.Percolator.TradeInv
