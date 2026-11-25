/-
  Conservation of `execute_trade` (`colada.rs:2978`), second half: the post-fill phase
  (`tradeAfter`: warmup restarts, loss settlement and profit conversion of both sides) keeps
  `c_tot + insurance ≤ vault`, given that both sides' positive PnL are disjoint parts of
  `pnl_pos_tot` when it starts. See `docs/scope/fg.md`.
-/
import ColadaEngine.Percolator.Kani.FinalFGc

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator ColadaEngine.Percolator.Local

theorem posPart_lt127 {p : Int} (hp : p ≤ I128_MAX) : posPart p < 2 ^ 127 :=
  _root_.ColadaEngine.Percolator.posPart_le_max hp

section steps
variable {M : Nat} {e e' : RiskEngine} {i j k : Nat}

theorem cp2_modAcc {u l : Nat} {f : Account → Account} (h : CP2 e u l)
    (hf : ∀ a, (f a).capital = a.capital) : CP2 (modAcc e k f) u l :=
  h.step (Or.inl rfl) (ms_modAcc hf)

theorem cp2_set_pnl {u l : Nat} {p : Int} (h : CP2 e u l) : CP2 (set_pnl e k p) u l :=
  h.step (Or.inl rfl) ms_set_pnl

theorem CP2.idx {u l : Nat} (h : CP2 e u l) (hi : i = u ∨ i = l) : i < e.accounts.size := by
  rcases hi with rfl | rfl
  · exact h.hu
  · exact h.hl

theorem set_capital_ppt {c : Nat} : (set_capital e i c).pnl_pos_tot = e.pnl_pos_tot := rfl

/-- Converting profit into capital: the capital of account `i` grows by at most `y`, and `y` is
    at most the vault's surplus over capital and insurance, so `CP2` is kept. -/
theorem set_capital_up_cp2 {u l y : Nat} (h : CP2 e u l) (hi : i = u ∨ i = l)
    (hy : y ≤ e.vault - (e.c_tot + e.insurance_fund.balance)) :
    CP2 (set_capital e i (add_u128 (acc e i).capital y)) u l := by
  have hiz := h.idx hi
  obtain ⟨hne, hu, hl, hc, hv, hp⟩ := h
  have hself : (acc (set_capital e i (add_u128 (acc e i).capital y)) i).capital =
      add_u128 (acc e i).capital y := by rw [acc_set_capital_self hiz]
  have hoth : ∀ j, j ≠ i →
      (acc (set_capital e i (add_u128 (acc e i).capital y)) j).capital = (acc e j).capital := by
    intro j hj; unfold set_capital; dsimp only; rw [acc_modAcc, if_neg (fun h => hj h.1.symm)]; rfl
  have hcapi : (acc e i).capital ≤ e.c_tot := by rcases hi with rfl | rfl <;> omega
  have hge : (acc e i).capital ≤ add_u128 (acc e i).capital y :=
    u128_sat_add_ge_left (by omega)
  have hle : add_u128 (acc e i).capital y ≤ (acc e i).capital + y := Local.u128_sat_add_le
  have hct : (set_capital e i (add_u128 (acc e i).capital y)).c_tot =
      e.c_tot + (add_u128 (acc e i).capital y - (acc e i).capital) := by
    unfold set_capital; dsimp only; rw [modAcc_c_tot]; dsimp only
    rw [if_pos hge]; exact Local.u128_sat_add_eq (by omega)
  have hsz : (set_capital e i (add_u128 (acc e i).capital y)).accounts.size = e.accounts.size := by
    unfold set_capital; exact modAcc_accounts_size
  refine ⟨hne, by rw [hsz]; exact hu, by rw [hsz]; exact hl, ?_, by rw [set_capital_vault]; exact hv, ?_⟩
  · rw [set_capital_insurance, set_capital_vault, hct]; omega
  · rw [hct]
    rcases hi with rfl | rfl
    · rw [hself, hoth l (Ne.symm hne)]; omega
    · rw [hself, hoth u hne]; omega

/-- `warmupConvertCore` keeps `CP2` when the converting account's positive PnL is part of
    `pnl_pos_tot` (the haircut then caps the conversion at the vault's surplus). -/
theorem warmupConvertCore_cp2 {u l : Nat} (h : CP2 e u l) (hi : i = u ∨ i = l)
    (hp : posPart (acc e i).pnl ≤ e.pnl_pos_tot) : CP2 (warmupConvertCore e i) u l := by
  unfold warmupConvertCore; dsimp only
  split
  · rename_i hpos
    refine cp2_modAcc ?_ (fun _ => rfl)
    refine cp2_modAcc ?_ (fun _ => rfl)
    split
    · rename_i hx
      have hpp : (acc e i).pnl.toNat ≤ e.pnl_pos_tot := by
        unfold posPart at hp; simp [hpos] at hp; omega
      have hxle : min (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
          (warmup_cap_for e (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
            (acc e i).warmup_slope_per_step (u64_sat_sub e.current_slot
              (acc e i).warmup_started_at_slot)) ≤ e.pnl_pos_tot :=
        Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans Local.u128_sat_sub_le hpp)
      have hy := haircut_y_le h.cons h.vault hxle (by omega)
      generalize (if (haircut_ratio e).2 = 0 then _ else _) = y at hy ⊢
      generalize (acc e i).pnl - _ = np
      have h1 : CP2 (set_pnl e i np) u l := cp2_set_pnl h
      have h2 := set_capital_up_cp2 (y := y) h1 hi (by simpa using hy)
      exact h2.step hi (ms_pay_fee_debt (h2.idx hi))
    · exact h
  · exact h

/-- A write of `p` over a non-positive PnL keeps "both sides' positive PnL are disjoint parts of
    `pnl_pos_tot`" (the total only grows, by `max(p, 0)`, saturating at `u128::MAX`, which
    still covers two `i128` values). -/
theorem set_pnl_pair_nonpos {p : Int} (hij : i ≠ j) (hiz : i < e.accounts.size)
    (hold : (acc e i).pnl ≤ 0) (hp : p ≤ I128_MAX)
    (hpair : posPart (acc e i).pnl + posPart (acc e j).pnl ≤ e.pnl_pos_tot)
    (hmj : (acc e j).pnl ≤ I128_MAX) :
    posPart (acc (set_pnl e i p) i).pnl + posPart (acc (set_pnl e i p) j).pnl ≤
      (set_pnl e i p).pnl_pos_tot ∧
    (acc (set_pnl e i p) j).pnl = (acc e j).pnl ∧ (acc (set_pnl e i p) i).pnl ≤ I128_MAX := by
  have hj : (acc (set_pnl e i p) j).pnl = (acc e j).pnl := by
    unfold set_pnl; dsimp only; rw [acc_modAcc, if_neg (fun h => hij h.1)]; rfl
  have hi' : (acc (set_pnl e i p) i).pnl = p := by
    unfold set_pnl; dsimp only; rw [acc_modAcc, if_pos ⟨rfl, hiz⟩]
  have h0 : posPart (acc e i).pnl = 0 := by unfold posPart; split <;> omega
  have hbp := posPart_lt127 hp
  have hbj := posPart_lt127 hmj
  refine ⟨?_, hj, by rw [hi']; exact hp⟩
  rw [hj, hi']
  unfold set_pnl; dsimp only; rw [modAcc_pnl_pos_tot]; dsimp only
  rw [h0] at hpair ⊢
  unfold u128_sat_sub u128_sat_add satU
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

theorem settleLossCore_pair (hij : i ≠ j) (hiz : i < e.accounts.size)
    (hpair : posPart (acc e i).pnl + posPart (acc e j).pnl ≤ e.pnl_pos_tot)
    (hmi : (acc e i).pnl ≤ I128_MAX) (hmj : (acc e j).pnl ≤ I128_MAX) :
    posPart (acc (settleLossCore e i) i).pnl + posPart (acc (settleLossCore e i) j).pnl ≤
      (settleLossCore e i).pnl_pos_tot ∧
    (acc (settleLossCore e i) j).pnl = (acc e j).pnl ∧
    (acc (settleLossCore e i) i).pnl ≤ I128_MAX := by
  unfold settleLossCore
  split
  · rename_i hneg
    dsimp only
    have hA : posPart (acc (lossPayStep e i) i).pnl + posPart (acc (lossPayStep e i) j).pnl ≤
        (lossPayStep e i).pnl_pos_tot ∧ (acc (lossPayStep e i) j).pnl = (acc e j).pnl ∧
        (acc (lossPayStep e i) i).pnl ≤ I128_MAX ∧
        (lossPayStep e i).accounts.size = e.accounts.size := by
      unfold lossPayStep; dsimp only
      split
      · have hsz : (set_capital e i ((acc e i).capital -
            min (neg_i128_to_u128 (acc e i).pnl) (acc e i).capital)).accounts.size =
            e.accounts.size := by unfold set_capital; exact modAcc_accounts_size
        have := set_pnl_pair_nonpos (e := set_capital e i ((acc e i).capital -
            min (neg_i128_to_u128 (acc e i).pnl) (acc e i).capital))
          (p := i128_sat_add (acc e i).pnl (u128_as_i128 (min (neg_i128_to_u128 (acc e i).pnl)
            (acc e i).capital))) hij (by rw [hsz]; exact hiz)
          (by rw [set_capital_pnl]; omega) i128_sat_add_le_max
          (by rw [set_capital_pnl, set_capital_pnl, set_capital_ppt]; exact hpair)
          (by rw [set_capital_pnl]; exact hmj)
        rw [set_capital_pnl] at this
        exact ⟨this.1, this.2.1, this.2.2, by rw [set_pnl_accounts_size, hsz]⟩
      · exact ⟨hpair, rfl, hmi, rfl⟩
    split
    · rename_i hn
      have := set_pnl_pair_nonpos (e := lossPayStep e i) (p := 0) hij (by rw [hA.2.2.2]; exact hiz)
        (by omega) (by unfold I128_MAX; omega) hA.1 (by rw [hA.2.1]; exact hmj)
      exact ⟨this.1, this.2.1.trans hA.2.1, this.2.2⟩
    · exact ⟨hA.1, hA.2.1, hA.2.2.1⟩
  · exact ⟨hpair, rfl, hmi⟩

theorem pp_transfer {e e' : RiskEngine} (hppt : e'.pnl_pos_tot = e.pnl_pos_tot)
    (hpnl : (acc e' j).pnl = (acc e j).pnl) (h : posPart (acc e j).pnl ≤ e.pnl_pos_tot) :
    posPart (acc e' j).pnl ≤ e'.pnl_pos_tot := by rw [hppt, hpnl]; exact h

theorem pay_fee_debt_pk :
    (pay_fee_debt_from_capital e i).pnl_pos_tot = e.pnl_pos_tot ∧
    (acc (pay_fee_debt_from_capital e i) j).pnl = (acc e j).pnl := by
  unfold pay_fee_debt_from_capital; dsimp only
  split
  · split
    · refine ⟨rfl, (pnl_modAcc_of ?_).trans ?_⟩
      · intro _; rfl
      · rw [creditInsurance_acc, set_capital_pnl]
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- After account `i` converts profit, the OTHER account's positive PnL is still part of
    `pnl_pos_tot`: exactly when the update does not saturate, and because the saturated total
    `u128::MAX − old` exceeds any `i128` when it does. -/
theorem warmupConvertCore_other_pp (hij : i ≠ j)
    (hpair : posPart (acc e i).pnl + posPart (acc e j).pnl ≤ e.pnl_pos_tot)
    (hmi : (acc e i).pnl ≤ I128_MAX) (hmj : (acc e j).pnl ≤ I128_MAX) :
    posPart (acc (warmupConvertCore e i) j).pnl ≤ (warmupConvertCore e i).pnl_pos_tot := by
  have hj0 : posPart (acc e j).pnl ≤ e.pnl_pos_tot := by omega
  unfold warmupConvertCore; dsimp only
  split
  · rename_i hpos
    refine pp_transfer modAcc_pnl_pos_tot (pnl_modAcc_of ?_) ?_
    · intro _; rfl
    refine pp_transfer modAcc_pnl_pos_tot (pnl_modAcc_of ?_) ?_
    · intro _; rfl
    split
    · rename_i hx
      refine pp_transfer (pay_fee_debt_pk (j := j)).1 (pay_fee_debt_pk (j := j)).2 ?_
      refine pp_transfer set_capital_ppt set_capital_pnl ?_
      have hle : min (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
          (warmup_cap_for e (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
            (acc e i).warmup_slope_per_step (u64_sat_sub e.current_slot
              (acc e i).warmup_started_at_slot)) ≤ (acc e i).pnl.toNat :=
        Nat.le_trans (Nat.min_le_left _ _) Local.u128_sat_sub_le
      generalize min (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
          (warmup_cap_for e (u128_sat_sub (acc e i).pnl.toNat (acc e i).reserved_pnl)
            (acc e i).warmup_slope_per_step (u64_sat_sub e.current_slot
              (acc e i).warmup_started_at_slot)) = x at hle ⊢
      have hx127 : x < 2 ^ 127 := by unfold I128_MAX at hmi; omega
      rw [u128_as_i128_small hx127]
      have hj : (acc (set_pnl e i ((acc e i).pnl - x)) j).pnl = (acc e j).pnl := by
        unfold set_pnl; dsimp only; rw [acc_modAcc, if_neg (fun h => hij h.1)]; rfl
      rw [hj]
      have hbi := posPart_lt127 hmi
      have hbj := posPart_lt127 hmj
      have hposi : posPart (acc e i).pnl = (acc e i).pnl.toNat := by unfold posPart; simp [hpos]
      have hposn : posPart ((acc e i).pnl - x) = (acc e i).pnl.toNat - x := by
        unfold posPart; split <;> omega
      rw [hposi] at hpair hbi
      unfold set_pnl; dsimp only; rw [modAcc_pnl_pos_tot]; dsimp only
      rw [hposn, hposi]
      unfold u128_sat_sub u128_sat_add satU
      split <;> (try split) <;> (try split) <;> (try split) <;> omega
    · exact hj0
  · exact hj0

/-- Restarting a warmup or writing a slope moves neither PnL nor `pnl_pos_tot`. -/
theorem restartWarmupIf_pk {b : Bool} (hs : restartWarmupIf M e i b = .ok e') :
    e'.pnl_pos_tot = e.pnl_pos_tot ∧ ∀ j, (acc e' j).pnl = (acc e j).pnl := by
  unfold restartWarmupIf at hs
  split at hs
  · unfold update_warmup_slope at hs
    split at hs
    · cases hs
    · cases hs; exact ⟨rfl, fun _ => by apply pnl_modAcc_of; intro _; rfl⟩
  · cases hs; exact ⟨rfl, fun _ => rfl⟩

end steps

section trade
variable {M : Nat} {e e' : RiskEngine}

/-- The post-fill phase of a trade keeps `CP2` (in particular `c_tot + insurance ≤ vault`)
    when it starts with both sides' positive PnL disjoint parts of `pnl_pos_tot` and both PnL
    `i128` values. Loss settlement keeps that pair fact (it only writes over non-positive PnL);
    the user's profit conversion is backed by the haircut, and leaves the LP's positive PnL
    inside `pnl_pos_tot`, so the LP's conversion is backed too. -/
theorem tradeAfter_cp2 {l u una lna : Nat} {g : TradeLegs} (hc : CP2 e u l)
    (hpair : posPart (acc e u).pnl + posPart (acc e l).pnl ≤ e.pnl_pos_tot)
    (hmu : (acc e u).pnl ≤ I128_MAX) (hml : (acc e l).pnl ≤ I128_MAX)
    (h : tradeAfter M e l u g una lna = .ok e') : CP2 e' u l := by
  unfold tradeAfter at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, e7, h7, h⟩ := h
  have hne := hc.ne
  -- warmup restarts
  have k1 := restartWarmupIf_pk h1
  have k2 := restartWarmupIf_pk h2
  have c2 := (hc.step (Or.inl rfl) (restartWarmupIf_ms h1)).step (Or.inl rfl) (restartWarmupIf_ms h2)
  have p2 : posPart (acc e2 u).pnl + posPart (acc e2 l).pnl ≤ e2.pnl_pos_tot := by
    rw [k2.1, k1.1, k2.2, k1.2, k2.2, k1.2]; exact hpair
  have mu2 : (acc e2 u).pnl ≤ I128_MAX := by rw [k2.2, k1.2]; exact hmu
  have ml2 : (acc e2 l).pnl ≤ I128_MAX := by rw [k2.2, k1.2]; exact hml
  -- loss settlement, user then LP
  unfold settle_loss_only at h3 h4
  split at h3
  · cases h3
  cases h3
  split at h4
  · cases h4
  cases h4
  have c3 := c2.step (Or.inl rfl) (settleLossCore_ms c2.hu)
  have s3 := settleLossCore_pair hne c2.hu p2 mu2 ml2
  have c4 := c3.step (Or.inr rfl) (settleLossCore_ms c3.hl)
  have s4 := settleLossCore_pair (Ne.symm hne) c3.hl (by rw [Nat.add_comm]; exact s3.1)
    (by rw [s3.2.1]; exact ml2) s3.2.2
  generalize settleLossCore (settleLossCore e2 u) l = e4 at c4 s4 h5
  -- user's conversion
  unfold settle_warmup_to_capital at h5 h6
  split at h5
  · cases h5
  cases h5
  have s4' := settleLossCore_pair hne c4.hu (by rw [Nat.add_comm]; exact s4.1)
    (by rw [s4.2.1]; exact s3.2.2) s4.2.2
  have c4' := c4.step (Or.inl rfl) (settleLossCore_ms c4.hu)
  generalize settleLossCore e4 u = e4' at c4' s4' h6
  have c5 := warmupConvertCore_cp2 c4' (Or.inl rfl) (by omega)
  have pl5 := warmupConvertCore_other_pp hne s4'.1 s4'.2.2 (by rw [s4'.2.1]; exact s4.2.2)
  generalize warmupConvertCore e4' u = e5 at c5 pl5 h6
  -- LP's conversion
  split at h6
  · cases h6
  cases h6
  have c6 := warmupConvertCore_cp2 (c5.step (Or.inr rfl) (settleLossCore_ms c5.hl)) (Or.inr rfl)
    (settleLossCore_pp pl5)
  exact ((c6.step (Or.inl rfl) (update_warmup_slope_ms h7)).step (Or.inl rfl)
    (update_warmup_slope_ms h))

end trade

end ColadaEngine.Percolator.Kani
