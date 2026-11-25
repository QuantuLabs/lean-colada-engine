/-
  Kani harnesses 1–49 of `percolator/tests/kani.rs` (part P2d): harness 31, the per-account
  clause of `valid_state` through `settle_warmup_to_capital`, over the `Trading` model (wt/i),
  reusing scope P parts d and f.
-/
import ColadaEngine.Percolator.Kani.Part1f

namespace ColadaEngine.Percolator.Kani.Part1P2d
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani.Part1
set_option autoImplicit false

/-! ## Harness 31 `fast_valid_preserved_by_settle_warmup_to_capital` (`kani.rs:1741`) -/

/-- The per-account clause of Kani's `valid_state` (`kani.rs:222–230`): the PnL reserved for
    pending withdrawals never exceeds the positive PnL. -/
def ResOK (a : Account) : Prop := (a.reserved_pnl : Int) ≤ max a.pnl 0

theorem resOK_iff (a : Account) : ResOK a ↔ a.reserved_pnl ≤ Local.posPart a.pnl := by
  unfold ResOK Local.posPart
  split <;> omega

theorem rp_modAcc (e : RiskEngine) (i : Nat) (f : Account → Account)
    (hf : ∀ a, (f a).reserved_pnl = a.reserved_pnl ∧ (f a).pnl = a.pnl) :
    ResOK (Local.acc (Local.modAcc e i f) i) ↔ ResOK (Local.acc e i) := by
  have h := acc_modAcc_keep e i f (fun a => (a.reserved_pnl, a.pnl))
    (by intro a; simp only [(hf a).1, (hf a).2])
  simp only [Prod.mk.injEq] at h
  unfold ResOK; rw [h.1, h.2]

theorem rp_set_capital (e : RiskEngine) (i c : Nat) :
    ResOK (Local.acc (Local.set_capital e i c) i) ↔ ResOK (Local.acc e i) := by
  unfold Local.set_capital
  exact rp_modAcc _ i _ (fun _ => ⟨rfl, rfl⟩)

theorem reserved_set_capital (e : RiskEngine) (i c : Nat) :
    (Local.acc (Local.set_capital e i c) i).reserved_pnl = (Local.acc e i).reserved_pnl := by
  unfold Local.set_capital
  exact acc_modAcc_keep _ i _ Account.reserved_pnl (fun _ => rfl)

theorem rp_pay_fee_debt (e : RiskEngine) (i : Nat) (h : ResOK (Local.acc e i)) :
    ResOK (Local.acc (Local.pay_fee_debt_from_capital e i) i) := by
  unfold Local.pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · refine (rp_modAcc _ i _ ?_).2 ((rp_set_capital e i _).2 h)
      intro a; exact ⟨rfl, rfl⟩
    · exact h
  · exact h

/-- Writing a PnL keeps the clause when the new PnL still covers the reservation. -/
theorem rp_set_pnl (e : RiskEngine) (i : Nat) (p : Int)
    (hp : ((Local.acc e i).reserved_pnl : Int) ≤ max p 0) :
    ResOK (Local.acc (Local.set_pnl e i p) i) := by
  by_cases hi : i < e.accounts.size
  · rw [(acc_set_pnl e p hi).1]; exact hp
  · have hs : (Local.set_pnl e i p).accounts.size = e.accounts.size := by
      unfold Local.set_pnl Local.modAcc; exact size_setAcc _ _ _
    rw [acc_out _ (by rw [hs]; exact hi)]
    unfold ResOK; decide

theorem rp_settleLoss (e : RiskEngine) (i : Nat) (h : ResOK (Local.acc e i)) :
    ResOK (Local.acc (settleLossCore e i) i) := by
  unfold settleLossCore
  split
  · rename_i hneg
    have hr0 : (Local.acc e i).reserved_pnl = 0 := by unfold ResOK at h; omega
    have hl : ResOK (Local.acc (lossPayStep e i) i) ∧
        (Local.acc (lossPayStep e i) i).reserved_pnl = 0 := by
      unfold lossPayStep
      dsimp only
      split
      · have hres : ∀ (x : RiskEngine) (p : Int), (Local.acc (Local.set_pnl x i p) i).reserved_pnl =
            (Local.acc x i).reserved_pnl := by
          intro x p
          unfold Local.set_pnl
          exact acc_modAcc_keep _ i _ Account.reserved_pnl (fun _ => rfl)
        have hc : (Local.acc (Local.set_capital e i ((Local.acc e i).capital -
            min (neg_i128_to_u128 (Local.acc e i).pnl) (Local.acc e i).capital)) i).reserved_pnl = 0 := by
          rw [reserved_set_capital]; exact hr0
        refine ⟨rp_set_pnl _ _ _ ?_, by rw [hres, hc]⟩
        rw [hc]; omega
      · exact ⟨h, hr0⟩
    dsimp only
    split
    · apply rp_set_pnl; rw [hl.2]; omega
    · exact hl.1
  · exact h

theorem rp_warmupConvert (e : RiskEngine) (i : Nat) (h : ResOK (Local.acc e i)) :
    ResOK (Local.acc (warmupConvertCore e i) i) := by
  unfold warmupConvertCore
  dsimp only
  split
  · rename_i hpos
    refine (rp_modAcc _ i _ ?_).2 ?_
    · intro a; exact ⟨rfl, rfl⟩
    refine (rp_modAcc _ i _ ?_).2 ?_
    · intro a; exact ⟨rfl, rfl⟩
    split
    · apply rp_pay_fee_debt
      rw [rp_set_capital]
      apply rp_set_pnl
      generalize hx : min (u128_sat_sub (Local.acc e i).pnl.toNat (Local.acc e i).reserved_pnl) _ = x
      have hxa : x ≤ u128_sat_sub (Local.acc e i).pnl.toNat (Local.acc e i).reserved_pnl := by
        rw [← hx]; exact Nat.min_le_left _ _
      have hlt := u128_sat_sub_lt (Local.acc e i).pnl.toNat (Local.acc e i).reserved_pnl
      have hsub : u128_sat_sub (Local.acc e i).pnl.toNat (Local.acc e i).reserved_pnl ≤
          (Local.acc e i).pnl.toNat - (Local.acc e i).reserved_pnl := by
        unfold u128_sat_sub satU; split <;> (try split) <;> omega
      have := u128_as_i128_le (x := x) (by omega)
      unfold ResOK at h
      omega
    · exact h
  · exact h

/-- Harness 31 (per-account clause), for every capital, PnL, slope, slot and insurance: if the
    PnL reserved for pending withdrawals is covered by the positive PnL before
    `settle_warmup_to_capital`, it still is after. Converting matured profit to capital never
    eats into reserved profit (the conversion is capped at `pnl − reserved`), and a loss can
    only be settled when nothing is reserved. No hypothesis beyond the clause itself; every
    other account is unchanged (`settle_warmup_frame`, scope P), so the clause holds for all
    used accounts after the call iff it held before. -/
theorem settle_warmup_keeps_reserved {M i : Nat} {e e' : RiskEngine}
    (h : settle_warmup_to_capital M e i = .ok e')
    (hr : (Local.acc e i).reserved_pnl ≤ Local.posPart (Local.acc e i).pnl) :
    (Local.acc e' i).reserved_pnl ≤ Local.posPart (Local.acc e' i).pnl := by
  rw [← resOK_iff] at hr ⊢
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  · cases h; exact rp_warmupConvert _ _ (rp_settleLoss e i hr)

/-- The structural fields of Kani's `valid_state` (`kani.rs:187–202`): bitmap, account count,
    cursors and free-list head. -/
def Structural (e : RiskEngine) : Nat × Array Nat × Nat × Nat × Nat × Nat :=
  (e.num_used_accounts, e.used, e.crank_cursor, e.gc_cursor, e.liq_cursor, e.free_head)

theorem st_pay_fee_debt (e : RiskEngine) (i : Nat) :
    Structural (Local.pay_fee_debt_from_capital e i) = Structural e := by
  unfold Local.pay_fee_debt_from_capital; dsimp only
  split
  · split <;> rfl
  · rfl

theorem st_settleLoss (e : RiskEngine) (i : Nat) : Structural (settleLossCore e i) = Structural e := by
  unfold settleLossCore lossPayStep; dsimp only
  split
  · split <;> (try split) <;> rfl
  · rfl

theorem st_modAcc (e : RiskEngine) (i : Nat) (f : Account → Account) :
    Structural (Local.modAcc e i f) = Structural e := rfl
theorem st_set_capital (e : RiskEngine) (i c : Nat) :
    Structural (Local.set_capital e i c) = Structural e := rfl
theorem st_set_pnl (e : RiskEngine) (i : Nat) (p : Int) :
    Structural (Local.set_pnl e i p) = Structural e := rfl

theorem st_warmupConvert (e : RiskEngine) (i : Nat) :
    Structural (warmupConvertCore e i) = Structural e := by
  unfold warmupConvertCore; dsimp only
  split
  · simp only [st_modAcc]
    split
    · simp only [st_modAcc, st_pay_fee_debt, st_set_capital, st_set_pnl]
    · rfl
  · rfl

/-- Harness 31 (structural clause): `settle_warmup_to_capital` never touches the bitmap, the
    account count, the cursors or the free list. With `settle_warmup_keeps_reserved` and the
    frame `settle_warmup_frame` (scope P), every clause of `valid_state` holds after the call
    when it held before, for every input. -/
theorem settle_warmup_structural {M i : Nat} {e e' : RiskEngine}
    (h : settle_warmup_to_capital M e i = .ok e') : Structural e' = Structural e := by
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  · cases h; rw [st_warmupConvert, st_settleLoss]

/-! ## Harness 28 `fast_valid_preserved_by_deposit` (`kani.rs:1664`) -/

theorem depositFeeCore_keeps (f : Nat) (a : Account) (amt now : Nat) :
    (depositFeeCore f a amt now).1.reserved_pnl = a.reserved_pnl ∧
      (depositFeeCore f a amt now).1.pnl = a.pnl := by
  unfold depositFeeCore; dsimp only
  split <;> split <;> exact ⟨rfl, rfl⟩

theorem resOK_setAcc (e : RiskEngine) (i : Nat) (a : Account) (h : ResOK a) :
    ResOK (Local.acc (Local.setAcc e i a) i) := by
  by_cases hi : i < e.accounts.size
  · rw [acc_setAcc_self _ _ hi]; exact h
  · rw [acc_out _ (by rw [size_setAcc]; exact hi)]
    unfold ResOK; decide

/-- Harness 28, for every engine, amount and slot (Kani: a fresh account, amount < 10 000): a
    successful deposit keeps every clause of `valid_state` for the depositing account (reserved
    PnL covered by positive PnL) and leaves the bitmap, account count, cursors and free list
    untouched; every other account is unchanged (`deposit_frame`, scope P). No hypothesis
    beyond the clause itself. -/
theorem deposit_keeps_valid {M : Nat} {e e' : RiskEngine} {idx amount now : Nat}
    (h : deposit M e idx amount now = .ok e')
    (hr : (Local.acc e idx).reserved_pnl ≤ Local.posPart (Local.acc e idx).pnl) :
    (Local.acc e' idx).reserved_pnl ≤ Local.posPart (Local.acc e' idx).pnl ∧
      Structural e' = Structural e := by
  rw [← resOK_iff] at hr
  unfold deposit at h
  obtain ⟨e1, hs, h⟩ := bind_ok h
  have he1 := slot_frame hs
  subst he1
  dsimp only at h
  cases hU : Local.is_used M { e with current_slot := now } idx
  · rw [if_pos (by simp [hU])] at h
    obtain ⟨u, hu, -⟩ := bind_ok h
    cases hu
  · rw [if_neg (by simp [hU])] at h
    obtain ⟨u2, -, h⟩ := bind_ok h
    obtain ⟨e6, hsw, h⟩ := bind_ok h
    have he' : e' = Local.pay_fee_debt_from_capital e6 idx := (Except.ok.inj h).symm
    subst he'
    have key : ∀ X : RiskEngine, settle_warmup_to_capital M X idx = .ok e6 →
        ResOK (Local.acc X idx) → Structural X = Structural e →
        ResOK (Local.acc (Local.pay_fee_debt_from_capital e6 idx) idx) ∧
          Structural (Local.pay_fee_debt_from_capital e6 idx) = Structural e := by
      intro X hX hR hS
      refine ⟨rp_pay_fee_debt _ _ ?_, ?_⟩
      · rw [resOK_iff]; exact settle_warmup_keeps_reserved hX ((resOK_iff _).1 hR)
      · rw [st_pay_fee_debt, settle_warmup_structural hX, hS]
    rw [← resOK_iff]
    refine key _ hsw ?_ rfl
    rw [rp_set_capital]
    apply resOK_setAcc
    have hk := depositFeeCore_keeps e.params.maintenance_fee_per_slot
      (Local.acc { e with current_slot := now } idx) amount now
    unfold ResOK at hr ⊢
    rw [hk.1, hk.2]
    exact hr

end ColadaEngine.Percolator.Kani.Part1P2d
