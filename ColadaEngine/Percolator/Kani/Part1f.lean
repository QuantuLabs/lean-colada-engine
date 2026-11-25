/-
  Kani harnesses 1–49 (part f): PnL is never negative after settlement or withdrawal, and a loss
  cannot be bypassed by withdrawing, over the
  `Utilities`/`Trading`/`Vault` model.
-/
import ColadaEngine.Percolator.Kani.Part1d

namespace ColadaEngine.Percolator.Kani.Part1
open ColadaEngine.Percolator
set_option autoImplicit false

/-! ## Harness 37: no loss survives a successful withdrawal -/

theorem acc_out (e : RiskEngine) {i : Nat} (h : ¬ i < e.accounts.size) :
    Local.acc e i = empty_account := by
  unfold Local.acc; simp [h]

theorem pnl_nonneg_modAcc (e : RiskEngine) (i : Nat) (f : Account → Account)
    (hf : ∀ a, (f a).pnl = a.pnl) (h : 0 ≤ (Local.acc e i).pnl) :
    0 ≤ (Local.acc (Local.modAcc e i f) i).pnl := by
  rw [acc_modAcc_keep e i f Account.pnl hf]; exact h

theorem pnl_nonneg_set_pnl (e : RiskEngine) (i : Nat) (p : Int) (hp : 0 ≤ p) :
    0 ≤ (Local.acc (Local.set_pnl e i p) i).pnl := by
  by_cases hi : i < e.accounts.size
  · rw [(acc_set_pnl e p hi).1]; exact hp
  · have hs : (Local.set_pnl e i p).accounts.size = e.accounts.size := by
      unfold Local.set_pnl Local.modAcc; exact size_setAcc _ _ _
    rw [acc_out _ (by rw [hs]; exact hi)]
    decide

theorem pnl_nonneg_set_capital (e : RiskEngine) (i c : Nat) (h : 0 ≤ (Local.acc e i).pnl) :
    0 ≤ (Local.acc (Local.set_capital e i c) i).pnl := by
  unfold Local.set_capital
  exact pnl_nonneg_modAcc _ i _ (by intro _; rfl) h

theorem pnl_nonneg_pay_fee_debt (e : RiskEngine) (i : Nat) (h : 0 ≤ (Local.acc e i).pnl) :
    0 ≤ (Local.acc (Local.pay_fee_debt_from_capital e i) i).pnl := by
  unfold Local.pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · apply pnl_nonneg_modAcc _ i _ (by intro _; rfl)
      exact pnl_nonneg_set_capital e i _ h
    · exact h
  · exact h

theorem settleLoss_pnl_nonneg (e : RiskEngine) (i : Nat) :
    0 ≤ (Local.acc (settleLossCore e i) i).pnl := by
  unfold settleLossCore
  split
  · dsimp only
    split
    · exact pnl_nonneg_set_pnl _ _ _ (by decide)
    · omega
  · omega

theorem u128_sat_sub_lt (a b : Nat) : u128_sat_sub a b < 2 ^ 128 := by
  have := satU128_le_max ((a : Int) - b)
  unfold u128_sat_sub; unfold U128_MAX at this
  omega

theorem warmupConvert_pnl_nonneg (e : RiskEngine) (i : Nat) (h : 0 ≤ (Local.acc e i).pnl) :
    0 ≤ (Local.acc (warmupConvertCore e i) i).pnl := by
  unfold warmupConvertCore
  dsimp only
  split
  · rename_i hpos
    apply pnl_nonneg_modAcc _ i _ (by intro _; rfl)
    apply pnl_nonneg_modAcc _ i _ (by intro _; rfl)
    split
    · apply pnl_nonneg_pay_fee_debt
      apply pnl_nonneg_set_capital
      apply pnl_nonneg_set_pnl
      generalize hx : min (u128_sat_sub (Local.acc e i).pnl.toNat (Local.acc e i).reserved_pnl) _ = x
      have hxa : x ≤ u128_sat_sub (Local.acc e i).pnl.toNat (Local.acc e i).reserved_pnl := by
        rw [← hx]; exact Nat.min_le_left _ _
      have hlt := u128_sat_sub_lt (Local.acc e i).pnl.toNat (Local.acc e i).reserved_pnl
      have hsub : u128_sat_sub (Local.acc e i).pnl.toNat (Local.acc e i).reserved_pnl ≤
          (Local.acc e i).pnl.toNat := by
        unfold u128_sat_sub satU; split <;> (try split) <;> omega
      have := u128_as_i128_le (x := x) (by omega)
      omega
    · exact h
  · exact h



theorem settle_warmup_pnl_nonneg {M i : Nat} {e e' : RiskEngine}
    (h : settle_warmup_to_capital M e i = .ok e') : 0 ≤ (Local.acc e' i).pnl := by
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  · cases h; exact warmupConvert_pnl_nonneg _ _ (settleLoss_pnl_nonneg e i)

/-- After a successful full settlement (`touch_account_full`, `colada.rs:2604`) the account's PnL
    is never negative: every loss has been charged to capital or written off. No hypothesis. -/
theorem touch_full_pnl_nonneg {M i now p : Nat} {e e' : RiskEngine}
    (h : Local.touch_account_full M e i now p = .ok e') : 0 ≤ (Local.acc e' i).pnl := by
  unfold Local.touch_account_full at h
  obtain ⟨e1, -, h⟩ := bind_ok h
  obtain ⟨e2, -, h⟩ := bind_ok h
  obtain ⟨e3, -, h⟩ := bind_ok h
  obtain ⟨e4, -, h⟩ := bind_ok h
  obtain ⟨⟨e5, paid⟩, -, h⟩ := bind_ok h
  try dsimp only at h
  obtain ⟨e6, h6, h⟩ := bind_ok h
  try dsimp only at h
  have hx := tail_shape h
  rw [← hx]
  exact pnl_nonneg_pay_fee_debt _ _ (settle_warmup_pnl_nonneg h6)

/-- Harness 37 `withdraw_calls_settle_enforces_pnl_or_zero_capital_post`, for every capital, loss,
    amount, slot and oracle price: after a successful withdrawal the account's PnL is never
    negative, so no account can take capital out while still carrying an unpaid loss (Kani's
    `pnl ≥ 0 ∨ capital = 0` holds through its first disjunct). Covers the `Ok` path; on `Err`
    the transaction is rolled back. No hypothesis. -/
theorem withdraw_leaves_no_loss {M : Nat} {e e' : RiskEngine} {idx amount now p : Nat}
    (h : withdraw M e idx amount now p = .ok e') : 0 ≤ (Local.acc e' idx).pnl := by
  unfold withdraw at h
  obtain ⟨e1, h1, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := jp_if h
  obtain ⟨u, -, h⟩ := bind_ok h
  obtain ⟨u, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := jp_if h
  obtain ⟨e2, h2, h⟩ := bind_ok h
  obtain ⟨-, he', -, -⟩ := withdrawCommit_ok h
  subst he'
  exact pnl_nonneg_set_capital _ _ _ (touch_full_pnl_nonneg h2)
/-! ## Harness 34: a flat account cannot withdraw the capital that covers its loss -/

/-- Account `i` keeps its PnL and position and does not gain capital from `e` to `e'`. -/
def Mono (i : Nat) (e e' : RiskEngine) : Prop :=
  (Local.acc e' i).pnl = (Local.acc e i).pnl ∧
    (Local.acc e' i).position_size = (Local.acc e i).position_size ∧
    (Local.acc e' i).capital ≤ (Local.acc e i).capital

theorem Mono.trans {i : Nat} {a b c : RiskEngine} (h1 : Mono i a b) (h2 : Mono i b c) : Mono i a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, Nat.le_trans h2.2.2 h1.2.2⟩

theorem Mono.rfl' {i : Nat} {e : RiskEngine} : Mono i e e := ⟨rfl, rfl, Nat.le_refl _⟩

theorem mono_modAcc (e : RiskEngine) (i : Nat) (f : Account → Account)
    (h1 : ∀ a, (f a).pnl = a.pnl) (h2 : ∀ a, (f a).position_size = a.position_size)
    (h3 : ∀ a, (f a).capital = a.capital) : Mono i e (Local.modAcc e i f) :=
  ⟨acc_modAcc_keep e i f _ h1, acc_modAcc_keep e i f _ h2,
    Nat.le_of_eq (acc_modAcc_keep e i f _ h3)⟩

theorem u128_sat_sub_le' (a b : Nat) : u128_sat_sub a b ≤ a := by
  unfold u128_sat_sub satU; split <;> (try split) <;> omega

theorem mono_set_capital (e : RiskEngine) (i c : Nat) (hc : c ≤ (Local.acc e i).capital) :
    Mono i e (Local.set_capital e i c) := by
  by_cases hi : i < e.accounts.size
  · rw [Mono, (acc_set_capital e c hi).1]; exact ⟨rfl, rfl, hc⟩
  · have hs := (show (Local.set_capital e i c).accounts.size = e.accounts.size by
      unfold Local.set_capital Local.modAcc; exact size_setAcc _ _ _)
    rw [Mono, acc_out _ hi, acc_out _ (by rw [hs]; exact hi)]
    exact ⟨rfl, rfl, Nat.le_refl _⟩

theorem mono_credit (e : RiskEngine) (i p : Nat) : Mono i e (Local.creditInsurance e p) := Mono.rfl'

theorem mono_pay_fee_debt (e : RiskEngine) (i : Nat) : Mono i e (Local.pay_fee_debt_from_capital e i) := by
  unfold Local.pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · exact (mono_set_capital _ _ _ (u128_sat_sub_le' _ _)).trans
        ((mono_credit _ i _).trans (mono_modAcc _ _ _ (by intro _; rfl) (by intro _; rfl) (by intro _; rfl)))
    · exact Mono.rfl'
  · exact Mono.rfl'

theorem mono_feeCharge (e : RiskEngine) (i now dt : Nat) :
    Mono i e (Local.maintenanceFeeCharge e i now dt).1 := by
  unfold Local.maintenanceFeeCharge
  dsimp only
  split
  · exact (mono_modAcc _ _ _ (by intro _; rfl) (by intro _; rfl) (by intro _; rfl)).trans
      ((mono_set_capital _ _ _ (u128_sat_sub_le' _ _)).trans
        ((mono_credit _ i _).trans (mono_modAcc _ _ _ (by intro _; rfl) (by intro _; rfl) (by intro _; rfl))))
  · exact mono_modAcc _ _ _ (by intro _; rfl) (by intro _; rfl) (by intro _; rfl)

theorem mono_maint {M i now p : Nat} {e e' : RiskEngine} {paid : Nat}
    (h : Local.settle_maintenance_fee M e i now p = .ok (e', paid)) : Mono i e e' := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h; exact Mono.rfl'
    · split at h
      · cases h
      · rw [show e' = _ from (congrArg Prod.fst (Except.ok.inj h)).symm]
        exact mono_feeCharge _ _ _ _

theorem mono_restart {M i : Nat} {g : Bool} {e e' : RiskEngine}
    (h : Local.restartWarmupIf M e i g = .ok e') : Mono i e e' := by
  unfold Local.restartWarmupIf at h
  split at h
  · unfold Local.update_warmup_slope at h
    split at h
    · cases h
    · rw [← Except.ok.inj h]
      exact mono_modAcc _ _ _ (by intro _; rfl) (by intro _; rfl) (by intro _; rfl)
  · cases h; exact Mono.rfl'

theorem mono_mark_flat {M i p : Nat} {e e' : RiskEngine}
    (h : Local.settle_mark_to_oracle M e i p = .ok e') (h0 : (Local.acc e i).position_size = 0) :
    Mono i e e' := by
  unfold Local.settle_mark_to_oracle at h
  split at h
  · cases h
  · cases h; exact mono_modAcc _ _ _ (by intro _; rfl) (by intro _; rfl) (by intro _; rfl)

theorem mono_touch_flat {M i : Nat} {e e' : RiskEngine}
    (h : Local.touch_account M e i = .ok e') (h0 : (Local.acc e i).position_size = 0) :
    Mono i e e' := by
  obtain ⟨-, -, -, hc, hpos, hp, -⟩ := touch_account_keeps h
  exact ⟨hp h0, hpos, Nat.le_of_eq hc⟩

theorem in_bounds_of_neg {e : RiskEngine} {i : Nat} (h : (Local.acc e i).pnl < 0) :
    i < e.accounts.size := by
  by_cases hi : i < e.accounts.size
  · exact hi
  · rw [acc_out _ hi] at h; exact absurd h (by decide)

/-- Full settlement of a FLAT account that carries a loss `L` leaves it at most
    `capital − min(L, capital)`: the loss is always paid out of capital first (fees can only take
    more). `hpos`: the account has no position (the harness's own setting; with a position, the
    mark-to-market can add profit). `hp`: `Account.WF`. -/
theorem touch_full_flat_loss {M i now p : Nat} {e e' : RiskEngine}
    (h : Local.touch_account_full M e i now p = .ok e')
    (hpos : (Local.acc e i).position_size = 0) (hp : InI 128 (Local.acc e i).pnl)
    (hneg : (Local.acc e i).pnl < 0) :
    ((Local.acc e' i).capital : Int) ≤
      (Local.acc e i).capital - min (-(Local.acc e i).pnl) (Local.acc e i).capital := by
  unfold Local.touch_account_full at h
  obtain ⟨e1, h1, h⟩ := bind_ok h
  have m1 : Mono i e e1 := by rw [slot_frame h1]; exact ⟨rfl, rfl, Nat.le_refl _⟩
  obtain ⟨e2, h2, h⟩ := bind_ok h
  have m2 := m1.trans (mono_touch_flat h2 (m1.2.1.trans hpos))
  obtain ⟨e3, h3, h⟩ := bind_ok h
  have m3 := m2.trans (mono_mark_flat h3 (m2.2.1.trans hpos))
  obtain ⟨e4, h4, h⟩ := bind_ok h
  have m4 := m3.trans (mono_restart h4)
  obtain ⟨⟨e5, paid⟩, h5, h⟩ := bind_ok h
  have m5 := m4.trans (mono_maint h5)
  try dsimp only at h
  obtain ⟨e6, h6, h⟩ := bind_ok h
  try dsimp only at h
  have hx := tail_shape h
  rw [← hx]
  have hn5 : (Local.acc e5 i).pnl < 0 := by rw [m5.1]; exact hneg
  have hp5 : InI 128 (Local.acc e5 i).pnl := by rw [m5.1]; exact hp
  obtain ⟨-, hc6, -⟩ := neg_pnl_settles_immediately h6 (in_bounds_of_neg hn5) hp5 hn5
  have m7 := mono_pay_fee_debt e6 i
  rw [m5.1] at hc6
  have := m5.2.2
  have := m7.2.2
  omega

/-- Harness 34 `fast_withdraw_cannot_bypass_losses_when_position_zero`, for every capital, loss,
    amount, slot and oracle price: a flat account carrying a loss `L` can never withdraw more
    than `capital − min(L, capital)`, so the capital that covers the loss can never leave
    (Kani: withdrawing the whole capital fails). `hpos`: the account is flat (the harness's
    setting); `hp`: `Account.WF`. -/
theorem withdraw_cannot_bypass_loss {M : Nat} {e e' : RiskEngine} {idx amount now p : Nat}
    (h : withdraw M e idx amount now p = .ok e')
    (hpos : (Local.acc e idx).position_size = 0) (hp : InI 128 (Local.acc e idx).pnl)
    (hneg : (Local.acc e idx).pnl < 0) :
    (amount : Int) ≤ (Local.acc e idx).capital -
      min (-(Local.acc e idx).pnl) (Local.acc e idx).capital := by
  obtain ⟨e2, h2, hle, -, -⟩ := withdraw_frame h
  have := touch_full_flat_loss (e := { e with current_slot := now }) h2 hpos hp hneg
  have h' : ((amount : Nat) : Int) ≤ ((Local.acc e2 idx).capital : Int) := by exact_mod_cast hle
  exact Int.le_trans h' this
/-! ## Harness 40: no withdrawal into an under-margined position -/

theorem jp_if2' {β : Type} {c : Prop} [Decidable c] {d : Prop} [Decidable d] {err : RiskError}
    {jp : Unit → Result β} {r : β}
    (h : (if c then (if d then (throw err >>= jp) else jp ()) else jp ()) = .ok r) :
    (c → ¬d) ∧ jp () = .ok r := by
  split at h
  · rename_i hc
    obtain ⟨hd, h⟩ := jp_if h
    exact ⟨fun _ => hd, h⟩
  · rename_i hc
    exact ⟨fun h' => absurd h' hc, h⟩

/-- Harness 40 `withdraw_im_check_blocks_when_equity_after_withdraw_below_im` (one concrete
    vector in Kani), for every engine, amount and price: a successful withdrawal that leaves a
    position open (a) passed the initial-margin check, i.e. the post-withdrawal mark-to-market
    equity was at least `notional · initial_margin_bps / 10 000`, and (b) leaves the account
    strictly above maintenance margin at the oracle price. No one can withdraw into an
    under-margined position. No hypothesis. -/
theorem withdraw_keeps_margin {M : Nat} {e e' : RiskEngine} {idx amount now p : Nat}
    (h : withdraw M e idx amount now p = .ok e') :
    ∃ e2, Local.touch_account_full M { e with current_slot := now } idx now p = .ok e2 ∧
      ((Local.acc e2 idx).position_size ≠ 0 →
        mul_u128 (notionalAt (Local.acc e2 idx).position_size p) e2.params.initial_margin_bps / 10000
          ≤ withdrawEquityAfter e2 (sub_u128 (Local.acc e2 idx).capital amount) (Local.acc e2 idx).pnl
              (Local.acc e2 idx).position_size (Local.acc e2 idx).entry_price
              (Local.acc e2 idx).fee_credits p) ∧
      ((Local.acc e' idx).position_size ≠ 0 →
        is_above_maintenance_margin_mtm e' (Local.acc e' idx) p = true) := by
  unfold withdraw at h
  obtain ⟨e1, h1, h⟩ := bind_ok h
  have he1 := slot_frame h1
  subst he1
  obtain ⟨-, h⟩ := jp_if h
  obtain ⟨u, -, h⟩ := bind_ok h
  obtain ⟨u, -, h⟩ := bind_ok h
  obtain ⟨-, h⟩ := jp_if h
  obtain ⟨e2, h2, h⟩ := bind_ok h
  obtain ⟨-, -, him, hmm⟩ := withdrawCommit_ok h
  exact ⟨e2, h2, him, hmm⟩
end ColadaEngine.Percolator.Kani.Part1
