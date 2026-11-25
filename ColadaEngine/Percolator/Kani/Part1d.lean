/-
  Kani harnesses 1–49 (part d): loss settlement, funding and warmup frames over the `Utilities`/`Trading` model.
-/
import ColadaEngine.Percolator.Kani.Part1c

namespace ColadaEngine.Percolator.Kani.Part1
open ColadaEngine.Percolator
set_option autoImplicit false

/-! ## Harnesses 33, 35, 36, 41: a loss is settled into capital at once -/

theorem size_setAcc (e : RiskEngine) (i : Nat) (a : Account) :
    (Local.setAcc e i a).accounts.size = e.accounts.size := by
  simp [Local.setAcc]

theorem acc_setAcc_self (e : RiskEngine) {i : Nat} (a : Account) (h : i < e.accounts.size) :
    Local.acc (Local.setAcc e i a) i = a := by
  simp [Local.acc, Local.setAcc, Array.getElem?_setIfInBounds_self_of_lt h]

theorem acc_set_capital (e : RiskEngine) {i : Nat} (c : Nat) (h : i < e.accounts.size) :
    Local.acc (Local.set_capital e i c) i = { Local.acc e i with capital := c } ∧
      (Local.set_capital e i c).accounts.size = e.accounts.size := by
  unfold Local.set_capital Local.modAcc
  exact ⟨acc_setAcc_self _ _ h, size_setAcc _ _ _⟩

theorem acc_set_pnl (e : RiskEngine) {i : Nat} (p : Int) (h : i < e.accounts.size) :
    Local.acc (Local.set_pnl e i p) i = { Local.acc e i with pnl := p } ∧
      (Local.set_pnl e i p).accounts.size = e.accounts.size := by
  unfold Local.set_pnl Local.modAcc
  exact ⟨acc_setAcc_self _ _ h, size_setAcc _ _ _⟩

theorem u128_as_i128_le {x : Nat} (hx : x < 2 ^ 128) : u128_as_i128 x ≤ x := by
  unfold u128_as_i128 wrapI wrapU
  generalize hN : (2 : Nat) ^ 128 = N at hx
  have h1 : ((x : Int) % (N : Int)) = x := Int.emod_eq_of_lt (by omega) (by omega)
  simp only [h1, Int.toNat_natCast]
  split <;> omega

theorem satI_nonpos {x : Int} (h : x ≤ 0) : satI 128 x ≤ 0 := by
  unfold satI
  generalize hK : (2 : Int) ^ (128 - 1) = K
  have : 0 < K := by rw [← hK]; decide
  split
  · omega
  · split <;> omega

/-- The loss half of settlement (`colada.rs:3462–3478`): an account with a loss leaves with PnL
    exactly 0 and capital reduced by `min(loss, capital)`; the uncovered rest is written off.
    `hi`: the slot is in the slab; `hp`/`hc`: `Account.WF`. -/
theorem settleLoss_neg (e : RiskEngine) (i : Nat) (hi : i < e.accounts.size)
    (hp : InI 128 (Local.acc e i).pnl) (hneg : (Local.acc e i).pnl < 0) :
    let a := Local.acc e i
    let a' := Local.acc (settleLossCore e i) i
    a'.pnl = 0 ∧ (a'.capital : Int) = a.capital - min (-a.pnl) a.capital ∧
      (settleLossCore e i).accounts.size = e.accounts.size ∧
      a' = { a with pnl := 0, capital := a'.capital } := by
  intro a a'
  have hneed := neg_i128_to_u128_of_neg hp hneg
  unfold a' settleLossCore
  simp only [hneg, if_true]
  generalize hpay : min (neg_i128_to_u128 (Local.acc e i).pnl) (Local.acc e i).capital = pay
  have hpay' : (pay : Int) = min (-a.pnl) a.capital := by
    rw [← hpay]; simp only [a]; omega
  -- after the payment
  have step : ∃ e1, lossPayStep e i = e1 ∧
      e1.accounts.size = e.accounts.size ∧ (Local.acc e1 i).pnl ≤ 0 ∧
      (Local.acc e1 i).capital = a.capital - pay ∧
      Local.acc e1 i = { a with pnl := (Local.acc e1 i).pnl, capital := (Local.acc e1 i).capital } := by
    by_cases hp0 : pay > 0
    · refine ⟨Local.set_pnl (Local.set_capital e i ((Local.acc e i).capital - pay)) i
        (i128_sat_add (Local.acc e i).pnl (u128_as_i128 pay)), ?_, ?_⟩
      · unfold lossPayStep; dsimp only; rw [hpay, if_pos hp0]
      obtain ⟨c1, s1⟩ := acc_set_capital e ((Local.acc e i).capital - pay) hi
      obtain ⟨c2, s2⟩ := acc_set_pnl (Local.set_capital e i ((Local.acc e i).capital - pay))
        (i128_sat_add (Local.acc e i).pnl (u128_as_i128 pay)) (s1 ▸ hi)
      rw [c2, c1, s2, s1]
      refine ⟨rfl, ?_, rfl, rfl⟩
      unfold i128_sat_add
      apply satI_nonpos
      have hp128 : pay < 2 ^ 128 := by
        have : (pay : Int) ≤ 2 ^ 127 := by
          unfold InI at hp; simp only [Nat.add_one_sub_one] at hp; simp only [a] at hpay'; omega
        have h2 : (2 : Int) ^ 127 < 2 ^ 128 := by decide
        omega
      have h1 := u128_as_i128_le hp128
      simp only [a] at hpay'
      omega
    · refine ⟨e, by unfold lossPayStep; dsimp only; rw [hpay, if_neg hp0], rfl, by omega, by simp only [a]; omega, rfl⟩
  obtain ⟨e1, he1, hs1, hpn, hcap, hrest⟩ := step
  rw [he1]
  by_cases hl : (Local.acc e1 i).pnl < 0
  · simp only [hl, if_true]
    obtain ⟨c3, s3⟩ := acc_set_pnl e1 0 (hs1 ▸ hi)
    rw [c3, s3]
    refine ⟨rfl, ?_, hs1, ?_⟩
    · simp only [hcap]; omega
    · rw [hrest]
  · simp only [hl, if_false]
    have h0 : (Local.acc e1 i).pnl = 0 := by omega
    refine ⟨h0, ?_, hs1, ?_⟩
    · rw [hcap]; omega
    · rw [hrest, h0]

theorem warmupConvert_zero (e : RiskEngine) (i : Nat) (h : (Local.acc e i).pnl = 0) :
    warmupConvertCore e i = e := by
  unfold warmupConvertCore
  simp only [h, gt_iff_lt, Int.lt_irrefl, if_false]

/-- Harnesses 33 `fast_neg_pnl_settles_into_capital_independent_of_warm_cap`, 35
    `fast_neg_pnl_after_settle_implies_zero_capital`, 36
    `neg_pnl_settlement_does_not_depend_on_elapsed_or_slope` and 41
    `neg_pnl_is_realized_immediately_by_settle`, for every capital, loss, slot, slope and
    reserved amount: settling an account that carries a loss takes `min(loss, capital)` out of its
    capital at once and leaves its PnL at exactly 0 (the part capital cannot cover is written
    off). Nothing else in the account changes, and the result mentions neither the warmup slope,
    nor the start slot, nor the clock: a loss is never deferred by the warmup schedule.
    `hi`: the slot is in the slab (`is_used` gives `i < MAX_ACCOUNTS = accounts.size` under
    `RiskEngine.WF`); `hp`: `Account.WF` (the PnL is an `i128`). -/
theorem neg_pnl_settles_immediately {M i : Nat} {e e' : RiskEngine}
    (h : settle_warmup_to_capital M e i = .ok e') (hi : i < e.accounts.size)
    (hp : InI 128 (Local.acc e i).pnl) (hneg : (Local.acc e i).pnl < 0) :
    let a := Local.acc e i
    (Local.acc e' i).pnl = 0 ∧
      ((Local.acc e' i).capital : Int) = a.capital - min (-a.pnl) a.capital ∧
      Local.acc e' i = { a with pnl := 0, capital := (Local.acc e' i).capital } := by
  intro a
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  · obtain ⟨h1, h2, -, h4⟩ := settleLoss_neg e i hi hp hneg
    rw [warmupConvert_zero _ _ h1] at h
    cases h
    exact ⟨h1, h2, h4⟩
/-! ## Harnesses 16, 20, 22, 26: funding and warmup settlement frames -/

theorem acc_modAcc_keep {β : Type} (e : RiskEngine) (i : Nat) (f : Account → Account)
    (g : Account → β) (hg : ∀ a, g (f a) = g a) :
    g (Local.acc (Local.modAcc e i f) i) = g (Local.acc e i) := by
  unfold Local.modAcc
  by_cases hi : i < e.accounts.size
  · rw [acc_setAcc_self _ _ hi, hg]
  · unfold Local.acc Local.setAcc
    simp [Array.setIfInBounds, hi]

theorem fundingPay_shape {e e2 : RiskEngine} {i : Nat} {df : Int}
    (h : Local.fundingPayStep e i df = .ok e2) :
    (e2 = e ∨ ∃ np, e2 = Local.set_pnl e i np) ∧ ((Local.acc e i).position_size = 0 → e2 = e) := by
  unfold Local.fundingPayStep at h
  split at h
  · rename_i hc
    obtain ⟨raw, -, h⟩ := bind_ok h
    have fin : ∀ p : Int, (do
        let new_pnl ← Local.okOr (i128_checked_sub (Local.acc e i).pnl p) RiskError.Overflow
        pure (Local.set_pnl e i new_pnl) : Result RiskEngine) = .ok e2 →
        ∃ np, e2 = Local.set_pnl e i np := by
      intro p hp
      obtain ⟨np, -, hp⟩ := bind_ok hp
      exact ⟨np, (pure_ok hp).symm⟩
    refine ⟨Or.inr ?_, fun h0 => absurd h0 hc.2⟩
    dsimp only at h
    split at h
    · obtain ⟨r, -, h⟩ := bind_ok h
      obtain ⟨p, -, h⟩ := bind_ok h
      exact fin p h
    · obtain ⟨p, -, h⟩ := bind_ok h
      exact fin p h
  · have := (pure_ok h).symm
    exact ⟨Or.inl this, fun _ => this⟩

/-- What `touch_account` (funding settlement, `colada.rs:2479–2523`) can change: only the PnL and
    funding snapshot of account `i`. -/
theorem touch_account_keeps {M i : Nat} {e e' : RiskEngine} (h : Local.touch_account M e i = .ok e') :
    e'.vault = e.vault ∧ e'.insurance_fund = e.insurance_fund ∧ e'.c_tot = e.c_tot ∧
      (Local.acc e' i).capital = (Local.acc e i).capital ∧
      (Local.acc e' i).position_size = (Local.acc e i).position_size ∧
      ((Local.acc e i).position_size = 0 → (Local.acc e' i).pnl = (Local.acc e i).pnl) ∧
      ∀ j, j ≠ i → Local.acc e' j = Local.acc e j := by
  have F := fr_touch h
  unfold Local.touch_account at h
  split at h
  · cases h
  · unfold Local.settle_account_funding at h
    obtain ⟨df, -, h⟩ := bind_ok h
    obtain ⟨e2, h2, h⟩ := bind_ok h
    have he' := (pure_ok h).symm
    obtain ⟨hs, h0⟩ := fundingPay_shape h2
    have keep : ∀ {β : Type} (g : Account → β), (∀ a : Account, g { a with pnl := a.pnl } = g a) →
        (∀ a : Account, ∀ x : Int, g { a with funding_index := x } = g a) →
        (∀ a : Account, ∀ x : Int, g { a with pnl := x } = g a) →
        g (Local.acc e' i) = g (Local.acc e i) := by
      intro β g _ hf hp
      rw [he', acc_modAcc_keep _ _ _ g (by intro a; exact hf a _)]
      rcases hs with rfl | ⟨np, rfl⟩
      · rfl
      · unfold Local.set_pnl
        exact acc_modAcc_keep _ _ _ g (by intro a; exact hp a _)
    have vv : e'.vault = e.vault ∧ e'.insurance_fund = e.insurance_fund ∧ e'.c_tot = e.c_tot := by
      rw [he']; rcases hs with rfl | ⟨np, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨vv.1, vv.2.1, vv.2.2, keep Account.capital (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl),
      keep Account.position_size (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl), fun hz => ?_, F.2⟩
    rw [he', h0 hz]
    exact acc_modAcc_keep _ _ _ Account.pnl (by intro _; rfl)

/-- Harness 16 `funding_p2_never_touches_principal`, for every position, funding index and
    capital: settling funding never changes the account's capital (funding moves PnL only). -/
theorem funding_never_touches_principal {M i : Nat} {e e' : RiskEngine}
    (h : Local.touch_account M e i = .ok e') :
    (Local.acc e' i).capital = (Local.acc e i).capital :=
  (touch_account_keeps h).2.2.2.1

/-- Harness 20 `funding_zero_position_no_change`, for every PnL and funding index: a flat account
    neither pays nor receives funding. -/
theorem funding_zero_position_no_change {M i : Nat} {e e' : RiskEngine}
    (h : Local.touch_account M e i = .ok e') (h0 : (Local.acc e i).position_size = 0) :
    (Local.acc e' i).pnl = (Local.acc e i).pnl :=
  (touch_account_keeps h).2.2.2.2.2.1 h0

/-- Harness 22 `fast_frame_touch_account_only_mutates_one_account`, for every position and
    funding index: settling one account's funding leaves every other account, the vault, the
    insurance fund, `c_tot`, and the account's own capital and position unchanged. -/
theorem touch_account_frame {M i : Nat} {e e' : RiskEngine}
    (h : Local.touch_account M e i = .ok e') :
    (∀ j, j ≠ i → Local.acc e' j = Local.acc e j) ∧ e'.vault = e.vault ∧
      e'.insurance_fund = e.insurance_fund ∧
      (Local.acc e' i).capital = (Local.acc e i).capital ∧
      (Local.acc e' i).position_size = (Local.acc e i).position_size := by
  obtain ⟨a1, a2, -, a4, a5, -, a7⟩ := touch_account_keeps h
  exact ⟨a7, a1, a2, a4, a5⟩

/-- Harness 26 `fast_frame_settle_warmup_only_mutates_one_account_and_warmup_globals`, for every
    capital, PnL, slope and slot: settling one account's warmup leaves every other account (its
    capital and PnL included) and the vault unchanged. -/
theorem settle_warmup_frame {M i : Nat} {e e' : RiskEngine}
    (h : settle_warmup_to_capital M e i = .ok e') :
    (∀ j, j ≠ i → Local.acc e' j = Local.acc e j) ∧ e'.vault = e.vault :=
  ⟨(fr_settle_warmup h).2, (fr_settle_warmup h).1⟩
end ColadaEngine.Percolator.Kani.Part1
