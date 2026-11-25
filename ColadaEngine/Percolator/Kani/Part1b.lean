/-
  Kani harnesses 1–49 (part b): warmup vesting over the `Warmup.lean` model.
-/
import ColadaEngine.Percolator.Kani.Part1a
import ColadaEngine.Percolator.Warmup

namespace ColadaEngine.Percolator.Kani.Part1
open ColadaEngine.Percolator
set_option autoImplicit false

/-! ## Harnesses 3, 4, 5, 13, 14: `withdrawable_pnl` (`colada.rs:2328`) -/

theorem mul_u128_mono_right (s : Nat) {x y : Nat} (h : x ≤ y) : mul_u128 s x ≤ mul_u128 s y := by
  unfold mul_u128 u128_sat_mul
  apply satU128_mono
  exact_mod_cast Nat.mul_le_mul_left s h

theorem warmupCap_mono (e1 e2 : RiskEngine) (avail slope : Nat) {t1 t2 : Nat}
    (hp : e1.params.warmup_period_slots = e2.params.warmup_period_slots) (ht : t1 ≤ t2) :
    min avail (KeeperLocal.warmup_cap_for e1 avail slope t1) ≤ min avail (KeeperLocal.warmup_cap_for e2 avail slope t2) := by
  have hm := mul_u128_mono_right slope ht
  unfold KeeperLocal.warmup_cap_for
  rw [hp]
  dsimp only
  split
  · simp
  · split <;> split <;> omega

/-- Vested profit never decreases as the clock advances (same account, same warmup period):
    a user can never lose access to profit that had already vested.
    `hp`: the warmup period is a market parameter that no clock step changes. -/
theorem i5_warmup_monotonicity (e1 e2 : RiskEngine) (a : Account)
    (hp : e1.params.warmup_period_slots = e2.params.warmup_period_slots)
    (ht : e1.current_slot ≤ e2.current_slot) :
    withdrawable_pnl e1 a ≤ withdrawable_pnl e2 a := by
  unfold withdrawable_pnl
  apply warmupCap_mono e1 e2 _ _ hp
  unfold u64_sat_sub
  apply satU64_mono
  omega

/-- Vested profit never exceeds the unreserved positive PnL: no account can withdraw profit it
    does not have, nor profit reserved for a pending withdrawal. `hp`: `Account.WF`. -/
theorem i5_warmup_bounded_by_pnl (e : RiskEngine) (a : Account) (hp : InI 128 a.pnl) :
    (withdrawable_pnl e a : Int) ≤ max 0 (a.pnl - a.reserved_pnl) := by
  have hle : withdrawable_pnl e a ≤ sub_u128 (clamp_pos_i128 a.pnl) a.reserved_pnl := by
    unfold withdrawable_pnl; exact Nat.min_le_left _ _
  have hs : (sub_u128 (clamp_pos_i128 a.pnl) a.reserved_pnl : Int)
      = max 0 ((clamp_pos_i128 a.pnl : Int) - a.reserved_pnl) := by
    unfold sub_u128 u128_sat_sub satU clamp_pos_i128 InI at *
    simp only [Nat.add_one_sub_one] at hp
    generalize hN : (2 : Nat) ^ 128 = N
    have h127 : ((2 : Int) ^ 127) * 2 = (N : Int) := by rw [← hN]; norm_cast
    split <;> (try split) <;> (try split) <;> omega
  have hc : (clamp_pos_i128 a.pnl : Int) = max 0 a.pnl := by
    unfold clamp_pos_i128; split <;> omega
  omega

/-- Zero or negative PnL vests nothing, whatever the clock or slope: a losing account can never
    withdraw profit. -/
theorem withdrawable_zero_of_nonpos (e : RiskEngine) (a : Account) (h : a.pnl ≤ 0) :
    withdrawable_pnl e a = 0 := by
  unfold withdrawable_pnl clamp_pos_i128
  have : ¬ a.pnl > 0 := by omega
  simp only [this, if_false]
  unfold KeeperLocal.warmup_cap_for
  have : sub_u128 0 a.reserved_pnl = 0 := by
    unfold sub_u128 u128_sat_sub satU; split <;> (try split) <;> first | rfl | omega
  simp [this]

/-! ## Harnesses 21 and 27: `update_warmup_slope` (`colada.rs:2354`) -/

theorem wacct_setAcct_ne (e : RiskEngine) {idx j : Nat} (a : Account) (h : j ≠ idx) :
    KeeperLocal.acct (KeeperLocal.setAcct e idx a) j = KeeperLocal.acct e j := by
  unfold KeeperLocal.acct KeeperLocal.setAcct
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne (Ne.symm h)]

theorem wacct_setAcct_self (e : RiskEngine) {idx : Nat} (a : Account) (h : idx < e.accounts.size) :
    KeeperLocal.acct (KeeperLocal.setAcct e idx a) idx = a := by
  unfold KeeperLocal.acct KeeperLocal.setAcct
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt h]

theorem update_warmup_slope_eq {M : Nat} {e e' : RiskEngine} {idx : Nat}
    (h : update_warmup_slope M e idx = .ok e') :
    e' = KeeperLocal.setAcct e idx { KeeperLocal.acct e idx with
      warmup_slope_per_step :=
        if e.params.warmup_period_slots > 0 then
          sub_u128 (clamp_pos_i128 (KeeperLocal.acct e idx).pnl) (KeeperLocal.acct e idx).reserved_pnl
            / e.params.warmup_period_slots
        else sub_u128 (clamp_pos_i128 (KeeperLocal.acct e idx).pnl) (KeeperLocal.acct e idx).reserved_pnl,
      warmup_started_at_slot := e.current_slot } := by
  unfold update_warmup_slope at h
  split at h
  · cases h
  · exact (Except.ok.inj h).symm

theorem sub_u128_clamp (a : Account) (hp : InI 128 a.pnl) :
    (sub_u128 (clamp_pos_i128 a.pnl) a.reserved_pnl : Int) = max 0 (a.pnl - a.reserved_pnl) := by
  unfold sub_u128 u128_sat_sub satU clamp_pos_i128 InI at *
  simp only [Nat.add_one_sub_one] at hp
  generalize hN : (2 : Nat) ^ 128 = N
  have h127 : ((2 : Int) ^ 127) * 2 = (N : Int) := by rw [← hN]; norm_cast
  split <;> (try split) <;> (try split) <;> omega

/-- The vesting slope set by `update_warmup_slope` is `floor(max(0, pnl − reserved) / period)`
    for every PnL and period (Kani: only PnL < 10 000, period 100, reserved 0). In money terms:
    vesting at this slope for a whole period releases at most the unreserved profit, and leaves
    less than one period's worth of units for the end-of-period release; the clock restarts now.
    `hidx`: the slot is inside the slab (`is_used` already implies `idx < MAX_ACCOUNTS`, and
    `RiskEngine.WF` gives `accounts.size = MAX_ACCOUNTS`). `hp`: `Account.WF`. -/
theorem warmup_slope_floor {M : Nat} {e e' : RiskEngine} {idx : Nat}
    (h : update_warmup_slope M e idx = .ok e') (hidx : idx < e.accounts.size)
    (hp : InI 128 (KeeperLocal.acct e idx).pnl) (hper : 0 < e.params.warmup_period_slots) :
    let a := KeeperLocal.acct e idx
    let s := (KeeperLocal.acct e' idx).warmup_slope_per_step
    let T := e.params.warmup_period_slots
    (s : Int) = max 0 (a.pnl - a.reserved_pnl) / T ∧
      (s * T : Int) ≤ max 0 (a.pnl - a.reserved_pnl) ∧
      max 0 (a.pnl - a.reserved_pnl) < ((s + 1) * T : Int) ∧
      (KeeperLocal.acct e' idx).warmup_started_at_slot = e.current_slot := by
  intro a s T
  have he := update_warmup_slope_eq h
  have hs : s = sub_u128 (clamp_pos_i128 a.pnl) a.reserved_pnl / T := by
    simp only [s, he, wacct_setAcct_self _ _ hidx, if_pos hper]; rfl
  have hst : (KeeperLocal.acct e' idx).warmup_started_at_slot = e.current_slot := by
    rw [he, wacct_setAcct_self _ _ hidx]
  have hv := sub_u128_clamp a hp
  generalize sub_u128 (clamp_pos_i128 a.pnl) a.reserved_pnl = v at hs hv
  rw [← hv, hs]
  refine ⟨by norm_cast, ?_, ?_, hst⟩
  · have := Nat.div_mul_le_self v T; exact_mod_cast this
  · have := Nat.lt_div_mul_add (a := v) hper
    have : v < (v / T + 1) * T := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact_mod_cast this

/-- `update_warmup_slope` writes only the slope and start slot of account `idx`: every other
    account, the vault, insurance, `c_tot`, `pnl_pos_tot` and every other engine field are
    untouched, and account `idx` keeps its capital, PnL and position. No one else's money moves. -/
theorem update_warmup_slope_frame {M : Nat} {e e' : RiskEngine} {idx : Nat}
    (h : update_warmup_slope M e idx = .ok e') :
    e' = { e with accounts := e'.accounts } ∧
      (∀ j, j ≠ idx → KeeperLocal.acct e' j = KeeperLocal.acct e j) ∧
      (KeeperLocal.acct e' idx).capital = (KeeperLocal.acct e idx).capital ∧
      (KeeperLocal.acct e' idx).pnl = (KeeperLocal.acct e idx).pnl ∧
      (KeeperLocal.acct e' idx).position_size = (KeeperLocal.acct e idx).position_size := by
  have he := update_warmup_slope_eq h
  refine ⟨by rw [he]; rfl, fun j hj => by rw [he, wacct_setAcct_ne _ _ hj], ?_⟩
  by_cases hidx : idx < e.accounts.size
  · rw [he, wacct_setAcct_self _ _ hidx]; exact ⟨rfl, rfl, rfl⟩
  · have : KeeperLocal.setAcct e idx { KeeperLocal.acct e idx with
        warmup_slope_per_step := if e.params.warmup_period_slots > 0 then
          sub_u128 (clamp_pos_i128 (KeeperLocal.acct e idx).pnl) (KeeperLocal.acct e idx).reserved_pnl /
            e.params.warmup_period_slots
          else sub_u128 (clamp_pos_i128 (KeeperLocal.acct e idx).pnl) (KeeperLocal.acct e idx).reserved_pnl,
        warmup_started_at_slot := e.current_slot } = e := by
      unfold KeeperLocal.setAcct; simp [Array.setIfInBounds, hidx]
    rw [he, this]; exact ⟨rfl, rfl, rfl⟩

/-! ## Harness 11 `pnl_withdrawal_requires_warmup` (first half) -/

/-- Nothing vests before a single slot has passed since the warmup (re)started, whatever the
    profit and the slope, as long as the market has a warmup period: profit cannot be withdrawn
    in the slot it appears. `hper`: the warmup period is non-zero (a zero period means "no warmup"
    by design, and then everything vests at once). -/
theorem nothing_vests_at_start (e : RiskEngine) (a : Account)
    (hper : 0 < e.params.warmup_period_slots) (ht : e.current_slot ≤ a.warmup_started_at_slot) :
    withdrawable_pnl e a = 0 := by
  unfold withdrawable_pnl KeeperLocal.warmup_cap_for
  have h0 : u64_sat_sub e.current_slot a.warmup_started_at_slot = 0 := by
    unfold u64_sat_sub satU; split <;> (try split) <;> omega
  rw [h0]
  dsimp only
  split
  · simp
  · rename_i hne
    have hm : mul_u128 a.warmup_slope_per_step 0 = 0 := by
      unfold mul_u128 u128_sat_mul satU; simp
    rw [if_neg (by omega), hm]
    simp

end ColadaEngine.Percolator.Kani.Part1
