/-
  Kani harnesses 42 `proof_fee_credits_never_inflate_from_settle` (`kani.rs:2215`) and 43
  `proof_settle_maintenance_deducts_correctly` (`kani.rs:2246`), final form over the `Fees` model
  (`settle_maintenance_fee`, `colada.rs:1190`). The fee-size hypothesis of lane P2
  (`fee_per_slot · elapsed < 2^127`) is replaced by a bound on the parameter alone
  (`maintenance_fee_per_slot < 2^63`, which the harnesses' `fee_per_slot = 1` meets), and the
  harnesses' `unwrap()`/`is_ok()` and `last_fee_slot == now` assertions are stated.
-/
import ColadaEngine.Percolator.Kani.Part1P2

namespace ColadaEngine.Percolator.Kani.FinalFA1
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani.Part1P2
set_option autoImplicit false

/-- `u64::saturating_sub` always fits a `u64`: the elapsed slot count is below `2^64`. -/
theorem u64_sat_sub_lt (a b : Nat) : u64_sat_sub a b < 2 ^ 64 := by
  unfold u64_sat_sub satU
  split
  · exact Nat.two_pow_pos 64
  · split
    · have : 0 < 2 ^ 64 := Nat.two_pow_pos 64; omega
    · rename_i h1 h2; omega

/-- A per-slot fee below `2^63` times any elapsed slot count (a `u64`, `colada.rs:1201`) stays
    below `2^127`, so `due as i128` (`colada.rs:1218`) is the fee itself. -/
theorem due_lt (fee now s : Nat) (hfee : fee < 2 ^ 63) : fee * u64_sat_sub now s < 2 ^ 127 := by
  have hd := u64_sat_sub_lt now s
  calc fee * u64_sat_sub now s ≤ fee * 2 ^ 64 := Nat.mul_le_mul_left _ (Nat.le_of_lt hd)
    _ < 2 ^ 63 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_right hfee (Nat.two_pow_pos 64)
    _ = 2 ^ 127 := by rw [← Nat.pow_add]

/-- The charge (`colada.rs:1212–1240`) stamps the account's fee clock with `now`
    (`colada.rs:1213`) and never touches its position. `h`: the slot is inside the slab. -/
theorem charge_keeps (e : RiskEngine) (idx now dt : Nat) (h : idx < e.accounts.size) :
    (acct (charge_maintenance_fee e idx now dt).1 idx).last_fee_slot = now ∧
    (acct (charge_maintenance_fee e idx now dt).1 idx).position_size = (acct e idx).position_size := by
  unfold charge_maintenance_fee
  dsimp only
  simp only [acct_setAcct_same, setAcct_size, h]
  split
  · simp only [set_capital, acct, setAcct, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds_self_of_lt, Array.size_setIfInBounds, h, Option.getD_some]
    exact ⟨trivial, trivial⟩
  · simp only [acct, setAcct, Array.getD_eq_getD_getElem?,
      Array.getElem?_setIfInBounds_self_of_lt, Array.size_setIfInBounds, h, Option.getD_some]
    exact ⟨trivial, trivial⟩

/-- On a used slot whose account holds no position (the margin check of `colada.rs:1243` is
    skipped), settling the maintenance fee never fails: it returns the charge, or nothing when no
    slot elapsed. `hM`: `RiskEngine.WF` (slab of `MAX_ACCOUNTS` slots). -/
theorem settle_flat_ok {M : Nat} {is_above_mm : RiskEngine → Account → Nat → Bool}
    (e : RiskEngine) (idx now price : Nat) (hM : e.accounts.size = M) (hidx : idx < M)
    (hused : is_used M e idx = true) (hflat : (acct e idx).position_size = 0) :
    settle_maintenance_fee M is_above_mm e idx now price =
      .ok (if u64_sat_sub now (acct e idx).last_fee_slot = 0 then (e, 0)
        else charge_maintenance_fee e idx now (u64_sat_sub now (acct e idx).last_fee_slot)) := by
  have hsz : idx < e.accounts.size := by omega
  have hk := (charge_keeps e idx now (u64_sat_sub now (acct e idx).last_fee_slot) hsz).2
  unfold settle_maintenance_fee
  rw [if_neg (by simp [hused]; omega)]
  dsimp only
  split
  · rfl
  · generalize hc : charge_maintenance_fee e idx now _ = res at hk
    obtain ⟨e1, p1⟩ := res
    dsimp only at hk ⊢
    rw [if_neg (by rw [hk, hflat]; simp)]

/-- Harness 42, every engine, every `MAX_ACCOUNTS`, every slot: settling the maintenance fee of
    a flat account with no fee debt succeeds (the harness's `unwrap()`) and never raises its fee
    credits — a fee settlement can only charge, never hand out credit.
    Hypotheses: `hM`, `hc` from `RiskEngine.WF` (slab size, credits an `i128`); `hidx`, `hused`
    the harness's freshly added account; `hflat`, `hc0` its state (no position, credits 0 after
    the deposit at slot 0); `hfee`: `maintenance_fee_per_slot < 2^63` (the harness uses 1). -/
theorem fee_credits_never_inflate_flat {M : Nat} {is_above_mm : RiskEngine → Account → Nat → Bool}
    (e : RiskEngine) (idx now price : Nat) (hM : e.accounts.size = M)
    (hc : InI 128 (acct e idx).fee_credits) (hidx : idx < M) (hused : is_used M e idx = true)
    (hflat : (acct e idx).position_size = 0) (hc0 : 0 ≤ (acct e idx).fee_credits)
    (hfee : e.params.maintenance_fee_per_slot < 2 ^ 63) :
    ∃ e' paid, settle_maintenance_fee M is_above_mm e idx now price = .ok (e', paid) ∧
      (acct e' idx).fee_credits ≤ (acct e idx).fee_credits := by
  have hs := settle_flat_ok (is_above_mm := is_above_mm) e idx now price hM hidx hused hflat
  generalize hr : (if u64_sat_sub now (acct e idx).last_fee_slot = 0 then (e, 0)
        else charge_maintenance_fee e idx now (u64_sat_sub now (acct e idx).last_fee_slot)) = r at hs
  obtain ⟨e', paid⟩ := r
  refine ⟨e', paid, hs, ?_⟩
  have := fee_credits_never_inflate hM hc (due_lt _ now _ hfee) hs
  omega

/-- Harness 43, every engine, every `MAX_ACCOUNTS`, every slot: when a flat account with zero fee
    credits settles `dt > 0` slots and its capital covers `fee · dt`, the settlement succeeds,
    returns exactly `fee · dt`, moves exactly that amount from the account's capital into the
    insurance fund, leaves the credits at 0 and stamps the fee clock with `now`. Nobody pays more
    or less than the accrued fee.
    Hypotheses: `hM`, `hcap` from `RiskEngine.WF` (slab size, capital a `u128`); `hins` from
    conservation (insurance + capital ≤ vault, a `u128`); `hidx`, `hused`, `hflat`, `hc0` the
    harness's account (used, no position, credits 0); `hdt` some slot elapsed (the harness: 10 000);
    `hcov` the capital covers the fee (harness: 20 000 ≥ 10 000); `hfee`:
    `maintenance_fee_per_slot < 2^63` (the harness uses 1). -/
theorem settle_maintenance_deducts_flat {M : Nat} {is_above_mm : RiskEngine → Account → Nat → Bool}
    (e : RiskEngine) (idx now price : Nat) (hM : e.accounts.size = M)
    (hcap : InU 128 (acct e idx).capital)
    (hins : e.insurance_fund.balance + (acct e idx).capital ≤ U128_MAX)
    (hidx : idx < M) (hused : is_used M e idx = true)
    (hflat : (acct e idx).position_size = 0) (hc0 : (acct e idx).fee_credits = 0)
    (hdt : u64_sat_sub now (acct e idx).last_fee_slot ≠ 0)
    (hcov : e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot
      ≤ (acct e idx).capital)
    (hfee : e.params.maintenance_fee_per_slot < 2 ^ 63) :
    ∃ e', settle_maintenance_fee M is_above_mm e idx now price =
        .ok (e', e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot) ∧
      (acct e' idx).last_fee_slot = now ∧
      (acct e' idx).capital + e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot
        = (acct e idx).capital ∧
      e'.insurance_fund.balance = e.insurance_fund.balance +
        e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot ∧
      (acct e' idx).fee_credits = 0 := by
  have hs := settle_flat_ok (is_above_mm := is_above_mm) e idx now price hM hidx hused hflat
  rw [if_neg hdt] at hs
  have hsz : idx < e.accounts.size := by omega
  have hlf := (charge_keeps e idx now (u64_sat_sub now (acct e idx).last_fee_slot) hsz).1
  generalize hr : charge_maintenance_fee e idx now (u64_sat_sub now (acct e idx).last_fee_slot) = r
    at hs hlf
  obtain ⟨e', paid⟩ := r
  have hdue := due_lt _ now (acct e idx).last_fee_slot hfee
  have hc : InI 128 (acct e idx).fee_credits := by
    rw [hc0]; simp only [InI, Nat.reduceSub]; omega
  have hns : -(2 ^ 127 : Int) < (acct e idx).fee_credits -
      ((e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot : Nat) : Int) := by
    rw [hc0]; omega
  obtain ⟨hp, hcr, hk, hi⟩ := settle_maintenance_deducts_exactly hM hc hcap hins hdt hdue hns hs
  rw [hc0] at hp hcr
  have hpaid : paid = e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot := by
    rw [hp]; omega
  subst hpaid
  exact ⟨e', hs, hlf, hk, hi, by rw [hcr]; omega⟩

end ColadaEngine.Percolator.Kani.FinalFA1
