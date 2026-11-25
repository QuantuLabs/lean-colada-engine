/-
  Kani harnesses 1–49 of `percolator/tests/kani.rs` (part P2): harnesses 42 and 43 (the
  maintenance fee) in their positive form, over the `Accounts`/`Fees` model
  (`Percolator/Fees.lean`, `settle_maintenance_fee` and `charge_maintenance_fee`).
-/
import ColadaEngine.Percolator.Proofs.Accounts

namespace ColadaEngine.Percolator.Kani.Part1P2
open ColadaEngine.Percolator
set_option autoImplicit false

/-! ## Width helpers (the `2^127`/`2^128` literals are named before any arithmetic) -/

theorem satI128_eq (x : Int) : satI 128 x =
    if x < -((2 : Int) ^ 127) then -((2 : Int) ^ 127) else if x > (2 : Int) ^ 127 - 1 then (2 : Int) ^ 127 - 1 else x := rfl

theorem satI128_ge (x : Int) : -((2 : Int) ^ 127) ≤ satI 128 x := by
  have hH : (0 : Int) < 2 ^ 127 := Int.pow_pos (by decide)
  rw [satI128_eq]; generalize (2 : Int) ^ 127 = H at *
  split <;> (try split) <;> omega

theorem satI128_le_of_le {x y : Int} (h : x ≤ y) (hy : -(2 ^ 127 : Int) ≤ y) :
    satI 128 x ≤ y := by
  rw [satI128_eq]; generalize (2 : Int) ^ 127 = H at *
  split
  · exact hy
  · split <;> omega

theorem satI128_of_in {x : Int} (h1 : -(2 ^ 127 : Int) ≤ x) (h2 : x < 2 ^ 127) : satI 128 x = x := by
  rw [satI128_eq]; generalize (2 : Int) ^ 127 = H at *
  split <;> (try split) <;> omega

theorem wrapI128_eq (x : Int) : wrapI 128 x =
    if (x % ((2 ^ 128 : Nat) : Int)).toNat < 2 ^ 127 then ((x % ((2 ^ 128 : Nat) : Int)).toNat : Int)
    else ((x % ((2 ^ 128 : Nat) : Int)).toNat : Int) - ((2 ^ 128 : Nat) : Int) := rfl

theorem u128_as_i128_small {x : Nat} (h : x < 2 ^ 127) : u128_as_i128 x = x := by
  unfold u128_as_i128; rw [wrapI128_eq]
  have hN : (2 : Nat) ^ 128 = 2 * 2 ^ 127 := by rw [Nat.pow_succ']
  rw [hN]
  generalize (2 : Nat) ^ 127 = H at *
  have hmod : ((x : Int) % ((2 * H : Nat) : Int)) = x := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod, if_pos (by simpa using h)]; simp

theorem u128_as_i128_le {x : Nat} (h : x < 2 ^ 128) : u128_as_i128 x ≤ x := by
  unfold u128_as_i128; rw [wrapI128_eq]
  generalize (2 : Nat) ^ 128 = N at *
  generalize (2 : Nat) ^ 127 = H at *
  have hmod : ((x : Int) % (N : Int)) = x := Int.emod_eq_of_lt (by omega) (by omega)
  rw [hmod]; split <;> simp <;> omega

theorem neg_i128_to_u128_of_neg {r : Int} (hlo : -(2 ^ 127 : Int) ≤ r) (hr : r < 0) :
    (neg_i128_to_u128 r : Int) = -r := by
  unfold neg_i128_to_u128 I128_MIN I128_MAX i128_as_u128 wrapU
  have hN : (2 : Nat) ^ 128 = 2 * 2 ^ 127 := by rw [Nat.pow_succ']
  rw [hN]
  have hc : ((2 : Nat) ^ 127 : Int) = (2 : Int) ^ 127 := by push_cast
  rw [← hc] at hlo ⊢
  generalize (2 : Nat) ^ 127 = H at *
  split
  · omega
  · have hmod : (-r) % ((2 * H : Nat) : Int) = -r := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; omega

theorem credits_core (c : Int) (d cap : Nat) (hc : -(2 ^ 127 : Int) ≤ c) (hd : d < 2 ^ 127) :
    (if i128_sat_sub c (u128_as_i128 d) < 0 then
      i128_sat_add (i128_sat_sub c (u128_as_i128 d))
        (u128_as_i128 (min (neg_i128_to_u128 (i128_sat_sub c (u128_as_i128 d))) cap))
     else i128_sat_sub c (u128_as_i128 d)) ≤ max c 0 := by
  rw [u128_as_i128_small hd]
  unfold i128_sat_sub i128_sat_add
  have hlo := satI128_ge (c - d)
  generalize hr : satI 128 (c - d) = r at *
  split
  · rename_i hneg
    have hown := neg_i128_to_u128_of_neg hlo hneg
    have hp1 : min (neg_i128_to_u128 r) cap ≤ neg_i128_to_u128 r := Nat.min_le_left _ _
    have hp2 : min (neg_i128_to_u128 r) cap < 2 ^ 128 := by
      have : (neg_i128_to_u128 r : Int) < 2 ^ 128 := by
        rw [hown]; have : (2 : Int) ^ 128 = 2 * 2 ^ 127 := by rw [Int.pow_succ']
        omega
      omega
    have hp3 := u128_as_i128_le hp2
    have : satI 128 (r + u128_as_i128 (min (neg_i128_to_u128 r) cap)) ≤ 0 :=
      satI128_le_of_le (by omega) (by omega)
    omega
  · have : r ≤ c := by rw [← hr]; exact satI128_le_of_le (by omega) hc
    omega

theorem satU128_nat_small {x : Nat} (h : x < 2 ^ 127) : satU 128 (x : Int) = x := by
  unfold satU
  have hN : (2 : Nat) ^ 128 = 2 * 2 ^ 127 := by rw [Nat.pow_succ']
  rw [hN]
  generalize (2 : Nat) ^ 127 = H at *
  rw [if_neg (by omega), if_neg (by omega)]
  simp

theorem u128_sat_mul_small {a b : Nat} (h : a * b < 2 ^ 127) : u128_sat_mul a b = a * b := by
  unfold u128_sat_mul
  have := satU128_nat_small h
  push_cast at this
  exact this

/-! ## The charge, read at the charged account -/

/-- `charge_maintenance_fee` (`colada.rs:1205–1240`) at the charged account: the payment, the
    new fee credits, the new capital and the new insurance balance, as functions of the old
    account. `h`: the slot is inside the slab (`RiskEngine.WF` gives `accounts.size = M`, and
    every caller has checked `idx < M`). -/
theorem charge_acct (e : RiskEngine) (idx now dt : Nat) (h : idx < e.accounts.size) :
    let r := i128_sat_sub (acct e idx).fee_credits
      (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt))
    let pay := if r < 0 then min (neg_i128_to_u128 r) (acct e idx).capital else 0
    (charge_maintenance_fee e idx now dt).2 = pay ∧
    (acct (charge_maintenance_fee e idx now dt).1 idx).fee_credits =
      (if r < 0 then i128_sat_add r (u128_as_i128 pay) else r) ∧
    (acct (charge_maintenance_fee e idx now dt).1 idx).capital =
      (if r < 0 then u128_sat_sub (acct e idx).capital pay else (acct e idx).capital) ∧
    (charge_maintenance_fee e idx now dt).1.insurance_fund.balance =
      (if r < 0 then u128_sat_add e.insurance_fund.balance pay else e.insurance_fund.balance) := by
  intro r pay
  unfold charge_maintenance_fee
  dsimp only
  simp only [acct_setAcct_same, setAcct_size, h]
  by_cases hr : r < 0
  · have hr' := hr
    simp only [r] at hr'
    simp only [pay, r, if_pos hr]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [set_capital, acct, setAcct, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_self_of_lt, Array.size_setIfInBounds, h, Option.getD_some]
  · have hr' := hr
    simp only [r] at hr'
    simp only [pay, r, if_neg hr]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [acct, setAcct, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_self_of_lt, Array.size_setIfInBounds, h, Option.getD_some]

/-! ## Harness 42 `proof_fee_credits_never_inflate_from_settle` (`kani.rs:2215`), positive form -/

theorem settle_ok_charge {M : Nat} {is_above_mm : RiskEngine → Account → Nat → Bool}
    {e e' : RiskEngine} {idx now price paid : Nat}
    (h : settle_maintenance_fee M is_above_mm e idx now price = .ok (e', paid)) :
    idx < M ∧ ((u64_sat_sub now (acct e idx).last_fee_slot = 0 ∧ e' = e ∧ paid = 0) ∨
      (u64_sat_sub now (acct e idx).last_fee_slot ≠ 0 ∧
        charge_maintenance_fee e idx now (u64_sat_sub now (acct e idx).last_fee_slot) = (e', paid))) := by
  unfold settle_maintenance_fee at h
  split at h
  · cases h
  · rename_i hM
    refine ⟨by omega, ?_⟩
    dsimp only at h
    split at h
    · rename_i h0; cases h; exact .inl ⟨h0, rfl, rfl⟩
    · rename_i h0
      right; refine ⟨h0, ?_⟩
      revert h
      generalize charge_maintenance_fee e idx now _ = res
      obtain ⟨e1, p1⟩ := res
      dsimp only
      split
      · intro h; cases h
      · intro h; cases h; rfl

/-- A maintenance-fee settlement can only pay down fee debt, never create fee credit: after a
    successful `settle_maintenance_fee`, the account's fee credits are at most the larger of
    their old value and zero. (Kani's "credits never increase" is false as written when the
    account already owes fees: settlement then pays the debt from capital and the credits rise
    towards 0; that move is money-neutral, capital goes to insurance one for one.)
    Hypotheses: `hM`, `hc` are part of `RiskEngine.WF` (`accounts.size = M`, every account's
    `fee_credits` is an `i128`). `hdue`: the fee accrued since the last settlement is below
    `2^127`, so that the `due as i128` cast at `colada.rs:1218` is exact. This is kept as an
    explicit precondition on the fee parameters and is not derived here from `sanitize_params`
    (`colada.rs:657`). -/
theorem fee_credits_never_inflate {M : Nat} {is_above_mm : RiskEngine → Account → Nat → Bool}
    {e e' : RiskEngine} {idx now price paid : Nat}
    (hM : e.accounts.size = M) (hc : InI 128 (acct e idx).fee_credits)
    (hdue : e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot < 2 ^ 127)
    (h : settle_maintenance_fee M is_above_mm e idx now price = .ok (e', paid)) :
    (acct e' idx).fee_credits ≤ max (acct e idx).fee_credits 0 := by
  obtain ⟨hidx, hcase⟩ := settle_ok_charge h
  rcases hcase with ⟨_, rfl, _⟩ | ⟨_, hch⟩
  · omega
  · have hsz : idx < e.accounts.size := by omega
    obtain ⟨_, hcr, _, _⟩ := charge_acct e idx now (u64_sat_sub now (acct e idx).last_fee_slot) hsz
    rw [hch] at hcr
    rw [show (acct (e', paid).1 idx).fee_credits = (acct e' idx).fee_credits from rfl] at hcr
    rw [hcr]
    have hmul : u128_sat_mul e.params.maintenance_fee_per_slot (u64_sat_sub now (acct e idx).last_fee_slot)
        = e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot :=
      u128_sat_mul_small hdue
    rw [hmul]
    simp only [InI, Nat.reduceSub] at hc
    have hc1 : -(2 ^ 127 : Int) ≤ (acct e idx).fee_credits := hc.1
    have hcore := credits_core (acct e idx).fee_credits _ (acct e idx).capital hc1 hdue
    generalize (acct e idx).fee_credits = c at *
    generalize e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot = d at *
    generalize (acct e idx).capital = cap at *
    by_cases hr : i128_sat_sub c (u128_as_i128 d) < 0
    · rw [if_pos hr] at hcore ⊢; rw [if_pos hr]; exact hcore
    · rw [if_neg hr] at hcore ⊢; exact hcore

/-! ## Harness 43 `proof_settle_maintenance_deducts_correctly` (`kani.rs:2246`), every value -/

theorem deduct_core (c : Int) (d cap : Nat) (hc2 : c < 2 ^ 127) (hd : d < 2 ^ 127)
    (hns : -(2 ^ 127 : Int) < c - d) :
    (if i128_sat_sub c (u128_as_i128 d) < 0 then
      min (neg_i128_to_u128 (i128_sat_sub c (u128_as_i128 d))) cap else 0) =
      min ((d : Int) - c).toNat cap ∧
    (if i128_sat_sub c (u128_as_i128 d) < 0 then
      i128_sat_add (i128_sat_sub c (u128_as_i128 d))
        (u128_as_i128 (if i128_sat_sub c (u128_as_i128 d) < 0 then
          min (neg_i128_to_u128 (i128_sat_sub c (u128_as_i128 d))) cap else 0))
     else i128_sat_sub c (u128_as_i128 d)) =
      c - d + ((min ((d : Int) - c).toNat cap : Nat) : Int) := by
  rw [u128_as_i128_small hd]
  unfold i128_sat_sub i128_sat_add
  have hd' : (d : Int) < 2 ^ 127 := by exact_mod_cast hd
  rw [satI128_of_in (by omega) (by omega)]
  by_cases hr : c - d < 0
  · rw [if_pos hr, if_pos hr]
    have hown := neg_i128_to_u128_of_neg (by omega) hr
    have hpay : min (neg_i128_to_u128 (c - d)) cap = min ((d : Int) - c).toNat cap := by
      congr 1; omega
    rw [hpay]
    have hle : min ((d : Int) - c).toNat cap ≤ ((d : Int) - c).toNat := Nat.min_le_left _ _
    have hsm : min ((d : Int) - c).toNat cap < 2 ^ 127 := by
      have : ((min ((d : Int) - c).toNat cap : Nat) : Int) < 2 ^ 127 := by omega
      exact_mod_cast this
    refine ⟨rfl, ?_⟩
    rw [u128_as_i128_small hsm, satI128_of_in (by omega) (by omega)]
  · rw [if_neg hr, if_neg hr]
    have : ((d : Int) - c).toNat = 0 := by omega
    rw [this]; simp

/-- With the harness's parameters for every value: one maintenance-fee settlement charges
    exactly `due = fee_per_slot · elapsed`; fee credits absorb what they can, the rest is taken
    from capital (at most all of it) and lands in the insurance fund one for one. The account
    ends with credits `c − due + paid`, capital `capital − paid`, insurance `insurance + paid`,
    where `paid = min(max(due − c, 0), capital)`: no money is created or lost, and the debt is
    reduced by exactly what was paid.
    Hypotheses: `hM`, `hc`, `hcap` are part of `RiskEngine.WF`. `hins`: insurance + this
    account's capital fit in a `u128` (conservation `c_tot + insurance ≤ vault ≤ u128::MAX` and
    `capital ≤ c_tot` give it). `hdt`: at least one slot elapsed (with `dt = 0` the Rust returns
    before charging, `colada.rs:1202`). `hdue` and `hns`: the charge and the new credit balance
    fit an `i128`, so that the casts at `colada.rs:1218` and `colada.rs:1236` are exact; kept as
    explicit preconditions, not derived here from `sanitize_params`. -/
theorem settle_maintenance_deducts_exactly {M : Nat}
    {is_above_mm : RiskEngine → Account → Nat → Bool}
    {e e' : RiskEngine} {idx now price paid : Nat}
    (hM : e.accounts.size = M) (hc : InI 128 (acct e idx).fee_credits)
    (hcap : InU 128 (acct e idx).capital)
    (hins : e.insurance_fund.balance + (acct e idx).capital ≤ U128_MAX)
    (hdt : u64_sat_sub now (acct e idx).last_fee_slot ≠ 0)
    (hdue : e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot < 2 ^ 127)
    (hns : -(2 ^ 127 : Int) < (acct e idx).fee_credits -
      ((e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot : Nat) : Int))
    (h : settle_maintenance_fee M is_above_mm e idx now price = .ok (e', paid)) :
    paid = min (((e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot : Nat)
      : Int) - (acct e idx).fee_credits).toNat (acct e idx).capital ∧
    (acct e' idx).fee_credits = (acct e idx).fee_credits -
      ((e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot : Nat) : Int)
      + paid ∧
    (acct e' idx).capital + paid = (acct e idx).capital ∧
    e'.insurance_fund.balance = e.insurance_fund.balance + paid := by
  obtain ⟨hidx, hcase⟩ := settle_ok_charge h
  rcases hcase with ⟨h0, _, _⟩ | ⟨_, hch⟩
  · exact absurd h0 hdt
  have hsz : idx < e.accounts.size := by omega
  obtain ⟨hp, hcr, hk, hi⟩ :=
    charge_acct e idx now (u64_sat_sub now (acct e idx).last_fee_slot) hsz
  rw [hch] at hp hcr hk hi
  rw [show (acct (e', paid).1 idx).fee_credits = (acct e' idx).fee_credits from rfl] at hcr
  rw [show (acct (e', paid).1 idx).capital = (acct e' idx).capital from rfl] at hk
  rw [show (e', paid).1.insurance_fund.balance = e'.insurance_fund.balance from rfl] at hi
  rw [show (e', paid).2 = paid from rfl] at hp
  rw [u128_sat_mul_small hdue] at hp hcr hk hi
  simp only [InI, Nat.reduceSub] at hc
  have hU : (acct e idx).capital ≤ U128_MAX := by
    unfold InU at hcap; unfold U128_MAX; generalize (2 : Nat) ^ 128 = N at *; omega
  have hcore := deduct_core (acct e idx).fee_credits _ (acct e idx).capital hc.2 hdue hns
  rw [hp, hcr, hk, hi]
  generalize e.insurance_fund.balance = ins at *
  generalize (acct e idx).fee_credits = c at *
  generalize e.params.maintenance_fee_per_slot * u64_sat_sub now (acct e idx).last_fee_slot = d at *
  generalize (acct e idx).capital = cap at *
  obtain ⟨hc1, hc2⟩ := hcore
  by_cases hr : i128_sat_sub c (u128_as_i128 d) < 0
  · simp only [if_pos hr] at hc1 hc2
    have hpl : min (neg_i128_to_u128 (i128_sat_sub c (u128_as_i128 d))) cap ≤ cap := Nat.min_le_right _ _
    simp only [if_pos hr]
    refine ⟨hc1, ?_, ?_, ?_⟩
    · rw [hc2, hc1]
    · rw [u128_sat_sub_eq hU]; omega
    · rw [u128_sat_add_eq (by omega)]
  · simp only [if_neg hr] at hc1 hc2
    simp only [if_neg hr]
    refine ⟨hc1, ?_, ?_, ?_⟩
    · rw [hc2, ← hc1]
    · simp
    · simp

end ColadaEngine.Percolator.Kani.Part1P2
