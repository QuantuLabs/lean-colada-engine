/-
  `percolator/tests/kani.rs` harnesses 56, 59 and 61 (maintenance fee charged by the crank,
  liquidation conservation, liquidation fee into insurance), for every state and every
  `MAX_ACCOUNTS`, about the keeper-crank and liquidation models (`Crank.lean`,
  `Liquidation.lean`, wt/h).
-/
import ColadaEngine.Percolator.Kani.Part2Q2b

namespace ColadaEngine.Percolator
open KeeperLocal

/-! ## Harness 59 `proof_lq2_liquidation_preserves_conservation` (kani.rs:2909) -/

/-- Harness 59 (and the conservation half of harness 60), for every state, every account,
    every slot and every oracle price: whatever `liquidate_at_oracle` does (no liquidation,
    partial close, the `Overflow` fallback to a full close from the partly written state, the
    follow-up full close, both liquidation fees, the maintenance fee of the touch, every `Err`
    and panic), the vault is unchanged and still covers all capital plus insurance
    (`c_tot + insurance ≤ vault`, the primary check of `check_conservation`, `colada.rs:3662`).
    A liquidation can neither create money nor let capital or insurance claim more than the
    vault holds.
    Preconditions, all implied by `check_conservation` holding before (which the harness
    asserts): conservation; the account's capital is part of `c_tot` and its positive PnL part
    of `pnl_pos_tot` (`c_tot = Σ capital`, `pnl_pos_tot = Σ max(pnl, 0)`). `idx < MAX_ACCOUNTS`:
    the harness's account comes from `add_user`. -/
theorem kani59_liquidation_conservation (M idx now o : Nat) (e : RiskEngine)
    (hwf : RiskEngine.WF M e) (hi : idx < M) (hc : Cons e)
    (hcap : (acct e idx).capital ≤ e.c_tot)
    (hppt : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot) :
    AllPost (liquidate_at_oracle M idx now o) e (fun e' => Cons e' ∧ e'.vault = e.vault) := by
  have hsz := WF_idx M e idx hwf hi
  have hs : Side idx e :=
    ⟨hc, hwf.1, hcap, hppt, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hsz, (acct_WF M e idx hwf hsz).2.2.2.1⟩
  exact AllPost_weaken _ _ _ _ (liquidate_side M idx now o e hs) (fun x hx => ⟨hx.1.1, hx.2⟩)

/-! ## Harness 61 `proof_lq4_liquidation_fee_paid_to_insurance` (kani.rs:3037) -/

/-- Helper: subtracting nothing from a `u128` is the identity. -/
theorem u128_sat_sub_zero (x : Nat) (h : x < 2 ^ 128) : u128_sat_sub x 0 = x := by
  have := sat_sub_eq x 0 h; omega

/-- Harness 61, for every state, closed size, oracle and fee parameters: the first liquidation
    fee charge of a liquidation (`colada.rs:2290`, nothing paid yet) moves EXACTLY
    `min(min(fee, liquidation_fee_cap), capital)` from the account's capital into insurance,
    where `fee = ceil(floor(closed × oracle / 10^6) × liquidation_fee_bps / 10^4)`: insurance
    receives the capped fee in full whenever the capital covers it, and never more than the
    account had. With `charge_liq_fee_cons` (the follow-up charge adds only what is still due,
    the total never exceeds the cap), this settles the harness's fee amount for every value.
    Preconditions: conservation, the vault is a `u128`, the account's capital is part of
    `c_tot`, `idx` is a slot (as in `kani59_liquidation_conservation`); the fee formula does
    not overflow (`hf`: otherwise the Rust panics, `colada.rs:2007`). -/
theorem kani61_fee_to_insurance (idx t o raw r : Nat) (e e' : RiskEngine) (hc : Cons e)
    (hv : e.vault < 2 ^ 128) (hcap : (acct e idx).capital ≤ e.c_tot) (hi : idx < e.accounts.size)
    (hf : liquidation_fee_for_abs e t o = some raw)
    (h : (charge_liquidation_fee_delta idx t o 0).exec e = (.ok r, e')) :
    r = min (min raw e.params.liquidation_fee_cap) (acct e idx).capital ∧
    e'.insurance_fund.balance = e.insurance_fund.balance + r ∧
    (acct e' idx).capital = (acct e idx).capital - r ∧ e'.vault = e.vault := by
  have ⟨_, hv', _, hcp, hins, _⟩ := charge_liq_fee_cons idx t o 0 r e e' hc hv hcap hi h
  have hraw := liq_fee_lt e t o raw hf
  have hr : r = min (min raw e.params.liquidation_fee_cap) (acct e idx).capital := by
    rw [charge_fee_exec, hf] at h
    dsimp only at h
    rw [u128_sat_sub_zero _ (by omega)] at h
    split at h
    next h0 => cases h; omega
    next h0 =>
      split at h
      next h1 => cases h; omega
      next h1 =>
        injection h with h1 _
        injection h1 with h1
        rw [← h1]
        have hcl : (acct e idx).capital < 2 ^ 128 := by unfold Cons at hc; omega
        rw [sat_add_eq _ _ (by omega)]; omega
  refine ⟨hr, by omega, by omega, hv'⟩

/-- Helper: a `u128` value below `2^128` reduces to itself. -/
theorem wrapU128_small (x : Nat) (h : x < 2 ^ 128) : wrapU 128 (x : Int) = x := by
  unfold wrapU
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp

/-- Helper: `x as i128` for a `u128` below `2^127` is exact. -/
theorem u128_as_i128_small (x : Nat) (h : x < 2 ^ 127) : u128_as_i128 x = x := by
  unfold u128_as_i128 wrapI
  rw [wrapU128_small x (by omega)]
  simp only
  rw [if_pos (by omega)]

/-- Helper: a saturating `u128` product that fits is exact. -/
theorem u128_sat_mul_small (a b : Nat) (h : a * b < 2 ^ 128) : u128_sat_mul a b = a * b := by
  unfold u128_sat_mul satU
  rw [if_neg (by omega), if_neg (by omega)]
  omega

/-- Helper: `0.saturating_sub(x)` for `0 ≤ x < 2^127` is `-x`. -/
theorem i128_sat_sub_zero_small (x : Nat) (h : x < 2 ^ 127) : i128_sat_sub 0 (x : Int) = -(x : Int) := by
  unfold i128_sat_sub satI
  rw [if_neg (by omega), if_neg (by omega)]
  omega

/-- Helper: `(-x).saturating_add(x) = 0` for `0 ≤ x < 2^127`. -/
theorem i128_sat_add_neg_self (x : Nat) (h : x < 2 ^ 127) : i128_sat_add (-(x : Int)) (x : Int) = 0 := by
  unfold i128_sat_add satI
  rw [if_neg (by omega), if_neg (by omega)]
  omega

/-- Helper: the magnitude of `-x` for `0 < x < 2^127` is `x`. -/
theorem neg_i128_to_u128_small (x : Nat) (h : x < 2 ^ 127) : neg_i128_to_u128 (-(x : Int)) = x := by
  unfold neg_i128_to_u128 i128_as_u128
  rw [if_neg (by unfold I128_MIN; omega)]
  rw [Int.neg_neg, wrapU128_small x (by omega)]

/-! ## Harness 56 `proof_keeper_crank_charges_elapsed_slots_without_forgiveness` (kani.rs:2696) -/

attribute [local irreducible] OkPost garbage_collect_dust in
/-- Harness 56, no-forgiveness half, for every state, caller, slot, oracle and funding rate:
    a keeper crank that returns reports `slots_forgiven = 0`. No caller can have maintenance
    slots forgiven through the crank (`colada.rs:1745`: the library has no signer context, so it
    never grants forgiveness). -/
theorem kani56_crank_no_forgiveness (M caller_idx now_slot oracle_price : Nat) (funding_rate : Int)
    (allow_panic : Bool) :
    OkPost (keeper_crank M caller_idx now_slot oracle_price funding_rate allow_panic)
      (fun o => o.slots_forgiven = 0) := by
  simp only [keeper_crank]
  repeat' first
    | exact OkPost_pure _ _ rfl
    | (apply OkPost_bind; intro _)
    | split
    | (apply OkPost_ite)

/-- Harness 56, accounting half, for every state, slot, elapsed time and fee rate: the
    maintenance charge the crank applies to its caller (`colada.rs:1257`
    `settle_maintenance_fee_best_effort_for_crank`, common body `charge_maintenance`), on an
    account with no fee credits, advances `last_fee_slot` to `now`, returns as paid and moves
    EXACTLY `maintenance_fee_per_slot × dt` from capital into insurance, leaves the fee credits
    at 0 and the vault unchanged: nothing is forgiven and nothing is over-charged.
    Preconditions: `idx` is a slot; the account's fee credits are 0 (a fresh account, as in the
    harness); the due amount fits `i128` (`due < 2^127`; otherwise `due as i128` wraps, see
    `charge_maintenance_wrap_credits`) and is covered by the capital, a `u128`; insurance does
    not saturate (`u128`). -/
theorem kani56_charge_exact (e : RiskEngine) (idx now dt : Nat) (hi : idx < e.accounts.size)
    (hfc : (acct e idx).fee_credits = 0)
    (hdue : e.params.maintenance_fee_per_slot * dt < 2 ^ 127)
    (hcov : e.params.maintenance_fee_per_slot * dt ≤ (acct e idx).capital)
    (hcl : (acct e idx).capital < 2 ^ 128)
    (hins : e.insurance_fund.balance + e.params.maintenance_fee_per_slot * dt < 2 ^ 128) :
    let due := e.params.maintenance_fee_per_slot * dt
    let r := charge_maintenance e idx now dt
    r.2 = due ∧ (acct r.1 idx).last_fee_slot = now ∧
    r.1.insurance_fund.balance = e.insurance_fund.balance + due ∧
    (acct r.1 idx).capital = (acct e idx).capital - due ∧ (acct r.1 idx).fee_credits = 0 ∧
    r.1.vault = e.vault := by
  intro due r
  have hsat : u128_sat_mul e.params.maintenance_fee_per_slot dt = due :=
    u128_sat_mul_small _ _ (by omega)
  have hw : u128_as_i128 due = (due : Int) := u128_as_i128_small due hdue
  have hs1 : i128_sat_sub 0 (due : Int) = -(due : Int) := i128_sat_sub_zero_small due hdue
  have hn : neg_i128_to_u128 (-(due : Int)) = due := neg_i128_to_u128_small due hdue
  have ha : i128_sat_add (-(due : Int)) (due : Int) = 0 := i128_sat_add_neg_self due hdue
  have hac : ∀ (x : RiskEngine) (a : Account), x.accounts.size = e.accounts.size →
      acct (setAcct x idx a) idx = a := fun x a h => acct_setAcct_same _ _ _ (by rw [h]; exact hi)
  unfold r charge_maintenance
  dsimp only
  rw [hsat, hw]
  generalize he1 : setAcct e idx { acct e idx with last_fee_slot := now } = e1
  have a1 : acct e1 idx = { acct e idx with last_fee_slot := now } := by rw [← he1]; exact hac _ _ rfl
  have s1 : e1.accounts.size = e.accounts.size := by rw [← he1]; exact setAcct_size _ _ _
  have v1 : e1.vault = e.vault := by rw [← he1]; exact (setAcct_parts _ _ _).1
  have f1 : e1.insurance_fund = e.insurance_fund := by rw [← he1]; exact (setAcct_parts _ _ _).2.1
  generalize he2 : setAcct e1 idx { acct e1 idx with fee_credits := i128_sat_sub (acct e1 idx).fee_credits (due : Int) } = e2
  have a2 : acct e2 idx = { acct e1 idx with fee_credits := i128_sat_sub (acct e1 idx).fee_credits (due : Int) } := by
    rw [← he2]; exact hac _ _ s1
  have s2 : e2.accounts.size = e.accounts.size := by rw [← he2, setAcct_size]; exact s1
  have v2 : e2.vault = e.vault := by rw [← he2, (setAcct_parts _ _ _).1]; exact v1
  have f2 : e2.insurance_fund = e.insurance_fund := by rw [← he2, (setAcct_parts _ _ _).2.1]; exact f1
  have fc2 : (acct e2 idx).fee_credits = -(due : Int) := by
    rw [a2]; show i128_sat_sub (acct e1 idx).fee_credits (due : Int) = _
    rw [a1]; show i128_sat_sub (acct e idx).fee_credits (due : Int) = _
    rw [hfc, hs1]
  have c2 : (acct e2 idx).capital = (acct e idx).capital := by
    rw [a2]; show (acct e1 idx).capital = _; rw [a1]
  have l2 : (acct e2 idx).last_fee_slot = now := by
    rw [a2]; show (acct e1 idx).last_fee_slot = _; rw [a1]
  by_cases h0 : due = 0
  · have hz : ¬ ((acct e2 idx).fee_credits < 0) := by rw [fc2]; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]
    refine ⟨h0.symm, l2, ?_, ?_, ?_, v2⟩
    · show e2.insurance_fund.balance = _; rw [f2, h0, Nat.add_zero]
    · show (acct e2 idx).capital = _; rw [c2, h0, Nat.sub_zero]
    · show (acct e2 idx).fee_credits = 0; rw [fc2, h0]; rfl
  · have hneg : (acct e2 idx).fee_credits < 0 := by rw [fc2]; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true hneg)]
    have hpay : min (neg_i128_to_u128 (acct e2 idx).fee_credits) (acct e2 idx).capital = due := by
      rw [fc2, hn, c2]; exact Nat.min_eq_left hcov
    rw [hpay, c2]
    have hsub : u128_sat_sub (acct e idx).capital due = (acct e idx).capital - due := by
      have := sat_sub_eq (acct e idx).capital due hcl; omega
    rw [hsub]
    have ⟨v3, i3, _, s3, a3, _⟩ := set_capital_parts e2 idx ((acct e idx).capital - due) (by rw [s2]; exact hi)
    generalize set_capital e2 idx ((acct e idx).capital - due) = e3 at v3 i3 s3 a3 ⊢
    generalize he4 : ({ e3 with insurance_fund :=
      { balance := u128_sat_add e3.insurance_fund.balance due,
        fee_revenue := u128_sat_add e3.insurance_fund.fee_revenue due } } : RiskEngine) = e4
    have a4 : acct e4 idx = acct e3 idx := by rw [← he4]; rfl
    have s4 : e4.accounts.size = e.accounts.size := by rw [← he4]; show e3.accounts.size = _; rw [s3, s2]
    have v4 : e4.vault = e.vault := by rw [← he4]; show e3.vault = _; rw [v3, v2]
    have i4 : e4.insurance_fund.balance = e.insurance_fund.balance + due := by
      rw [← he4]; show u128_sat_add e3.insurance_fund.balance due = _
      rw [i3, f2]; exact sat_add_eq _ _ hins
    have a5 := hac e4 { acct e4 idx with fee_credits := i128_sat_add (acct e4 idx).fee_credits (u128_as_i128 due) } s4
    generalize he5 : setAcct e4 idx { acct e4 idx with fee_credits := i128_sat_add (acct e4 idx).fee_credits (u128_as_i128 due) } = e5 at a5 ⊢
    have v5 : e5.vault = e.vault := by rw [← he5, (setAcct_parts _ _ _).1]; exact v4
    have i5 : e5.insurance_fund.balance = e.insurance_fund.balance + due := by
      rw [← he5, (setAcct_parts _ _ _).2.1]; exact i4
    have a43 : acct e4 idx = { acct e2 idx with capital := (acct e idx).capital - due } := by rw [a4, a3]
    refine ⟨rfl, ?_, i5, ?_, ?_, v5⟩
    · rw [a5]; show (acct e4 idx).last_fee_slot = _; rw [a43]; exact l2
    · rw [a5]; show (acct e4 idx).capital = _; rw [a43]
    · rw [a5]; show i128_sat_add (acct e4 idx).fee_credits (u128_as_i128 due) = _; rw [a43]
      show i128_sat_add (acct e2 idx).fee_credits (u128_as_i128 due) = _
      rw [fc2, hw, ha]
end ColadaEngine.Percolator
