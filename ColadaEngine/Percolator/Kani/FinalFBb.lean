/-
  `percolator/tests/kani.rs` harness 60 (`proof_lq3a_profit_routes_through_adl`, kani.rs:2967):
  the open-interest, dust and primary-conservation assertions together, for every engine state.
-/
import ColadaEngine.Percolator.Kani.FinalFB
import ColadaEngine.Percolator.Kani.Part2Q4

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFB

/-- **Harness 60**, open interest, dust and primary conservation: on every `Ok(true)`
    liquidation, open interest strictly decreases, the position left is zero or at least
    `min_liquidation_abs`, the vault is unchanged and still covers `c_tot + insurance` — the
    liquidation neither creates money nor leaves an untradeable dust position. Preconditions (the
    harness asserts `check_conservation` before the call, which implies them; `RiskEngine.WF` is
    the engine's field typing): `RiskEngine.WF M e`, `idx < M`, `c_tot + insurance ≤ vault`, the
    account's capital is part of `c_tot` and its positive PnL part of `pnl_pos_tot`. -/
theorem kani60_liquidation_oi_dust_conservation (M idx now o : Nat) (e e' : RiskEngine)
    (hwf : RiskEngine.WF M e) (hi : idx < M) (hc : Cons e)
    (hcap : (acct e idx).capital ≤ e.c_tot)
    (hppt : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot)
    (h : (liquidate_at_oracle M idx now o).exec e = (.ok true, e')) :
    e'.total_open_interest < e.total_open_interest ∧
    ((acct e' idx).position_size = 0 ∨
      e'.params.min_liquidation_abs ≤ (acct e' idx).position_size.natAbs) ∧
    Cons e' ∧ e'.vault = e.vault :=
  ⟨liquidate_at_oracle_oi_decreases M idx now o e e' h,
   KaniQ5.liquidate_at_oracle_no_dust M idx now o e e' h,
   kani59_liquidation_conservation M idx now o e hwf hi hc hcap hppt _ _ h⟩

/-! ## Harness 61: the fee formula never overflows on a sanitized engine -/

/-- Helper: a saturating `u128` product is a `u128`. -/
theorem mul_u128_le_max (a b : Nat) : mul_u128 a b ≤ 2 ^ 128 - 1 := by
  unfold mul_u128 u128_sat_mul satU
  split
  · omega
  · split <;> omega

/-- The liquidation fee formula (`colada.rs:2002`, `(mul_u128(notional, bps) + 9999) / 10_000`)
    never overflows — so `charge_liquidation_fee_delta` never panics — on an engine whose
    liquidation fee rate is at most 10 000 bps, which `RiskEngine::new` enforces
    (`colada.rs:662`, `sanitize_params`; `Accounts.lean` refuses the parameters otherwise) and no
    engine method writes afterwards. Every closed size and every oracle price. -/
theorem liquidation_fee_for_abs_some (e : RiskEngine) (t o : Nat)
    (hb : e.params.liquidation_fee_bps ≤ 10000) :
    ∃ raw, liquidation_fee_for_abs e t o = some raw := by
  unfold liquidation_fee_for_abs
  dsimp only
  split
  · have h1 := mul_u128_le_max t o
    have h2 : mul_u128 (mul_u128 t o / 1000000) e.params.liquidation_fee_bps ≤
        mul_u128 t o / 1000000 * 10000 :=
      Nat.le_trans (sat_mul_le _ _) (Nat.mul_le_mul_left _ hb)
    have h3 : mul_u128 (mul_u128 t o / 1000000) e.params.liquidation_fee_bps + 9999 < 2 ^ 128 := by
      omega
    refine ⟨(mul_u128 (mul_u128 t o / 1000000) e.params.liquidation_fee_bps + 9999) / 10000, ?_⟩
    simp only [u128_add_strict, u128_checked_add, chkU]
    rw [if_pos (by omega)]
    rfl
  · exact ⟨0, rfl⟩

/-- **Harness 61, fee step, on a sanitized engine.** The first liquidation-fee charge moves
    exactly `min(min(fee, liquidation_fee_cap), capital)` from the account's capital to the
    insurance fund, where `fee = ceil(notional × liquidation_fee_bps / 10_000)`, with the
    fee-formula hypothesis of `kani61_fee_to_insurance` discharged by `sanitize_params`
    (`liquidation_fee_bps ≤ 10_000`, colada.rs:662). Other preconditions as
    `kani61_fee_to_insurance`: `c_tot + insurance ≤ vault`, vault a `u128`, the account's capital
    part of `c_tot`, `idx` a slot. -/
theorem kani61_fee_to_insurance_sanitized (idx t o r : Nat) (e e' : RiskEngine) (hc : Cons e)
    (hv : e.vault < 2 ^ 128) (hcap : (acct e idx).capital ≤ e.c_tot) (hi : idx < e.accounts.size)
    (hb : e.params.liquidation_fee_bps ≤ 10000)
    (h : (charge_liquidation_fee_delta idx t o 0).exec e = (.ok r, e')) :
    ∃ raw, liquidation_fee_for_abs e t o = some raw ∧
      r = min (min raw e.params.liquidation_fee_cap) (acct e idx).capital ∧
      e'.insurance_fund.balance = e.insurance_fund.balance + r ∧
      (acct e' idx).capital = (acct e idx).capital - r ∧ e'.vault = e.vault := by
  obtain ⟨raw, hf⟩ := liquidation_fee_for_abs_some e t o hb
  exact ⟨raw, hf, kani61_fee_to_insurance idx t o raw r e e' hc hv hcap hi hf h⟩

end KaniFB

end ColadaEngine.Percolator
