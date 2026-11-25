/-
  `percolator/tests/kani.rs` harnesses 59, 60, 61, 66 and 67 (liquidation at the oracle), whose
  states are concrete: each harness is evaluated by the kernel on the executable model at
  `MAX_ACCOUNTS = 4` (`colada.rs:28` under Kani, `kani.rs:43`), every assertion included, with
  the harness's own fixture rebuilt step by step (`RiskEngine::new`, `add_user`/`add_lp`,
  `deposit`, direct field writes, `sync_engine_aggregates`).
-/
import ColadaEngine.Percolator.Kani.FinalFF
import ColadaEngine.Percolator.Kani.Part2Q4
import ColadaEngine.Percolator.Utilities

namespace ColadaEngine.Percolator.KaniFL
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- `kani.rs:453` `sync_engine_aggregates`: `recompute_aggregates`, then open interest set to the
    saturating sum of `|position|` over the used slots. -/
def syncAggregates (e : RiskEngine) : RiskEngine :=
  let e := recompute_aggregates 4 e
  { e with total_open_interest :=
      (Local.usedIndices 4 e).foldl (fun s i => u128_sat_add s (acct e i).position_size.natAbs) 0 }

/-- Write position, entry and PnL of slot `i` directly (the harnesses' field assignments). -/
def setPos (e : RiskEngine) (i : Nat) (pos : Int) (entry : Nat) (pnl : Int) : RiskEngine :=
  setAcct e i { acct e i with position_size := pos, entry_price := entry, pnl := pnl }

/-- Write the warmup slope of slot `i` directly. -/
def setSlope (e : RiskEngine) (i slope : Nat) : RiskEngine :=
  setAcct e i { acct e i with warmup_slope_per_step := slope }

/-- Write the capital of slot `i` directly (without touching `c_tot`, as the harnesses do). -/
def setCap (e : RiskEngine) (i cap : Nat) : RiskEngine :=
  setAcct e i { acct e i with capital := cap }

/-- Run a harness: the setup yields an engine and the liquidated slot; `pre` is the assertion
    before the call, `post` the assertions after an `Ok(true)`. -/
def liqHarness (setup : Option (RiskEngine × Nat)) (now o : Nat) (pre : RiskEngine → Bool)
    (post : RiskEngine → RiskEngine → Nat → Bool) : Bool :=
  match setup with
  | some (e, u) =>
    pre e && (match (liquidate_at_oracle 4 u now o).exec e with
      | (.ok true, e') => post e e' u
      | _ => false)
  | none => false

/-- Helper: what a successful `liqHarness` run says. -/
theorem liqHarness_sound {s : Option (RiskEngine × Nat)} {now o : Nat} {pre : RiskEngine → Bool}
    {post : RiskEngine → RiskEngine → Nat → Bool} (h : liqHarness s now o pre post = true) :
    ∃ e u e', s = some (e, u) ∧ pre e = true ∧
      (liquidate_at_oracle 4 u now o).exec e = (.ok true, e') ∧ post e e' u = true := by
  unfold liqHarness at h
  split at h
  · rename_i e u
    simp only [Bool.and_eq_true] at h
    obtain ⟨hpre, h⟩ := h
    split at h
    · rename_i e' heq
      exact ⟨e, u, e', rfl, hpre, heq, h⟩
    · cases h
  · cases h

/-! ## Harness 59: `proof_lq2_liquidation_preserves_conservation` (kani.rs:2912) -/

/-- `kani.rs:2913–2932`: user (slot 0, deposit 500) long 10^7 at 10^6, LP (slot 1, matcher
    `[1; 32]`, deposit 10 000) short 10^7 at 10^6, PnL and warmup slopes 0. -/
def h59Setup : Option (RiskEngine × Nat) := do
  let e ← RiskEngine.new 4 kaniTestParams
  let (e, user) ← (add_user e 0).toOption
  let (e, lp) ← (add_lp e (Array.replicate 32 1) ZERO32 0).toOption
  let e ← (deposit 4 e user 500 0).toOption
  let e ← (deposit 4 e lp 10000 0).toOption
  let e := setSlope (setPos e user 10000000 1000000 0) user 0
  let e := setSlope (setPos e lp (-10000000) 1000000 0) lp 0
  pure (syncAggregates e, user)

/-- **Harness 59 holds as stated**: on the harness's two-account engine, conservation holds
    before, the liquidation at the entry price returns `Ok(true)`, and the full
    `check_conservation` (aggregates equal their sums, vault covers capital + insurance + every
    settled and marked PnL within the rounding slack) holds after. -/
theorem kani59_harness :
    ∃ e u e', h59Setup = some (e, u) ∧ check_conservation 4 e 1000000 = true ∧
      (liquidate_at_oracle 4 u 0 1000000).exec e = (.ok true, e') ∧
      check_conservation 4 e' 1000000 = true := by
  have := liqHarness_sound (s := h59Setup) (now := 0) (o := 1000000)
    (pre := fun e => check_conservation 4 e 1000000)
    (post := fun _ e' _ => check_conservation 4 e' 1000000) (by decide +kernel)
  simpa using this

/-! ## Harness 60: `proof_lq3a_profit_routes_through_adl` (kani.rs:2967) -/

/-- Two users on a fresh engine with insurance 10 000 and the three slots at 100
    (`kani.rs:2968–2977`). -/
def twoUsers (params : RiskParams) (insurance slot : Nat) : Option (RiskEngine × Nat × Nat) := do
  let e ← RiskEngine.new 4 params
  let e := { e with insurance_fund := { e.insurance_fund with balance := insurance },
                    current_slot := slot, last_crank_slot := slot,
                    last_full_sweep_start_slot := slot }
  let (e, user) ← (add_user e 0).toOption
  let (e, cp) ← (add_user e 0).toOption
  pure (e, user, cp)

/-- `kani.rs:2968–2992`: capitals 100 / 100 000 written directly, vault 110 100, positions
    ±10^7 at entry = oracle 10^6, slopes 0. -/
def h60Setup : Option (RiskEngine × Nat) := do
  let (e, user, cp) ← twoUsers kaniTestParams 10000 100
  let e := setCap (setCap e user 100) cp 100000
  let e := { e with vault := 100 + 100000 + 10000 }
  let e := setSlope (setPos e user 10000000 1000000 (acct e user).pnl) user 0
  let e := setSlope (setPos e cp (-10000000) 1000000 (acct e cp).pnl) cp 0
  pure (syncAggregates e, user)

/-- **Harness 60 holds as stated**: conservation before; the liquidation returns `Ok(true)`;
    open interest strictly decreases; conservation after; the remaining position is 0 or at
    least `min_liquidation_abs`. -/
theorem kani60_harness :
    ∃ e u e', h60Setup = some (e, u) ∧ check_conservation 4 e 1000000 = true ∧
      (liquidate_at_oracle 4 u 100 1000000).exec e = (.ok true, e') ∧
      e'.total_open_interest < e.total_open_interest ∧
      check_conservation 4 e' 1000000 = true ∧
      ((acct e' u).position_size.natAbs = 0 ∨
        (acct e' u).position_size.natAbs ≥ e'.params.min_liquidation_abs) := by
  have := liqHarness_sound (s := h60Setup) (now := 100) (o := 1000000)
    (pre := fun e => check_conservation 4 e 1000000)
    (post := fun e e' u => decide (e'.total_open_interest < e.total_open_interest) &&
      check_conservation 4 e' 1000000 &&
      (decide ((acct e' u).position_size.natAbs = 0) ||
        decide ((acct e' u).position_size.natAbs ≥ e'.params.min_liquidation_abs)))
    (by decide +kernel)
  simpa [Bool.and_eq_true, Bool.or_eq_true, and_assoc] using this

/-! ## Harness 61: `proof_lq4_liquidation_fee_paid_to_insurance` (kani.rs:3040) -/

/-- `kani.rs:3041–3058`: `min_liquidation_abs` 2·10^7, one user with a deposit of 10^5, long
    10^7 at 10^6, PnL 0. -/
def h61Setup : Option (RiskEngine × Nat) := do
  let e ← RiskEngine.new 4 { kaniTestParams with min_liquidation_abs := 20000000 }
  let (e, user) ← (add_user e 0).toOption
  let e ← (deposit 4 e user 100000 0).toOption
  let e := setPos e user 10000000 1000000 0
  pure (syncAggregates e, user)

/-- **Harness 61 holds as stated**: the liquidation returns `Ok(true)`, closes the whole
    position, and insurance receives exactly the capped fee 10 000 (`min(50 000, cap 10 000)`). -/
theorem kani61_harness :
    ∃ e u e', h61Setup = some (e, u) ∧
      (liquidate_at_oracle 4 u 0 1000000).exec e = (.ok true, e') ∧
      (acct e' u).position_size = 0 ∧
      e'.insurance_fund.balance - e.insurance_fund.balance = 10000 := by
  have := liqHarness_sound (s := h61Setup) (now := 0) (o := 1000000) (pre := fun _ => true)
    (post := fun e e' u => decide ((acct e' u).position_size = 0) &&
      decide (e'.insurance_fund.balance - e.insurance_fund.balance = 10000))
    (by decide +kernel)
  simpa [Bool.and_eq_true] using this

/-! ## Harness 66: `proof_liq_partial_3_routing_is_complete_via_conservation_and_n1`
    (kani.rs:3273) -/

/-- `kani.rs:3274–3297`: liquidation fee 0, two users with capital 200 000 each (vault
    400 000), ±10^7 at 10^6, PnL 0. -/
def h66Setup : Option (RiskEngine × Nat) := do
  let e ← RiskEngine.new 4 { kaniTestParams with liquidation_fee_bps := 0 }
  let (e, user) ← (add_user e 0).toOption
  let (e, cp) ← (add_user e 0).toOption
  let e := setCap (setCap e user 200000) cp 200000
  let e := { e with vault := 400000 }
  let e := setPos e user 10000000 1000000 0
  let e := setPos e cp (-10000000) 1000000 0
  pure (syncAggregates e, user)

/-- **Harness 66 holds as stated**: conservation before; `Ok(true)`; a genuine partial fill
    (position left > 0); conservation after; N1 (PnL ≥ 0 or capital 0); the remainder at least
    `min_liquidation_abs`; above maintenance margin after the close. -/
theorem kani66_harness :
    ∃ e u e', h66Setup = some (e, u) ∧ check_conservation 4 e 1000000 = true ∧
      (liquidate_at_oracle 4 u 0 1000000).exec e = (.ok true, e') ∧
      (acct e' u).position_size.natAbs > 0 ∧
      check_conservation 4 e' 1000000 = true ∧
      ((acct e' u).pnl ≥ 0 ∨ (acct e' u).capital = 0) ∧
      (acct e' u).position_size.natAbs ≥ e'.params.min_liquidation_abs ∧
      is_above_maintenance_margin_mtm e' (acct e' u) 1000000 = true := by
  have := liqHarness_sound (s := h66Setup) (now := 0) (o := 1000000)
    (pre := fun e => check_conservation 4 e 1000000)
    (post := fun _ e' u => decide ((acct e' u).position_size.natAbs > 0) &&
      check_conservation 4 e' 1000000 &&
      (decide ((acct e' u).pnl ≥ 0) || decide ((acct e' u).capital = 0)) &&
      decide ((acct e' u).position_size.natAbs ≥ e'.params.min_liquidation_abs) &&
      is_above_maintenance_margin_mtm e' (acct e' u) 1000000)
    (by decide +kernel)
  simpa [Bool.and_eq_true, Bool.or_eq_true, and_assoc] using this

/-! ## Harness 67: `proof_liq_partial_4_conservation_preservation` (kani.rs:3355) -/

/-- `kani.rs:3356–3376`: two users with capital 10 000 each (vault 20 000), ±10^6 at 10^6,
    PnL −9 000 / +9 000. -/
def h67Setup : Option (RiskEngine × Nat) := do
  let e ← RiskEngine.new 4 kaniTestParams
  let (e, user) ← (add_user e 0).toOption
  let (e, cp) ← (add_user e 0).toOption
  let e := setCap (setCap e user 10000) cp 10000
  let e := { e with vault := 20000 }
  let e := setPos e user 1000000 1000000 (-9000)
  let e := setPos e cp (-1000000) 1000000 9000
  pure (syncAggregates e, user)

/-- **Harness 67 holds as stated**: conservation before; `Ok(true)`; conservation after (the
    user's realized loss 9 000 is covered by its capital, so nothing is written off). -/
theorem kani67_harness :
    ∃ e u e', h67Setup = some (e, u) ∧ check_conservation 4 e 1000000 = true ∧
      (liquidate_at_oracle 4 u 0 1000000).exec e = (.ok true, e') ∧
      check_conservation 4 e' 1000000 = true := by
  have := liqHarness_sound (s := h67Setup) (now := 0) (o := 1000000)
    (pre := fun e => check_conservation 4 e 1000000)
    (post := fun _ e' _ => check_conservation 4 e' 1000000) (by decide +kernel)
  simpa using this

end ColadaEngine.Percolator.KaniFL
