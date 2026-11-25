/-
  `percolator/tests/kani.rs` harness 117 (`proof_gap3_conservation_trade_entry_neq_oracle`): open at
  `oracle_1`, close at `oracle_2` through `NoOpMatcher`; the canonical invariant after both trades,
  for every pair of oracle prices and every size.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon11
import ColadaEngine.Percolator.Kani.FinalFN
import ColadaEngine.Percolator.Kani.Part1P3c
import ColadaEngine.Percolator.Proofs.TradeCanon8

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- **Touching an account whose funding is already settled changes nothing** (`colada.rs`
    `touch_account`: the funding delta is zero, the only write is the funding snapshot it already
    holds). Hypotheses: `hi` the slot is in the slab; `hs` its funding snapshot equals the global
    index (as after any trade, which settles both traders first). -/
theorem touch_settled_noop {M : Nat} {e e' : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hs : (Local.acc e i).funding_index = e.funding_index_qpb_e6)
    (h : Local.touch_account M e i = .ok e') : e' = e := by
  rw [TradeCanon.touch_account_settled hs h, ← hs]
  have ha : e.accounts.setIfInBounds i (Local.acc e i) = e.accounts := by
    unfold Local.acc
    rw [Array.getElem?_eq_getElem hi]
    apply Array.ext (by simp) (fun j h1 h2 => ?_)
    rw [Array.getElem_setIfInBounds]; split <;> simp_all
    all_goals assumption
  show { e with accounts := e.accounts.setIfInBounds i (Local.acc e i) } = e
  rw [ha]

/-- `kani.rs:6234–6245`: vault 10^6, insurance 100 000, slots at 100, a user (slot 0) and an LP
    (slot 1), then deposits of 100 000 (user) and 500 000 (LP) at slot 100. -/
def h117Setup : Option (RiskEngine × Nat × Nat) :=
  let base : Option (RiskEngine × Nat × Nat) := do
    let e ← RiskEngine.new 4 kaniTestParams
    let e := { e with vault := 1000000, insurance_fund := { e.insurance_fund with balance := 100000 },
                      current_slot := 100, last_crank_slot := 100, last_full_sweep_start_slot := 100 }
    let (e, user) ← (add_user e 0).toOption
    let (e, lp) ← (add_lp e (Array.replicate 32 1) ZERO32 0).toOption
    pure (e, user, lp)
  match base with
  | some (e, user, lp) =>
    match deposit 4 e user 100000 100 with
    | .ok e => match deposit 4 e lp 500000 100 with
      | .ok e => some (e, user, lp)
      | .error _ => none
    | .error _ => none
  | none => none

/-- The harness state's facts: those of `flatOpenReady`, and every slot flat. -/
def h117Ready : Bool :=
  flatOpenReady h117Setup &&
    match h117Setup with
    | some (e, _, _) => (List.range 4).all fun j => decide ((acct e j).position_size = 0)
    | none => false

theorem h117_ready : h117Ready = true := by decide +kernel

theorem h117_facts : ∃ e user lp, h117Setup = some (e, user, lp) ∧ CanonInv 4 e ∧
    (acct e user).reserved_pnl = 0 ∧ (acct e lp).reserved_pnl = 0 ∧
    (acct e user).pnl = 0 ∧ (acct e lp).pnl = 0 ∧ e.pnl_pos_tot = 0 ∧
    e.total_open_interest = 0 ∧ ∀ j, j < 4 → (acct e j).position_size = 0 := by
  have h := h117_ready
  unfold h117Ready at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨e, user, lp, hs, hinv, r1, r2, _, _, p1, p2, pp, oi⟩ := flatOpenReady_sound h1
  rw [hs] at h2
  refine ⟨e, user, lp, hs, hinv, r1, r2, p1, p2, pp, oi, fun j hj => ?_⟩
  have := List.all_eq_true.mp h2 j (List.mem_range.mpr hj)
  simpa using this

/-- **Harness 117, the canonical invariant after both trades, for every pair of oracle prices
    and every size** (Kani: both oracles in `[800 000, 1 200 000]`, size in `[50, 200]`): on the
    harness's state, if the opening trade of `size` at `oracle_1` and the closing trade of `−size`
    at `oracle_2` succeed, `canonical_inv` holds after each, so the vault still covers capital plus
    insurance (`conservation_fast_no_funding`); the two `touch_account` calls that follow leave the
    state unchanged, so both assertions hold at the end of the harness. The closing trade realises the mark PnL
    `(oracle_2 − oracle_1)·size / 10^6` (entry ≠ oracle).
    Hypotheses: `ho1`, `ho2`, `hs` — the oracle prices and the size are within the bounds the trade
    itself enforces (`MAX_ORACLE_PRICE`, `MAX_POSITION_ABS`, `colada.rs:2999–3006`). -/
theorem kani117 :
    ∃ e user lp, h117Setup = some (e, user, lp) ∧ CanonInv 4 e ∧
      ∀ (o1 o2 : Nat) (size : Int) (e1 e2 : RiskEngine),
        o1 ≤ MAX_ORACLE_PRICE → o2 ≤ MAX_ORACLE_PRICE → size.natAbs ≤ MAX_POSITION_ABS →
        execute_trade 4 NoOpMatcher e lp user 100 o1 size = .ok e1 →
        execute_trade 4 NoOpMatcher e1 lp user 100 o2 (-size) = .ok e2 →
        CanonInv 4 e1 ∧ CanonInv 4 e2 ∧ e2.c_tot + e2.insurance_fund.balance ≤ e2.vault ∧
        (∀ e3, Percolator.touch_account 4 e2 user = .ok e3 → e3 = e2) ∧
        (∀ e3, Percolator.touch_account 4 e2 lp = .ok e3 → e3 = e2) := by
  obtain ⟨e, user, lp, hs, hinv, r1, r2, p1, p2, pp, oi, hflat⟩ := h117_facts
  refine ⟨e, user, lp, hs, hinv, fun o1 o2 size e1 e2 ho1 ho2 hsz h1 h2 => ?_⟩
  have hM : e.accounts.size = 4 := hinv.1.2.2.2.1
  obtain ⟨hlu, huu, hul⟩ := TradeCanon.execute_trade_used h1
  have hu4 := is_used_lt huu
  have hl4 := is_used_lt hlu
  have hc1 : CanonInv 4 e1 :=
    flat_open_canon hinv r1 r2 (hflat _ hu4) (hflat _ hl4) p1 p2 pp oi h1
  -- the state after the opening trade
  rw [← tl_acc_eq] at r1 r2 p1 p2
  have hu0 : (Local.acc e user).position_size = 0 := by rw [tl_acc_eq]; exact hflat _ hu4
  have hl0 : (Local.acc e lp).position_size = 0 := by rw [tl_acc_eq]; exact hflat _ hl4
  obtain ⟨q1, q2, q3, en1, en2, sr⟩ := TradeCanon.noop_open_state hM hu0 hl0 p1 p2 pp h1
  obtain ⟨_, pu, pl, su, sl, _⟩ := Q7.execute_trade_noop_settled hM h1
  have hM1 : e1.accounts.size = 4 := hc1.1.2.2.2.1
  have hc2 : CanonInv 4 e2 := by
    refine TradeCanon.execute_trade_canon_noReserve hc1
      (by rw [← tl_acc_eq, sr.res, r1]) (by rw [← tl_acc_eq, sr.res, r2])
      (fun ex hx => ?_) h2
    unfold NoOpMatcher at hx
    cases hx
    have hpu : (Local.acc e1 user).position_size = size := by rw [pu, hu0]; omega
    have hpl : (Local.acc e1 lp).position_size = -size := by rw [pl, hl0]; omega
    have hoi : e1.total_open_interest + 2 * MAX_POSITION_ABS ≤ U128_MAX := by
      refine TradeInv.noSat_oi_of_bounds hc1.1.1 (fun j hj => ?_) (by decide)
      rw [← tl_acc_eq]
      by_cases hju : j = user
      · subst hju; rw [hpu]; exact hsz
      by_cases hjl : j = lp
      · subst hjl; rw [hpl, Int.natAbs_neg]; exact hsz
      rw [(Kani.Part1P3.execute_trade_frame hM h1).1 j hju hjl, tl_acc_eq,
        hflat j (by have := is_used_lt hj; omega)]
      exact Nat.zero_le _
    have hd : ((o2 : Int) - o1).natAbs * size.natAbs ≤ MAX_ORACLE_PRICE * MAX_POSITION_ABS :=
      Nat.mul_le_mul (by omega) hsz
    refine TradeCanon.noSat_settled_at_oracle (e := { e1 with current_slot := 100 }) hul
      (by show user < e1.accounts.size; omega) (by show lp < e1.accounts.size; omega) su sl
      (by show (Local.acc e1 user).position_size.natAbs ≤ _; rw [hpu]; exact hsz)
      (by show (Local.acc e1 lp).position_size.natAbs ≤ _; rw [hpl, Int.natAbs_neg]; exact hsz)
      (by show (Local.acc e1 user).entry_price ≤ _; rw [en1]; exact ho1)
      (by show (Local.acc e1 lp).entry_price ≤ _; rw [en2]; exact ho1) ho2 ?_ hoi
    show e1.pnl_pos_tot + 2 * (clamp_pos_i128 (Local.acc e1 user).pnl +
      clamp_pos_i128 (Local.acc e1 lp).pnl +
      ((o2 : Int) - (Local.acc e1 user).entry_price).natAbs *
        (Local.acc e1 user).position_size.natAbs +
      ((o2 : Int) - (Local.acc e1 lp).entry_price).natAbs *
        (Local.acc e1 lp).position_size.natAbs) < 2 ^ 127
    rw [q1, q2, q3, en1, en2, hpu, hpl, Int.natAbs_neg]
    have hz : clamp_pos_i128 0 = 0 := by decide
    rw [hz]
    unfold MAX_ORACLE_PRICE MAX_POSITION_ABS at hd
    omega
  obtain ⟨_, _, _, su2, sl2, _⟩ := Q7.execute_trade_noop_settled hM1 h2
  have hM2 : e2.accounts.size = 4 := hc2.1.2.2.2.1
  refine ⟨hc1, hc2, hc2.1.2.1, fun e3 h3 => ?_, fun e3 h3 => ?_⟩
  · rw [FS.keeper_touch_account_eq] at h3
    exact touch_settled_noop (by omega) su2 h3
  · rw [FS.keeper_touch_account_eq] at h3
    exact touch_settled_noop (by omega) sl2 h3

end ColadaEngine.Percolator.Kani.FN
