/-
  Kani harnesses 99–147 (continued): the matcher trust boundary of `execute_trade`
  (harnesses 101, 112, 113, 114, 115), for every engine, request and matcher answer.
-/
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator ColadaEngine.Percolator.Local

/-- Harnesses 101, 112–115, general form. Once the request has passed the checks that run before
    the matcher is called (`colada.rs:2988–3031`: clock, fresh crank, both accounts used and of
    the right kind, price and size in range), ANY invalid matcher answer makes the trade fail with
    exactly `InvalidMatchingEngine` — before any settlement, fee or position change. Hypotheses
    `hs`, `hc` are those pre-checks passing (the harnesses' engines pass them; when they fail the
    trade fails earlier with their own error); `hm` fixes the matcher's answer. -/
theorem execute_trade_invalid_error (M : Nat) (matcher : MatchingEngine) (e e1 : RiskEngine)
    (lp_idx user_idx now_slot oracle_price : Nat) (size : Int) (x : TradeExecution)
    (hs : set_current_slot_monotonic e now_slot = .ok e1)
    (hc : tradeChecks M e1 lp_idx user_idx now_slot oracle_price size = .ok ())
    (hm : matcher (acc e1 lp_idx).matcher_program (acc e1 lp_idx).matcher_context
      (acc e1 lp_idx).account_id oracle_price size = .ok x)
    (hx : ExecutionInvalid e1 oracle_price size x) :
    execute_trade M matcher e lp_idx user_idx now_slot oracle_price size =
      .error .InvalidMatchingEngine := by
  unfold execute_trade
  simp only [hs, hc, hm, validateExecution_invalid hx, bind, Except.bind]

/-- Harness 113 (`kani.rs:6101`): a fill at price 0 is invalid, whatever the size. -/
theorem zero_price_invalid (e : RiskEngine) (oracle_price : Nat) (size s : Int) :
    ExecutionInvalid e oracle_price size { price := 0, size := s } := Or.inl rfl

/-- Harness 114 (`kani.rs:6126`): a fill one tick above `MAX_ORACLE_PRICE` is invalid. -/
theorem max_price_plus_one_invalid (e : RiskEngine) (oracle_price : Nat) (size s : Int) :
    ExecutionInvalid e oracle_price size { price := MAX_ORACLE_PRICE + 1, size := s } :=
  Or.inr (Or.inl (by show MAX_ORACLE_PRICE + 1 > MAX_ORACLE_PRICE; omega))

/-- Harness 101 (`kani.rs:5135`): a matcher that fills the opposite direction (`−size`) is
    refused for every non-zero requested size. Hypothesis `h0`: `size ≠ 0` (checked before the
    matcher, `colada.rs:3004`). -/
theorem opposite_sign_invalid (e : RiskEngine) (oracle_price p : Nat) (size : Int)
    (h0 : size ≠ 0) : ExecutionInvalid e oracle_price size { price := p, size := -size } := by
  by_cases hp : p = 0 ∨ p > MAX_ORACLE_PRICE
  · exact Or.elim hp (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
  by_cases hd : mul_u128 (u64_abs_diff oracle_price p) 10000 / oracle_price >
      e.params.max_exec_deviation_bps
  · exact Or.inr (Or.inr (Or.inl hd))
  refine Or.inr (Or.inr (Or.inr ⟨by simpa using h0, Or.inr (Or.inr (Or.inl ?_))⟩))
  show decide (-size > 0) ≠ decide (size > 0)
  by_cases h : size > 0
  · simp [h]; omega
  · simp [h]; omega

/-- Harness 112 (`kani.rs:6076`): a matcher that fills one unit MORE than requested, in the
    requested direction, is refused. Hypotheses: `size ≠ 0` and `|size| ≤ MAX_POSITION_ABS`, both
    checked before the matcher (`colada.rs:3004–3008`). -/
theorem overfill_invalid (e : RiskEngine) (oracle_price p : Nat) (size : Int)
    (h0 : size ≠ 0) (hb : size.natAbs ≤ MAX_POSITION_ABS) :
    ExecutionInvalid e oracle_price size
      { price := p, size := if size > 0 then size + 1 else size - 1 } := by
  by_cases hp : p = 0 ∨ p > MAX_ORACLE_PRICE
  · exact Or.elim hp (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))
  by_cases hd : mul_u128 (u64_abs_diff oracle_price p) 10000 / oracle_price >
      e.params.max_exec_deviation_bps
  · exact Or.inr (Or.inr (Or.inl hd))
  have hI : I128_MIN < -(MAX_POSITION_ABS : Int) - 1 := by decide
  have hb' : -(MAX_POSITION_ABS : Int) ≤ size ∧ size ≤ (MAX_POSITION_ABS : Int) := by omega
  refine Or.inr (Or.inr (Or.inr ⟨?_, Or.inr (Or.inr (Or.inr ?_))⟩))
  · show (if size > 0 then size + 1 else size - 1) ≠ 0
    split <;> omega
  · show saturating_abs_i128 (if size > 0 then size + 1 else size - 1) > saturating_abs_i128 size
    unfold saturating_abs_i128
    split <;> split <;> split <;> omega

/-- Harness 115 (`kani.rs:6151`): a fill at half the oracle price deviates by at least
    5000 bps, so it is refused under every deviation limit below 50 % (the harness's
    `max_exec_deviation_bps` is 1000). Hypotheses: `0 < oracle_price ≤ MAX_ORACLE_PRICE`
    (checked before the matcher, `colada.rs:2999`); `hdev`: the market's deviation limit is
    under 5000 bps (a market parameter; with a limit ≥ 50 % this fill is legitimately accepted). -/
theorem half_price_invalid (e : RiskEngine) (oracle_price : Nat) (size s : Int)
    (ho : 0 < oracle_price) (hmax : oracle_price ≤ MAX_ORACLE_PRICE)
    (hdev : e.params.max_exec_deviation_bps < 5000) :
    ExecutionInvalid e oracle_price size { price := oracle_price / 2, size := s } := by
  refine Or.inr (Or.inr (Or.inl ?_))
  show mul_u128 (u64_abs_diff oracle_price (oracle_price / 2)) 10000 / oracle_price >
    e.params.max_exec_deviation_bps
  have hd : u64_abs_diff oracle_price (oracle_price / 2) = oracle_price - oracle_price / 2 := by
    unfold u64_abs_diff; split <;> omega
  have hU : (oracle_price - oracle_price / 2) * 10000 ≤ U128_MAX := by
    have h1 : MAX_ORACLE_PRICE * 10000 ≤ U128_MAX := Nat.le_of_ble_eq_true rfl
    have h2 := Nat.mul_le_mul_right 10000
      (show oracle_price - oracle_price / 2 ≤ MAX_ORACLE_PRICE from Nat.le_trans (Nat.sub_le _ _) hmax)
    exact Nat.le_trans h2 h1
  have hm : mul_u128 (oracle_price - oracle_price / 2) 10000 =
      (oracle_price - oracle_price / 2) * 10000 := by
    generalize oracle_price - oracle_price / 2 = d at *
    unfold mul_u128 u128_sat_mul satU U128_MAX at *
    split <;> (try split) <;> omega
  rw [hd, hm]
  have : 5000 ≤ (oracle_price - oracle_price / 2) * 10000 / oracle_price :=
    (Nat.le_div_iff_mul_le ho).2 (by omega)
  omega

end ColadaEngine.Percolator.Kani
