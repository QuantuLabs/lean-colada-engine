/-
  `percolator/tests/kani.rs` harness 122 (`proof_gap4_trade_partial_fill_diff_price_no_panic`):
  the part of its input range where the matcher's price is refused at the trust boundary.
-/
import ColadaEngine.Percolator.Kani.FinalFF

namespace ColadaEngine.Percolator.Kani
open ColadaEngine.Percolator

/-- `kani.rs:5813` `PartialFillDiffPriceMatcher`: half the requested size (Rust `i128 / 2`,
    truncating) at `oracle − 100 000` (or 1 when the oracle is at most 100 000). -/
def PartialFillDiffPriceMatcher : MatchingEngine :=
  fun _ _ _ oracle_price size =>
    .ok { price := if oracle_price > 100000 then oracle_price - 100000 else 1,
          size := size.tdiv 2 }

/-- `kani.rs:6552–6566`: vault 10^6, insurance 10 000, slots at 100, a user (slot 0) and an LP
    (slot 1) whose capitals are written to 200 000 and 500 000, then `recompute_aggregates`. -/
def h122Setup : Option (RiskEngine × Nat × Nat) := do
  let (e, user, lp) ← kaniTwoAccounts 1000000
  let e := setAcct e user { acct e user with capital := 200000 }
  let e := setAcct e lp { acct e lp with capital := 500000 }
  pure (recompute_aggregates 4 e, user, lp)

def h122Trade (oracle : Nat) (size : Int) : Option (Result RiskEngine) :=
  h122Setup.map fun (e, user, lp) =>
    execute_trade 4 PartialFillDiffPriceMatcher e lp user 100 oracle size

/-- `validate_exec_price_deviation` (`colada.rs:1290`) refuses a fill 100 000 below an oracle of
    at most 999 000: the deviation `⌊10^9 / oracle⌋` is then at least 1 001 bps. -/
theorem deviation_refused {e : RiskEngine} {o : Nat} (hdev : e.params.max_exec_deviation_bps = 1000)
    (ho1 : 100000 < o) (ho2 : o ≤ 999000) :
    Local.validate_exec_price_deviation e o (o - 100000) = .error .InvalidMatchingEngine := by
  have hd : u64_abs_diff o (o - 100000) = 100000 := by unfold u64_abs_diff; split <;> omega
  have hm : mul_u128 100000 10000 = 1000000000 := by decide
  have hq : 1001 ≤ 1000000000 / o := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  unfold Local.validate_exec_price_deviation
  simp only [hd, hm, hdev]
  rw [if_pos (by omega)]

/-- **Any `execute_trade` through this matcher with an oracle in `(100 000, 999 000]` is refused**
    when the market's price-deviation bound is 10 % (`test_params`): whatever the state, the
    accounts and the size, the trade never reaches the fill, so no balance moves. -/
theorem execute_trade_pfdp_refused {M : Nat} {e e' : RiskEngine} {l u now o : Nat} {size : Int}
    (hdev : e.params.max_exec_deviation_bps = 1000) (ho1 : 100000 < o) (ho2 : o ≤ 999000) :
    execute_trade M PartialFillDiffPriceMatcher e l u now o size ≠ .ok e' := by
  intro h
  unfold execute_trade at h
  rcases ex_bind_ok.1 h with ⟨e1, h1, h⟩
  have hp : e1.params = e.params := by
    unfold Local.set_current_slot_monotonic at h1; split at h1 <;> cases h1; rfl
  rcases ex_bind_ok.1 h with ⟨_, _, h⟩
  rcases ex_bind_ok.1 h with ⟨x, hx, h⟩
  simp only [PartialFillDiffPriceMatcher, if_pos ho1] at hx
  have hx' := (Except.ok.inj hx).symm
  subst hx'
  rcases ex_bind_ok.1 h with ⟨fill, hf, _⟩
  unfold validateExecution at hf
  dsimp only at hf
  rw [if_neg (show ¬ (o - 100000 = 0 ∨ o - 100000 > MAX_ORACLE_PRICE) by
    unfold MAX_ORACLE_PRICE; omega), deviation_refused (hp ▸ hdev) ho1 ho2] at hf
  cases hf

/-! ## Harness 122, oracle ≤ 999 000 -/

/-- **For every oracle in `[500 000, 999 000]` and every size, the harness's trade is refused**
    (`InvalidMatchingEngine` at the price-deviation check or an earlier error), so Kani's
    `canonical_inv` branch is not reached on that part of its input range. -/
theorem kani122_low_oracle_refused {o : Nat} {size : Int} (ho1 : 500000 ≤ o) (ho2 : o ≤ 999000) :
    ∀ e', h122Trade o size ≠ some (.ok e') := by
  intro e' h
  have hs : (h122Setup.map fun x => x.1.params.max_exec_deviation_bps == 1000) = some true := by
    decide +kernel
  unfold h122Trade at h
  cases hS : h122Setup with
  | none => rw [hS] at h; cases h
  | some x =>
    rw [hS] at h hs
    simp only [Option.map_some, Option.some.injEq, beq_iff_eq] at h hs
    exact execute_trade_pfdp_refused hs (by omega) ho2 h

end ColadaEngine.Percolator.Kani
