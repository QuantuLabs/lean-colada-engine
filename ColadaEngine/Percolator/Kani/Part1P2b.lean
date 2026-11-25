/-
  Kani harnesses 1–49 of `percolator/tests/kani.rs` (part P2b): harness 38, the maintenance
  margin, over the `Trading` model (`Percolator/Trading.lean`, wt/i).
-/
import ColadaEngine.Percolator.Trading

namespace ColadaEngine.Percolator.Kani.Part1P2b
open ColadaEngine.Percolator ColadaEngine.Percolator.Local
set_option autoImplicit false

/-! ## Harness 38 `fast_maintenance_margin_uses_equity_including_negative_pnl` (`kani.rs:2023`) -/

/-- Paying a debt out of three buckets in order removes exactly the debt from their total
    (all of it if the buckets hold less). -/
theorem payDebt3_sum (p : Nat × Nat × Nat) (d : Nat) :
    (payDebt3 p d).1 + (payDebt3 p d).2.1 + (payDebt3 p d).2.2 = p.1 + p.2.1 + p.2.2 - d := by
  obtain ⟨x, y, z⟩ := p
  simp only [payDebt3]
  omega

theorem u128_sat_add_small {a b : Nat} (h : a + b ≤ U128_MAX) : u128_sat_add a b = a + b := by
  unfold u128_sat_add satU U128_MAX at *
  generalize (2 : Nat) ^ 128 = N at *
  split <;> (try split) <;> omega

theorem u128_sat_sub_small {a b : Nat} (h : a ≤ U128_MAX) : u128_sat_sub a b = a - b := by
  unfold u128_sat_sub satU U128_MAX at *
  generalize (2 : Nat) ^ 128 = N at *
  split <;> (try split) <;> omega

/-- The fee debt subtracted from equity (`colada.rs:2910`). -/
def feeDebt (a : Account) : Nat := if a.fee_credits < 0 then neg_i128_to_u128 a.fee_credits else 0

/-- Mark-to-market equity, exactly: capital plus haircut profit plus mark gain, minus the whole
    realised loss, the whole mark loss and the fee debt, floored at 0. A loss is never hidden:
    every unit of negative PnL lowers the equity the margin checks see, one for one, until the
    equity is 0. `hm`: the mark PnL is computable (otherwise the Rust, and the model, return
    equity 0). `hfit`: the positive buckets sum to at most `u128::MAX` (below it no saturating
    add fires; conservation keeps capital plus haircut profit within the vault). -/
theorem equity_mtm_exact (e : RiskEngine) (a : Account) (o : Nat) (mark : Int)
    (hm : mark_pnl_for_position a.position_size a.entry_price o = .ok mark)
    (hfit : a.capital + effective_pos_pnl e a.pnl + clamp_pos_i128 mark ≤ U128_MAX) :
    account_equity_mtm_at_oracle e a o =
      a.capital + effective_pos_pnl e a.pnl + clamp_pos_i128 mark
        - (min a.pnl 0).natAbs - (min mark 0).natAbs - feeDebt a := by
  unfold account_equity_mtm_at_oracle
  rw [hm]
  dsimp only
  have h1 := payDebt3_sum (a.capital, effective_pos_pnl e a.pnl, clamp_pos_i128 mark) (min a.pnl 0).natAbs
  generalize payDebt3 (a.capital, effective_pos_pnl e a.pnl, clamp_pos_i128 mark) (min a.pnl 0).natAbs = q at *
  have h2 := payDebt3_sum q (min mark 0).natAbs
  generalize payDebt3 q (min mark 0).natAbs = r at *
  obtain ⟨q1, q2, q3⟩ := q
  obtain ⟨r1, r2, r3⟩ := r
  dsimp only at h1 h2 ⊢
  have e1 : u128_sat_add r1 r2 = r1 + r2 := u128_sat_add_small (by omega)
  rw [e1]
  have e2 : u128_sat_add (r1 + r2) r3 = r1 + r2 + r3 := u128_sat_add_small (by omega)
  rw [e2, u128_sat_sub_small (by omega)]
  unfold feeDebt
  omega

/-- Harness 38 for every value: an account with a computable mark is above maintenance margin
    exactly when its exact equity (`equity_mtm_exact`: losses counted in full) is strictly above
    `maintenance_margin_bps` of its notional. Kani checks this at entry = oracle (mark 0), zero
    fee credits, |position| < 1000, capital < 10 000; here the mark, the fee debt, the position
    and the capital are arbitrary. Hypotheses as in `equity_mtm_exact`. -/
theorem maintenance_margin_uses_full_equity (e : RiskEngine) (a : Account) (o : Nat) (mark : Int)
    (hm : mark_pnl_for_position a.position_size a.entry_price o = .ok mark)
    (hfit : a.capital + effective_pos_pnl e a.pnl + clamp_pos_i128 mark ≤ U128_MAX) :
    is_above_maintenance_margin_mtm e a o = true ↔
      a.capital + effective_pos_pnl e a.pnl + clamp_pos_i128 mark
        - (min a.pnl 0).natAbs - (min mark 0).natAbs - feeDebt a >
      mul_u128 (notionalAt a.position_size o) e.params.maintenance_margin_bps / 10000 := by
  unfold is_above_maintenance_margin_mtm is_above_margin_bps_mtm
  dsimp only
  rw [equity_mtm_exact e a o mark hm hfit]
  simp

/-- A larger loss never raises maintenance equity: two accounts that differ only in a more
    negative PnL (same capital, position, entry, fee credits) — the poorer one has at most the
    equity of the richer one. `hp`: both PnLs are losses (`≤ 0`), so the haircut on profit
    plays no part. -/
theorem equity_mtm_antitone_in_loss (e : RiskEngine) (a : Account) (o : Nat) (mark : Int)
    (p q : Int) (hp : p ≤ 0) (hpq : q ≤ p)
    (hm : mark_pnl_for_position a.position_size a.entry_price o = .ok mark)
    (hfit : a.capital + clamp_pos_i128 mark ≤ U128_MAX) :
    account_equity_mtm_at_oracle e { a with pnl := q } o ≤
      account_equity_mtm_at_oracle e { a with pnl := p } o := by
  have hq : q ≤ 0 := by omega
  have he : ∀ r : Int, r ≤ 0 → effective_pos_pnl e r = 0 := by
    intro r hr; unfold effective_pos_pnl; simp [hr]
  rw [equity_mtm_exact e { a with pnl := q } o mark hm (by simp only [he q hq]; omega),
    equity_mtm_exact e { a with pnl := p } o mark hm (by simp only [he p hp]; omega)]
  simp only [he q hq, he p hp, feeDebt]
  omega

end ColadaEngine.Percolator.Kani.Part1P2b
