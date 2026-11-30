/-
  Headline theorems on the extracted `sampled_floor_usdc` of `oracle::caps`, from
  `Interface.OracleCapsSampled`: the conversion is the stated quotient exactly when its four
  conditions hold, and each refusal comes with its condition.
-/
module
public import Interface.OracleCapsSampled
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.OracleCapsSampled
open Interface Interface.OracleCapsSampled RealSpec.OracleCaps

/-- `sampled_floor_usdc` converts a floor `F` at a lower price `L` (Q64) with `d` quote decimals
    into `⌊F · L · 10^6 / (10^d · 2^64)⌋` when `d ≤ 18`, `L ≠ 0`, `F · L · 10^6 < 2^256` and
    `⌊F · L · 10^6 / 10^d⌋ < 2^192`; it never panics. -/
theorem sampled_floor_usdc_converts {m : Model} (h : Refines m) (floor lower : Std.U128)
    (d : Std.U8) (hd : d.val ≤ 18) (hl : lower.val ≠ 0)
    (h256 : floor.val * lower.val * 1000000 < 2 ^ 256)
    (h192 : floor.val * lower.val * 1000000 / 10 ^ d.val < 2 ^ 192) :
    ∃ v, m.sampled_floor_usdc floor lower d = ok (.Ok v) ∧
      v.val = floor.val * lower.val * 1000000 / (10 ^ d.val * 2 ^ 64) := by
  have hs : sampledFloorUsdc floor.val lower.val d.val =
      some (floor.val * lower.val * 1000000 / 10 ^ d.val / 2 ^ 64) := by
    unfold sampledFloorUsdc
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  obtain ⟨v, hv, hvv⟩ := (h.sampled_floor_usdc floor lower d).spec_ok (by rw [hs]; rfl)
  exact ⟨v, hv, by rw [hvv, Nat.div_div_eq_div_mul]⟩

/-- `sampled_floor_usdc` refuses with `InvalidAccountData` when `d > 18`, `L = 0`,
    `F · L · 10^6 ≥ 2^256` or `⌊F · L · 10^6 / 10^d⌋ ≥ 2^192`; it never panics. -/
theorem sampled_floor_usdc_refuses {m : Model} (h : Refines m) (floor lower : Std.U128)
    (d : Std.U8)
    (hout : 18 < d.val ∨ lower.val = 0 ∨ 2 ^ 256 ≤ floor.val * lower.val * 1000000 ∨
      2 ^ 192 ≤ floor.val * lower.val * 1000000 / 10 ^ d.val) :
    ∃ e, m.sampled_floor_usdc floor lower d = ok (.Err e) ∧
      m.code e = Interface.OracleCaps.INVALID_ACCOUNT_DATA := by
  have hs := (sampledFloorUsdc_none_iff floor.val lower.val d.val).mpr hout
  exact (h.sampled_floor_usdc floor lower d).spec_err (by rw [hs]; rfl)

/-- At six quote decimals and the unit price `L = 2^64`, an accepted conversion is the floor
    itself. -/
theorem sampled_floor_usdc_unit {m : Model} (h : Refines m) {floor lower : Std.U128}
    {d : Std.U8} (hl : lower.val = 2 ^ 64) (hd : d.val = 6) {v : Std.U128}
    (hx : m.sampled_floor_usdc floor lower d = ok (.Ok v)) : v.val = floor.val := by
  have e := (h.sampled_floor_usdc floor lower d).ok_spec hx
  have hs : sampledFloorUsdc floor.val lower.val d.val = some v.val := by
    generalize sampledFloorUsdc floor.val lower.val d.val = o at e ⊢
    cases o with
    | none => cases e
    | some w =>
      simp only [Interface.OracleCaps.orBad, Except.ok.injEq] at e
      rw [e]
  rw [hl, hd] at hs
  exact sampledFloorUsdc_unit hs

end Headline.OracleCapsSampled
