/-
  The hypotheses of `keeper_crank_is_ok` (FinalFK) are met by every engine `RiskEngine::new`
  creates: the first keeper crank on a fresh engine always returns `Ok`.
-/
import ColadaEngine.Percolator.Kani.FinalFK
import ColadaEngine.Percolator.Proofs.Accounts

namespace ColadaEngine.Percolator.Kani.FinalFK
open ColadaEngine.Percolator
set_option autoImplicit false

/-- A fresh engine (`colada.rs:735` `RiskEngine::new`, which runs `sanitize_params`) has the
    liquidation fee capped at 10 000 bps, the crank cursor and the sweep start at slot 0, no
    stored funding rate and every clock at 0. -/
theorem new_facts (M : Nat) (params : RiskParams) (e : RiskEngine) (hM : 0 < M)
    (h : RiskEngine.new M params = some e) :
    e.params.liquidation_fee_bps ≤ 10000 ∧ e.crank_cursor < M ∧ e.sweep_start_idx < M ∧
    e.funding_rate_bps_per_slot_last = 0 ∧ e.current_slot = 0 ∧ e.last_funding_slot = 0 := by
  unfold RiskEngine.new at h
  cases hs : sanitize_params M params with
  | none => rw [hs] at h; cases h
  | some p =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    refine ⟨?_, hM, hM, rfl, rfl, rfl⟩
    unfold sanitize_params at hs
    by_cases h1 : params.maintenance_margin_bps ≤ params.initial_margin_bps
    · by_cases h2 : params.trading_fee_bps ≤ 10000 ∧ params.liquidation_fee_bps ≤ 10000
      · rw [if_neg (Classical.not_not.mpr h1), if_neg (Classical.not_not.mpr h2)] at hs
        simp only [Option.some.injEq] at hs
        subst hs
        dsimp only
        split <;> exact h2.2
      · rw [if_neg (Classical.not_not.mpr h1), if_pos h2] at hs; cases hs
    · rw [if_pos h1] at hs; cases hs

/-- **Non-vacuity of `keeper_crank_is_ok`.** On every engine `RiskEngine::new` returns (any
    parameters of Rust width that pass `sanitize_params`, any `MAX_ACCOUNTS` allowed by the
    compile-time assertion), the keeper crank with a valid oracle, a `u64` slot and a zero rate
    (the harnesses' call) returns `Ok`: the hypotheses of `keeper_crank_is_ok` are all met by a
    fresh engine, so the theorem is not about an empty set of states. -/
theorem keeper_crank_ok_on_new (M : Nat) (params : RiskParams) (e : RiskEngine)
    (hMk : MaxAccountsOk M) (hp : params.WF) (hnew : RiskEngine.new M params = some e)
    (caller now o : Nat) (ap : Bool) (hn : InU 64 now) (ho : ¬(o = 0 ∨ o > MAX_ORACLE_PRICE)) :
    ∃ out e', (keeper_crank M caller now o 0 ap).exec e = (.ok out, e') := by
  have hM : 0 < M := by obtain ⟨k, rfl, _⟩ := hMk; exact Nat.two_pow_pos k
  obtain ⟨hb, hc, -, hr0, hcs, hlf⟩ := new_facts M params e hM hnew
  cases hx : (keeper_crank M caller now o 0 ap).exec e with
  | mk r e' =>
    obtain ⟨out, rfl, -⟩ := keeper_crank_is_ok M caller now o 0 ap hMk e (new_WF hp hnew) hc hb hn
      (by unfold InI; decide) ho (by rw [hcs]; exact Nat.zero_le _) (by rw [hlf]; exact Nat.zero_le _)
      hr0 (by unfold i64_unsigned_abs; exact Nat.zero_le _) r e' hx
    exact ⟨out, e', rfl⟩

end ColadaEngine.Percolator.Kani.FinalFK
