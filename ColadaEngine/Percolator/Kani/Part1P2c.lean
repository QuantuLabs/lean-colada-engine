/-
  Kani harnesses 1–49 of `percolator/tests/kani.rs` (part P2c): harness 18, funding settlement
  before a position change, over the `Utilities` model (`Local.touch_account`, wt/i), reusing
  the part d lemmas.
-/
import ColadaEngine.Percolator.Kani.Part1d

namespace ColadaEngine.Percolator.Kani.Part1P2c
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani.Part1
set_option autoImplicit false

/-! ## Harness 18 `funding_p4_settle_before_position_change` (`kani.rs:1175`) -/

theorem is_used_lt' {M i : Nat} {e : RiskEngine} (h : Local.is_used M e i = true) : i < M := by
  unfold Local.is_used at h
  split at h
  · cases h
  · omega

/-- After a successful funding settlement (`touch_account`, `colada.rs:2479–2523`), the
    account's funding snapshot equals the global funding index, and the global index is
    unchanged. So the funding accrued up to now has been charged at the position held up to now,
    and a position change that follows pays or earns only the funding accrued AFTER it: no
    account can be charged (or paid) past funding at a size it did not hold. Kani checks this for
    |Δindex| < 1000 and positions < 10 000; here for every index, position and PnL.
    Hypothesis `hM`: part of `RiskEngine.WF` (`accounts.size = M`). -/
theorem touch_account_snapshot {M i : Nat} {e e' : RiskEngine} (hM : e.accounts.size = M)
    (h : Local.touch_account M e i = .ok e') :
    (Local.acc e' i).funding_index = e.funding_index_qpb_e6 ∧
      e'.funding_index_qpb_e6 = e.funding_index_qpb_e6 := by
  unfold Local.touch_account at h
  split at h
  · cases h
  · rename_i hu
    have hi : i < e.accounts.size := by
      have := is_used_lt' (M := M) (e := e) (i := i) (by simpa using hu)
      omega
    unfold Local.settle_account_funding at h
    obtain ⟨df, -, h⟩ := bind_ok h
    obtain ⟨e2, h2, h⟩ := bind_ok h
    have he' := (pure_ok h).symm
    obtain ⟨hs, -⟩ := fundingPay_shape h2
    have h2s : i < e2.accounts.size ∧ e2.funding_index_qpb_e6 = e.funding_index_qpb_e6 := by
      rcases hs with rfl | ⟨np, rfl⟩
      · exact ⟨hi, rfl⟩
      · refine ⟨?_, rfl⟩
        unfold Local.set_pnl Local.modAcc
        simp only [size_setAcc]; exact hi
    subst he'
    refine ⟨?_, h2s.2⟩
    unfold Local.modAcc
    rw [acc_setAcc_self _ _ h2s.1]
