/-
  `percolator/tests/kani.rs` harness 96 (`proof_trade_creates_funding_settled_positions`): its
  non-vacuity assertion (the trade succeeds) over the harness's 151 sizes, by kernel evaluation.
-/
import ColadaEngine.Percolator.Kani.FinalFN

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- `true` when the trade of `kani.rs:4719` succeeds for every size `50 + k`, `k < n`. -/
def h96AllOk (n : Nat) : Bool :=
  match h96Setup with
  | some (e, user, lp) => (List.range n).all fun k =>
      match execute_trade 4 NoOpMatcher e lp user 100 1000000 ((50 + k : Nat) : Int) with
      | .ok _ => true
      | .error _ => false
  | none => false

theorem h96_all_ok : h96AllOk 151 = true := by decide +kernel

/-- **Harness 96, whole statement.** On the state the harness builds through the public API, for
    every size in the harness's range `[50, 200]` the trade succeeds (`kani.rs:4722`, checked
    for each of the 151 sizes by the kernel), and after it `canonical_inv` holds, both positions
    are non-zero (`+size`, `−size`) and both accounts are funding-settled (for every size:
    `kani96_inv`). -/
theorem kani96 :
    ∃ e user lp, h96Setup = some (e, user, lp) ∧ CanonInv 4 e ∧
      ∀ size : Int, 50 ≤ size → size ≤ 200 → ∃ e',
        execute_trade 4 NoOpMatcher e lp user 100 1000000 size = .ok e' ∧
        CanonInv 4 e' ∧ (acct e' user).position_size = size ∧
        (acct e' lp).position_size = -size ∧
        (acct e' user).funding_index = e'.funding_index_qpb_e6 ∧
        (acct e' lp).funding_index = e'.funding_index_qpb_e6 := by
  have hall := h96_all_ok
  unfold h96AllOk at hall
  split at hall
  · rename_i e user lp hs
    obtain ⟨e0, u0, l0, hs0, hinv, -⟩ := kani96_inv (size := 0) (e' := e)
    rw [hs] at hs0
    simp only [Option.some.injEq, Prod.mk.injEq] at hs0
    obtain ⟨rfl, rfl, rfl⟩ := hs0
    refine ⟨e, user, lp, hs, hinv, fun size h1 h2 => ?_⟩
    have hk := List.all_eq_true.mp hall (size - 50).toNat
      (List.mem_range.mpr (by omega))
    have hsz : (((50 + (size - 50).toNat : Nat)) : Int) = size := by omega
    rw [hsz] at hk
    split at hk
    · rename_i e' he
      obtain ⟨e1, u1, l1, hs1, -, himp⟩ := kani96_inv (size := size) (e' := e')
      rw [hs] at hs1
      simp only [Option.some.injEq, Prod.mk.injEq] at hs1
      obtain ⟨rfl, rfl, rfl⟩ := hs1
      obtain ⟨hc, hpu, hpl, _, hsu, hsl⟩ := himp he
      exact ⟨e', he, hc, hpu, hpl, hsu, hsl⟩
    · cases hk
  · cases hall

end ColadaEngine.Percolator.Kani.FN
