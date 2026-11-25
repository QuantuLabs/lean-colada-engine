/-
  Kani harness 95 (`proof_sequence_deposit_crank_withdraw`, kani.rs:4649): the whole sequence
  for every deposit and every withdrawal the harness admits.
-/
import ColadaEngine.Percolator.Kani.FinalFMd1
import ColadaEngine.Percolator.Kani.FinalFMd2
import ColadaEngine.Percolator.Kani.FinalFMd3
import ColadaEngine.Percolator.Kani.FinalFMd4
import ColadaEngine.Percolator.Kani.FinalFMd5
import ColadaEngine.Percolator.Kani.FinalFMd6
import ColadaEngine.Percolator.Kani.FinalFMd7
import ColadaEngine.Percolator.Kani.FinalFMd8
import ColadaEngine.Percolator.Kani.FinalFMd9
import ColadaEngine.Percolator.Kani.FinalFMd10

namespace ColadaEngine.Percolator.KaniFM
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- Every deposit `1000 < d < 50 000` passes the check (490 kernel-checked chunks). -/
theorem h95Check_all : allFrom (fun x => h95Check x.toNat) 1001 48999 = true :=
  (allFrom_append (m := 4900) (n := 44099) (k := 48999) (lo := 1001) (lo2 := 5901) h95f1
    (allFrom_append (m := 4900) (n := 39199) (k := 44099) (lo := 5901) (lo2 := 10801) h95f2
    (allFrom_append (m := 4900) (n := 34299) (k := 39199) (lo := 10801) (lo2 := 15701) h95f3
    (allFrom_append (m := 4900) (n := 29399) (k := 34299) (lo := 15701) (lo2 := 20601) h95f4
    (allFrom_append (m := 4900) (n := 24499) (k := 29399) (lo := 20601) (lo2 := 25501) h95f5
    (allFrom_append (m := 4900) (n := 19599) (k := 24499) (lo := 25501) (lo2 := 30401) h95f6
    (allFrom_append (m := 4900) (n := 14699) (k := 19599) (lo := 30401) (lo2 := 35301) h95f7
    (allFrom_append (m := 4900) (n := 9799) (k := 14699) (lo := 35301) (lo2 := 40201) h95f8
    (allFrom_append (m := 4900) (n := 4899) (k := 9799) (lo := 40201) (lo2 := 45101) h95f9
    h95f10 (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl)

/-- The engine before the deposit: the canonical invariant and the hypotheses of
    `FD.deposit_canon` (checked once). -/
def h95PreOkOf (S : Option (RiskEngine × Nat)) : Bool :=
  match S with
  | some (e, u) => canonCheck 4 e && flatOk e u
  | none => false

theorem h95PreOkOf_sound {S : Option (RiskEngine × Nat)} (h : h95PreOkOf S = true) :
    ∃ e u, S = some (e, u) ∧ CanonInv 4 e ∧ e.pnl_pos_tot ≤ U128_MAX ∧
      e.pnl_pos_tot + clamp_pos_i128 (acct e u).pnl ≤ U128_MAX ∧
      I128_MIN ≤ (acct e u).pnl ∧ (acct e u).pnl < 2 ^ 127 := by
  cases S with
  | none => cases h
  | some p =>
    obtain ⟨e, u⟩ := p
    unfold h95PreOkOf at h
    rw [Bool.and_eq_true] at h
    obtain ⟨-, hP, hpp, hmin, hw⟩ := flatOk_sound h.2
    exact ⟨e, u, rfl, canonCheck_sound h.1, hP, hpp, hmin, hw⟩

theorem h95PreOk : h95PreOkOf h95Pre = true := by decide +kernel

/-- **Harness 95 holds as stated** (`proof_sequence_deposit_crank_withdraw`, kani.rs:4649), for
    every deposit `1000 < d < 50 000` and every withdrawal `0 < w < d / 2` (the harness's
    `kani::assume`s): the engine built through the public API satisfies the canonical invariant;
    `deposit(user, d, 100)` succeeds and keeps it; `keeper_crank(user, 100, 10^6, 0, false)`
    succeeds and keeps it; `withdraw(user, w, 100, 10^6)` succeeds and keeps it —
    `c_tot + insurance ≤ vault`, exact aggregates, free list, cursors and every account's
    PA1/PA2/PA4 after each step. The deposit and the withdrawal are covered by the general
    lemmas `FD.deposit_canon` and `FD.withdraw_flat_canon` / `KaniFL.withdrawCommit_ok_flat`;
    the crank and the withdrawal's settlement are run by the kernel for each deposit. -/
theorem kani95_sequence_deposit_crank_withdraw {d w : Nat} (hd1 : 1000 < d) (hd2 : d < 50000)
    (hw1 : 0 < w) (hw2 : w < d / 2) :
    ∃ e user, h95Pre = some (e, user) ∧ CanonInv 4 e ∧
      ∃ e1, deposit 4 e user d 100 = .ok e1 ∧ CanonInv 4 e1 ∧
      ∃ out e2, (keeper_crank 4 user 100 1000000 0 false).exec e1 = (.ok out, e2) ∧
        CanonInv 4 e2 ∧
      ∃ e3, withdraw 4 e2 user w 100 1000000 = .ok e3 ∧ CanonInv 4 e3 := by
  have hc : h95CheckOf h95Pre d = true := by
    have := allFrom_sound h95Check_all (d : Int) (by omega) (by omega)
    simpa [h95Check] using this
  obtain ⟨e, user, hp, e1, hd, out, e2, hx, hsv, hfl, hpre⟩ := h95CheckOf_sound hc
  obtain ⟨e0, u0, hp0, hinv0, hP0, hpp0, hmin0, hw0⟩ := h95PreOkOf_sound h95PreOk
  rw [hp] at hp0
  cases hp0
  have hinv1 : CanonInv 4 e1 := FD.deposit_canon hinv0 hP0 hpp0 hmin0 hw0 hd
  have hinv2 : CanonInv 4 e2 := sameView_sound hsv hinv1
  obtain ⟨hpos, hP, hpp, hmin, hw⟩ := flatOk_sound hfl
  obtain ⟨e3p, hwp, hflat3, hcap3⟩ := preOk_sound hpre
  obtain ⟨e3, he3⟩ := KaniFL.withdrawCommit_ok_flat e3p user w 1000000 hflat3 (by omega)
  have hwd : withdraw 4 e2 user w 100 1000000 = .ok e3 := by
    rw [KaniFL.withdraw_eq_pre, hwp]; exact he3
  exact ⟨e, user, hp, hinv0, e1, hd, hinv1, out, e2, hx, hinv2, e3, hwd,
    (FD.withdraw_flat_canon hinv2 hpos hP hpp hmin hw hwd).1⟩

end ColadaEngine.Percolator.KaniFM
