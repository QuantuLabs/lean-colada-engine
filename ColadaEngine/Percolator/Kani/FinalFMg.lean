/-
  Harness 56 (`proof_keeper_crank_charges_elapsed_slots_without_forgiveness`, kani.rs:2699) for
  every state: over the whole `keeper_crank`, the insurance fund grows by exactly the caller's
  maintenance fee `fee_per_slot × (now − last_fee_slot)` when the caller's slot is the only one
  used. Glues the prologue frames to the pieces of `FinalFKf`–`FinalFKh`.
-/
import ColadaEngine.Percolator.Kani.FinalFKh
import ColadaEngine.Percolator.Kani.Part2
import ColadaEngine.Percolator.Kani.Part2Q7c
import ColadaEngine.Percolator.Kani.FinalFKc

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFM
open KaniFK

set_option autoImplicit false

/-- What the crank's prologue keeps: the accounts, the bitmap, the insurance fund, the parameters
    and the crank cursor. -/
def Fr (e0 e : RiskEngine) : Prop :=
  e.accounts = e0.accounts ∧ e.used = e0.used ∧ e.insurance_fund = e0.insurance_fund ∧
    e.params = e0.params ∧ e.crank_cursor = e0.crank_cursor

theorem accrue_Fr (e e1 : RiskEngine) (now o : Nat) (h : accrue_funding e now o = .ok e1) :
    Fr e e1 ∧ e1.current_slot = e.current_slot := by
  unfold accrue_funding at h
  by_cases c1 : now < e.last_funding_slot
  · simp only [c1, ↓reduceIte] at h; cases h
  simp only [c1, ↓reduceIte] at h
  by_cases c2 : u64_sat_sub now e.last_funding_slot = 0
  · simp only [c2, ↓reduceIte] at h; cases h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  simp only [c2, ↓reduceIte] at h
  by_cases c3 : o = 0 ∨ o > MAX_ORACLE_PRICE
  · simp only [c3, ↓reduceIte] at h; cases h
  simp only [c3, ↓reduceIte] at h
  split at h
  · cases h
  by_cases c4 : u64_sat_sub now e.last_funding_slot > FUNDING_MAX_DT
  · simp only [c4, ↓reduceIte] at h
    split at h
    · cases h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    · cases h
  simp only [c4, ↓reduceIte] at h
  split at h
  · cases h
  split at h
  · cases h
  · cases h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem setRate_Fr (e e1 : RiskEngine) (r : Int) (h : set_funding_rate_for_next_interval e r = .ok e1) :
    Fr e e1 ∧ e1.current_slot = e.current_slot := by
  unfold set_funding_rate_for_next_interval at h
  split at h
  · cases h
  · cases h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem Fr_trans {a b c : RiskEngine} (h1 : Fr a b) (h2 : Fr b c) : Fr a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem scm_eq (e e1 : RiskEngine) (now : Nat) (h : set_current_slot_monotonic e now = .ok e1) :
    e1 = { e with current_slot := now } := by
  unfold set_current_slot_monotonic at h
  split at h
  · cases h
  · cases h; rfl

/-- The caller's best-effort fee inside the crank (`colada.rs:1745`) on a used slot: nothing
    when no slot elapsed, otherwise exactly `charge_maintenance` over the elapsed slots. -/
theorem fee_step (M caller now : Nat) (E E1 : RiskEngine) (r : Except RiskError Unit)
    (hc : caller < M) (hu : is_used M E caller = true)
    (h : (tryR (fee_best_effortM M caller now)).exec E = (.ok r, E1)) :
    (u64_sat_sub now (KeeperLocal.acct E caller).last_fee_slot = 0 ∧ E1 = E) ∨
      (u64_sat_sub now (KeeperLocal.acct E caller).last_fee_slot ≠ 0 ∧
        E1 = (charge_maintenance E caller now
          (u64_sat_sub now (KeeperLocal.acct E caller).last_fee_slot)).1) := by
  rw [exec_tryR] at h
  unfold fee_best_effortM at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  have hu' : KeeperLocal.is_used M E caller = true := hu
  have hg : ¬(caller ≥ M ∨ !KeeperLocal.is_used M E caller) := by
    rw [hu']; simp; omega
  unfold KeeperLocal.settle_maintenance_fee_best_effort_for_crank at h
  rw [if_neg hg] at h
  dsimp only at h
  by_cases hd : u64_sat_sub now (KeeperLocal.acct E caller).last_fee_slot = 0
  · left
    rw [if_pos hd, exec_set] at h
    cases h
    exact ⟨hd, rfl⟩
  · right
    rw [if_neg hd, exec_set] at h
    cases h
    exact ⟨hd, rfl⟩

theorem u64_sat_sub_exact {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) : u64_sat_sub a b = a - b := by
  unfold u64_sat_sub satU
  rw [if_neg (by omega), if_neg (by omega)]
  omega

theorem charge_frame2 (e : RiskEngine) (i now dt : Nat) :
    (charge_maintenance e i now dt).1.used = e.used ∧
      (charge_maintenance e i now dt).1.current_slot = e.current_slot ∧
      (KeeperLocal.acct (charge_maintenance e i now dt).1 i).position_size =
        (KeeperLocal.acct e i).position_size := by
  rw [show KeeperLocal.charge_maintenance = charge_maintenance_fee from rfl]
  refine ⟨(charge_maintenance_fee_frame e i now dt).1, ?_,
    (charge_maintenance_fee_keeps e i now dt).2.1⟩
  unfold charge_maintenance_fee
  dsimp only
  split <;> rfl

/-- After the caller's fee, the caller is flat, owes nothing, is charged up to `now`, and the
    insurance fund holds `I + fee_per_slot × (now − last_fee_slot)`: the loop invariant `H56`. -/
theorem H56_after_fee (caller now : Nat) (U : Array Nat) (E E1 : RiskEngine)
    (hsz : caller < E.accounts.size) (hcs : E.current_slot = now) (hU : E.used = U)
    (hpos : (acct E caller).position_size = 0) (hfc : (acct E caller).fee_credits = 0)
    (hlf : (acct E caller).last_fee_slot ≤ now) (hn : now < 2 ^ 64)
    (hdue : E.params.maintenance_fee_per_slot * (now - (acct E caller).last_fee_slot) < 2 ^ 127)
    (hcov : E.params.maintenance_fee_per_slot * (now - (acct E caller).last_fee_slot) ≤
      (acct E caller).capital)
    (hcl : (acct E caller).capital < 2 ^ 128)
    (hins : E.insurance_fund.balance +
      E.params.maintenance_fee_per_slot * (now - (acct E caller).last_fee_slot) < 2 ^ 128)
    (hstep : (u64_sat_sub now (KeeperLocal.acct E caller).last_fee_slot = 0 ∧ E1 = E) ∨
      (u64_sat_sub now (KeeperLocal.acct E caller).last_fee_slot ≠ 0 ∧
        E1 = (charge_maintenance E caller now
          (u64_sat_sub now (KeeperLocal.acct E caller).last_fee_slot)).1)) :
    H56 caller (E.insurance_fund.balance +
      E.params.maintenance_fee_per_slot * (now - (acct E caller).last_fee_slot)) now U E1 := by
  have hdt : u64_sat_sub now (KeeperLocal.acct E caller).last_fee_slot =
      now - (acct E caller).last_fee_slot := u64_sat_sub_exact hlf hn
  rcases hstep with ⟨h0, h1⟩ | ⟨-, h1⟩
  · rw [h1]
    rw [hdt] at h0
    have hL : (acct E caller).last_fee_slot = now := by omega
    rw [h0, Nat.mul_zero, Nat.add_zero]
    refine ⟨⟨rfl, hpos, ?_⟩, hL, hU, hcs⟩
    show (0 : Int) ≤ (acct E caller).fee_credits
    rw [hfc]; exact Int.le_refl 0
  · rw [h1, hdt]
    obtain ⟨-, hl, hi, -, hf, -⟩ :=
      kani56_charge_exact E caller now (now - (acct E caller).last_fee_slot) hsz hfc hdue hcov hcl hins
    obtain ⟨hu', hcs', hp'⟩ := charge_frame2 E caller now (now - (acct E caller).last_fee_slot)
    refine ⟨⟨hi, ?_, ?_⟩, hl, hu'.trans hU, hcs'.trans hcs⟩
    · show (KeeperLocal.acct _ caller).position_size = 0
      rw [hp']; exact hpos
    · show (0 : Int) ≤ (KeeperLocal.acct _ caller).fee_credits
      rw [hf]; exact Int.le_refl 0

/-- **Harness 56's insurance assertion for every state** (`kani.rs:2753`): when the caller's
    slot is the only used one, the caller holds no position and no fee credit, and its fee is
    covered by its capital, every successful `keeper_crank` (colada.rs:1700) moves the insurance
    fund by exactly the caller's maintenance fee `fee_per_slot × (now − last_fee_slot)` — the
    elapsed slots are all charged (nothing forgiven), once (the scan and the dust collection
    move no insurance). For every `MAX_ACCOUNTS`, capital, fee rate, slot, oracle and funding
    rate. Hypotheses: `hc`, `hu`, `hs` — the harness's one account (`add_user` on a new engine,
    kani.rs:2702); `hpos`, `hfc` — it is flat with no fee credit (a fresh account); `hlf` — its
    fee clock is not ahead of `now` (the harness sets it to 0); `hn` — `now` is a `u64`; `hdue`,
    `hcov`, `hcl`, `hins` — the fee fits the `i128`/`u128` arithmetic and is covered by capital
    (the harness: fee ≤ 1 000 against capital 10^6), as in `kani56_charge_exact`; `hcur` — the
    crank cursor is a slot index (`inv_structural` S4). -/
theorem kani56_whole_crank (M caller now o : Nat) (rate : Int) (ap : Bool) (e : RiskEngine)
    (hM : 0 < M) (hc : caller < M) (hu : is_used M e caller = true) (hs : Single M caller e.used)
    (hsz : caller < e.accounts.size)
    (hpos : (acct e caller).position_size = 0) (hfc : (acct e caller).fee_credits = 0)
    (hlf : (acct e caller).last_fee_slot ≤ now) (hn : now < 2 ^ 64)
    (hdue : e.params.maintenance_fee_per_slot * (now - (acct e caller).last_fee_slot) < 2 ^ 127)
    (hcov : e.params.maintenance_fee_per_slot * (now - (acct e caller).last_fee_slot) ≤
      (acct e caller).capital)
    (hcl : (acct e caller).capital < 2 ^ 128)
    (hins : e.insurance_fund.balance +
      e.params.maintenance_fee_per_slot * (now - (acct e caller).last_fee_slot) < 2 ^ 128)
    (hcur : e.crank_cursor < M) :
    ∀ out e', (keeper_crank M caller now o rate ap).exec e = (.ok out, e') →
      e'.insurance_fund.balance = e.insurance_fund.balance +
        e.params.maintenance_fee_per_slot * (now - (acct e caller).last_fee_slot) := by
  intro out e' hx
  unfold keeper_crank at hx
  split at hx
  · rw [exec_bind] at hx; cases hx
  try dsimp only at hx
  obtain ⟨_, e1, h1, hx⟩ := Kani.Q7c.ok_bind hx
  have he1 := scm_eq _ _ _ (Kani.Q7c.liftStep_ok h1)
  subst he1
  have F1 : Fr e { e with current_slot := now } := ⟨rfl, rfl, rfl, rfl, rfl⟩
  try dsimp only at hx
  obtain ⟨_, _, hg, hx⟩ := Kani.Q7c.ok_bind hx
  rw [exec_get] at hg; cases hg
  split at hx
  all_goals first
    | (obtain ⟨_, e2, h2, hx⟩ := Kani.Q7c.ok_bind hx
       rw [exec_set] at h2; cases h2)
    | skip
  all_goals (
    obtain ⟨_, e3, h3, hx⟩ := Kani.Q7c.ok_bind hx
    obtain ⟨F3, S3⟩ := accrue_Fr _ _ _ _ (Kani.Q7c.liftStep_ok h3)
    try dsimp only at F3 S3
    obtain ⟨_, e4, h4, hx⟩ := Kani.Q7c.ok_bind hx
    obtain ⟨F4, S4⟩ := setRate_Fr _ _ _ (Kani.Q7c.liftStep_ok h4)
    have F4' : Fr e e4 := Fr_trans (Fr_trans F1 F3) F4
    have S4' : e4.current_slot = now := S4.trans S3
    clear F3 F4 S3 S4
    try dsimp only at hx
    obtain ⟨_, _, hg, hx⟩ := Kani.Q7c.ok_bind hx
    rw [exec_get] at hg; cases hg
    split at hx
    all_goals first
      | (obtain ⟨_, e5, h5, hx⟩ := Kani.Q7c.ok_bind hx
         rw [exec_set] at h5; cases h5)
      | skip
    all_goals (
      obtain ⟨a5, E5, hg, hx⟩ := Kani.Q7c.ok_bind hx
      rw [exec_get] at hg
      simp only [Prod.mk.injEq, Except.ok.injEq] at hg
      obtain ⟨rfl, hE5⟩ := hg
      have F5 : Fr e E5 := by rw [← hE5]; exact F4'
      have S5 : E5.current_slot = now := by rw [← hE5]; exact S4'
      have hu5 : KeeperLocal.is_used M E5 caller = true := by
        show is_used M E5 caller = true
        rw [is_used_congr F5.2.1]; exact hu
      rw [hE5] at hx
      split at hx
      · obtain ⟨r, e6, h6, hx⟩ := Kani.Q7c.ok_bind hx
        have hA : acct E5 caller = acct e caller := by unfold acct; rw [F5.1]
        have H6 := H56_after_fee caller now e.used E5 e6 (by rw [F5.1]; exact hsz) S5 F5.2.1
          (by rw [hA]; exact hpos) (by rw [hA]; exact hfc) (by rw [hA]; exact hlf) hn
          (by rw [hA, F5.2.2.2.1]; exact hdue) (by rw [hA, F5.2.2.2.1]; exact hcov)
          (by rw [hA]; exact hcl) (by rw [hA, F5.2.2.2.1, F5.2.2.1]; exact hins)
          (fee_step M caller now E5 e6 r hc hu5 h6)
        rw [hA, F5.2.2.2.1, F5.2.2.1] at H6
        refine (show AllPost _ e6 (fun x : RiskEngine => x.insurance_fund.balance =
          e.insurance_fund.balance +
            e.params.maintenance_fee_per_slot * (now - (acct e caller).last_fee_slot)) from ?_) _ _ hx
        have hcc6 : e6.crank_cursor < M := by
          rw [(tryR_fee_frame M caller now E5 e6 r h6).1, F5.2.2.2.2]; exact hcur
        refine AllPost_bind _ _ _ _ (AllPost_pure _ _ _ H6.1.1) (fun cs E7 h7 => ?_)
        simp only [exec_pure, Prod.mk.injEq] at h7
        obtain ⟨-, rfl⟩ := h7
        refine AllPost_get_bind _ _ _ ?_
        refine AllPost_get_bind _ _ _ ?_
        refine AllPost_bind _ _ _ _ (fun r8 E8 h8 =>
          (crank_loop_H56 M now o _ caller _ e.used hM hs M _ e6 H6 (by exact hcc6) r8 E8 h8).1.1)
          (fun sl E8 h8 => ?_)
        have H8 := crank_loop_H56 M now o _ caller _ e.used hM hs M _ e6 H6 (by exact hcc6) _ _ h8
        refine AllPost_modify_bind _ _ _ _ ?_
        refine AllPost_ite _ _ _ _ _ (fun _ => ?_) (fun _ => ?_)
        · refine AllPost_modify_bind _ _ _ _ ?_
          refine AllPost_bind _ _ _ _
            (gc_ins M caller _ now e.used hM hs _ (by exact ⟨H8.1.1, H8.2.2.1, H8.2.2.2, H8.2.1⟩))
            (fun g E9 h9 => ?_)
          refine AllPost_get_bind _ _ _ ?_
          exact AllPost_pure _ _ _
            (gc_ins M caller _ now e.used hM hs _ (by exact ⟨H8.1.1, H8.2.2.1, H8.2.2.2, H8.2.1⟩) _ _ h9)
        · refine AllPost_bind _ _ _ _
            (gc_ins M caller _ now e.used hM hs _ (by exact ⟨H8.1.1, H8.2.2.1, H8.2.2.2, H8.2.1⟩))
            (fun g E9 h9 => ?_)
          refine AllPost_get_bind _ _ _ ?_
          exact AllPost_pure _ _ _
            (gc_ins M caller _ now e.used hM hs _ (by exact ⟨H8.1.1, H8.2.2.1, H8.2.2.2, H8.2.1⟩) _ _ h9)
      · rename_i hnc
        exact absurd ⟨hc, hu5⟩ hnc))

end KaniFM
end ColadaEngine.Percolator
