/-
  Harness 56 (`proof_keeper_crank_charges_elapsed_slots_without_forgiveness`, kani.rs:2699),
  loop and dust-collection steps: with the caller's slot the only one set in the bitmap, the
  scanning loop and `garbage_collect_dust` move no insurance.
-/
import ColadaEngine.Percolator.Kani.FinalFKg

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniFK

set_option autoImplicit false

/-- Every slot of the slab other than `caller` has its bit clear in `U`, in the form the crank
    tests it (`colada.rs:1771`, `:1585`: `used[idx >> 6] & (1 << (idx & 63))`). -/
def Single (M caller : Nat) (U : Array Nat) : Prop :=
  ∀ j, j < M → j ≠ caller → ∀ w, U[j >>> 6]? = some w → w &&& u64_bit (j &&& 63) = 0

theorem usedWord_some (b : Nat) (E E1 : RiskEngine) (w : Nat)
    (h : (usedWord b).exec E = (.ok w, E1)) : E1 = E ∧ E.used[b]? = some w := by
  unfold usedWord at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  split at h
  · rename_i w' hw; rw [exec_pure] at h; cases h; exact ⟨rfl, hw⟩
  · cases h

attribute [local irreducible] crank_visit in
/-- The scanning loop (`colada.rs:1765–1876`) keeps `H56` for the caller's slot when it is the
    only slot set in the bitmap: it only ever visits that slot. -/
theorem crank_loop_H56 (M now o : Nat) (fra : Bool) (caller I : Nat) (U : Array Nat) (hM : 0 < M)
    (hs : Single M caller U) :
    ∀ fuel (s : CrankLoop) (E : RiskEngine), H56 caller I now U E → s.idx < M →
      AllPost (crank_loop M now o fra fuel s) E (H56 caller I now U) := by
  intro fuel
  induction fuel with
  | zero => intro s E hE _; exact AllPost_pure _ _ _ hE
  | succ fuel ih =>
    intro s E hE hi
    simp only [crank_loop]
    refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ hE) (fun _ => ?_)
    refine AllPost_bind _ _ _ _ (AllPost_usedWord _ _ _ hE) ?_
    intro w E1 hw
    obtain ⟨rfl, hw'⟩ := usedWord_some _ _ _ _ hw
    have hrest : ∀ (s2 : CrankLoop) E2, H56 caller I now U E2 →
        AllPost (do
          let __do_lift ← get
          if (s.idx + 1) &&& ACCOUNT_IDX_MASK M = __do_lift.sweep_start_idx ∧ s2.slots_scanned > 0 then
            pure { s2 with idx := (s.idx + 1) &&& ACCOUNT_IDX_MASK M, sweep_complete := true }
          else crank_loop M now o fra fuel { s2 with idx := (s.idx + 1) &&& ACCOUNT_IDX_MASK M })
          E2 (H56 caller I now U) := by
      intro s2 E2 h2
      refine AllPost_get_bind _ _ _ ?_
      refine AllPost_ite _ _ _ _ _ (fun _ => AllPost_pure _ _ _ h2) (fun _ => ?_)
      exact ih _ _ h2 (mask_lt _ _ hM)
    split
    · rename_i hbit
      have hc : s.idx = caller := by
        by_cases hne : s.idx = caller
        · exact hne
        · exact absurd (hs _ hi hne w (by rw [← hE.2.2.1]; exact hw')) hbit
      refine AllPost_bind_post _ _ _ _ (hc ▸ crank_visit_H56 M caller now o fra _ I U E1 hE) ?_
      intro s2 E2 h2
      exact hrest s2 E2 h2
    · exact hrest { s with slots_scanned := s.slots_scanned + 1 } E1 hE

/-- What the dust scan keeps when only the charged caller is used. -/
def Hg (caller I now : Nat) (U : Array Nat) (e : RiskEngine) : Prop :=
  e.insurance_fund.balance = I ∧ e.used = U ∧ e.current_slot = now ∧
    (KeeperLocal.acct e caller).last_fee_slot = now

theorem gc_settle_noop (M caller I now : Nat) (U : Array Nat) (e e' : RiskEngine) (q : Nat)
    (h : Hg caller I now U e)
    (he : KeeperLocal.settle_maintenance_fee_best_effort_for_crank M e caller e.current_slot = .ok (e', q)) :
    e' = e := by
  unfold KeeperLocal.settle_maintenance_fee_best_effort_for_crank at he
  split at he
  · cases he
  · dsimp only at he
    rw [h.2.2.2, h.2.2.1, if_pos (by unfold u64_sat_sub satU; simp)] at he
    cases he; rfl

/-- The dust scan (`colada.rs:1578–1634`) keeps `Hg` when the caller is the only slot set: it
    settles the caller's fee over 0 slots and may write off its funding snapshot and negative
    PnL, none of which moves insurance. -/
theorem gc_scan_Hg (M start caller I now : Nat) (U : Array Nat) (hM : 0 < M) (hs : Single M caller U)
    (l : List Nat) : ∀ (acc : List Nat) (E : RiskEngine), Hg caller I now U E →
      AllPost (KeeperLocal.gc_scan M start l acc) E (Hg caller I now U) := by
  induction l with
  | nil => intro acc E hE; exact AllPost_pure _ _ _ hE
  | cons offset rest ih =>
    intro acc E hE
    have hi : (start + offset) &&& ACCOUNT_IDX_MASK M < M := mask_lt _ _ hM
    simp only [KeeperLocal.gc_scan]
    split
    · exact AllPost_pure _ _ _ hE
    refine AllPost_bind _ _ _ _ (AllPost_usedWord _ _ _ hE) ?_
    intro w E1 hw
    obtain ⟨rfl, hw'⟩ := usedWord_some _ _ _ _ hw
    split
    · exact ih _ _ hE
    rename_i hbit
    have hc : (start + offset) &&& ACCOUNT_IDX_MASK M = caller := by
      by_cases hne : (start + offset) &&& ACCOUNT_IDX_MASK M = caller
      · exact hne
      · exact absurd (hs _ hi hne w (by rw [← hE.2.1]; exact hw')) hbit
    rw [hc]
    refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ hE) ?_
    intro a E2 h2
    split
    · exact ih _ _ h2
    refine AllPost_get_bind _ _ _ ?_
    have tail : ∀ E4, Hg caller I now U E4 → AllPost (do
        let a ← accountAt caller
        if (!KeeperLocal.isDust a) = true then KeeperLocal.gc_scan M start rest acc
        else do
          let e ← get
          if (KeeperLocal.acct e caller).funding_index ≠ e.funding_index_qpb_e6 then
            set (KeeperLocal.setAcct e caller { KeeperLocal.acct e caller with funding_index := e.funding_index_qpb_e6 })
          let e ← get
          if (KeeperLocal.acct e caller).pnl < 0 then set (KeeperLocal.set_pnl e caller 0)
          KeeperLocal.gc_scan M start rest (acc ++ [caller])) E4 (Hg caller I now U) := by
      intro E4 h4
      refine AllPost_bind_post _ _ _ _ (AllPost_accountAt _ _ _ h4) ?_
      intro a E5 h5
      split
      · exact ih _ _ h5
      refine AllPost_get_bind _ _ _ ?_
      have hpnl : ∀ E6, Hg caller I now U E6 → AllPost (do
          let e ← get
          if (KeeperLocal.acct e caller).pnl < 0 then set (KeeperLocal.set_pnl e caller 0)
          KeeperLocal.gc_scan M start rest (acc ++ [caller])) E6 (Hg caller I now U) := by
        intro E6 h6
        refine AllPost_get_bind _ _ _ ?_
        split
        · have h7 : Hg caller I now U (KeeperLocal.set_pnl E6 caller 0) :=
            ⟨h6.1, h6.2.1, h6.2.2.1, (LF_set_pnl _ _ _).trans h6.2.2.2⟩
          refine AllPost_set_bind _ _ _ _ h7 ?_
          exact ih _ _ h7
        · exact ih _ _ h6
      split
      · have h6 : Hg caller I now U
            (KeeperLocal.setAcct E5 caller { KeeperLocal.acct E5 caller with funding_index := E5.funding_index_qpb_e6 }) :=
          ⟨h5.1, h5.2.1, h5.2.2.1,
            (LF_setAcct E5 caller { KeeperLocal.acct E5 caller with funding_index := E5.funding_index_qpb_e6 } rfl).trans h5.2.2.2⟩
        refine AllPost_set_bind _ _ _ _ h6 ?_
        exact hpnl _ h6
      · exact hpnl _ h5
    split
    · rename_i e' p heq
      have hX : e' = E2 := gc_settle_noop M caller I now U E2 e' p h2 heq
      subst hX
      refine AllPost_set_bind _ _ _ _ h2 ?_
      exact tail _ h2
    · exact tail _ h2

theorem foldl_free_ins (l : List Nat) : ∀ e : RiskEngine,
    (l.foldl KeeperLocal.free_slot e).insurance_fund.balance = e.insurance_fund.balance := by
  induction l with
  | nil => intro e; rfl
  | cons i rest ih => intro e; rw [List.foldl_cons, ih]; rfl

/-- `KeeperLocal.garbage_collect_dust` (`colada.rs:1568`) moves no insurance when the charged caller is the
    only slot set in the bitmap. -/
theorem gc_ins (M caller I now : Nat) (U : Array Nat) (hM : 0 < M) (hs : Single M caller U)
    (E : RiskEngine) (hE : Hg caller I now U E) :
    AllPost (KeeperLocal.garbage_collect_dust M) E (fun e' => e'.insurance_fund.balance = I) := by
  unfold KeeperLocal.garbage_collect_dust
  refine AllPost_get_bind _ _ _ ?_
  refine AllPost_bind_post _ _ _ _
    (fun r e' hx => (gc_scan_Hg M E.gc_cursor caller I now U hM hs _ [] E hE r e' hx).1) ?_
  intro l E1 h1
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_modify_bind _ _ _ _ ?_
  refine AllPost_pure _ _ _ ?_
  rw [foldl_free_ins]; exact h1

end KaniFK

end ColadaEngine.Percolator
