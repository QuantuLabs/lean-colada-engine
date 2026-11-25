/-
  The partial oracle close `oracle_close_position_slice_core` (colada.rs:2056) keeps Kani's
  `canonical_inv` (`CanonInv`) for every state: the step of `liquidate_at_oracle` (colada.rs:2242)
  that closes part of a position.
-/
import ColadaEngine.Percolator.Proofs.LiqCanon2

namespace ColadaEngine.Percolator.FR
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.FS

/-- `colada.rs:2088–2097`: the mark PnL the partial oracle close realizes on `c` units of account
    `idx`'s position at price `o` (`(oracle − entry) × c / 10^6` for a long, the opposite for a
    short, checked); when that overflows, a loss of all the account's capital. -/
def sliceMark (e : RiskEngine) (idx o c : Nat) : Int :=
  let pos := (acct e idx).position_size
  let entry := (acct e idx).entry_price
  let diff : Int := if pos > 0 then i128_sat_sub o entry else i128_sat_sub entry o
  match (i128_checked_mul diff c).bind (fun v => i128_checked_div v 1000000) with
  | some p => p
  | none => -u128_to_i128_clamped (acct e idx).capital

/-- **The partial oracle close keeps the canonical invariant** (`oracle_close_position_slice_core`,
    colada.rs:2056), for every state, position, PnL, price and closed size `c` strictly inside the
    position: the mark on `c` units is realized into PnL, the position shrinks by exactly `c` toward 0
    (same side, same entry), open interest and the LP aggregates move by exactly that, then the loss
    is paid or written off or the matured profit converted. No money is created, every aggregate
    stays exact, the reserve stays 0, the PnL ends nonnegative and every other account is untouched.
    Hypotheses: `hc0`, `hc` — `0 < c < |pos|` (`liquidate_at_oracle` calls the slice only with
    `close_abs ≠ 0` and `is_full_close = false`, i.e. `close_abs ≠ |pos|`, and
    `compute_liquidation_close_amount` returns `close_abs ≤ |pos|`, colada.rs:1946); `hpw` — the
    position is an `i128` (`RiskEngine.WF`); `hres`, `hroom` — as for the full close. -/
theorem slice_core_canon {M : Nat} {e e' : RiskEngine} {idx o c : Nat} {r : ClosedOutcome}
    (hinv : CanonInv M e) (hu : is_used M e idx = true) (hc0 : 0 < c)
    (hc : c < (acct e idx).position_size.natAbs)
    (hpw : (acct e idx).position_size.natAbs < 2 ^ 127)
    (hres : (acct e idx).reserved_pnl = 0) (hroom : CloseRoom e idx (sliceMark e idx o c))
    (h : (oracle_close_position_slice_core M idx o c).exec e = (.ok r, e')) :
    CanonInv M e' ∧ e'.used = e.used ∧ (acct e' idx).reserved_pnl = 0 ∧
      (acct e' idx).position_size.natAbs + c = (acct e idx).position_size.natAbs ∧
      0 ≤ (acct e' idx).pnl ∧ (acct e' idx).pnl < 2 ^ 127 ∧
      (∀ j, j ≠ idx → acct e' j = acct e j) ∧ r.position_was_closed = true := by
  have hsz : idx < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  have hpm : (acct e idx).position_size ≠ I128_MIN := (hinv.2.2 idx hu).2.2.1
  have habs : (saturating_abs_i128 (acct e idx).position_size).toNat = (acct e idx).position_size.natAbs :=
    TradeInv.sat_abs_toNat hpm
  unfold oracle_close_position_slice_core at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  rw [keeper_acct_copy_eq, keeper_set_pnl_copy_eq, keeper_setAcct_copy_eq] at h
  simp only [habs] at h
  have hg1 : ¬ (c = 0 ∨ (acct e idx).position_size.natAbs = 0) := by omega
  have hg2 : ¬ c ≥ (acct e idx).position_size.natAbs := by omega
  simp only [hg1, hg2, ↓reduceIte] at h
  unfold CloseRoom at hroom
  cases hm : (i128_checked_mul (if (acct e idx).position_size > 0 then i128_sat_sub (o : Int) ((acct e idx).entry_price : Int)
      else i128_sat_sub ((acct e idx).entry_price : Int) (o : Int)) (c : Int)).bind (fun v => i128_checked_div v 1000000)
  case' some mk =>
    have hmkv : sliceMark e idx o c = mk := by unfold sliceMark; dsimp only; rw [hm]
    simp only [hm] at h
    rw [hmkv] at hroom
  case' none =>
    have hmkv : sliceMark e idx o c = -u128_to_i128_clamped (acct e idx).capital := by
      unfold sliceMark; dsimp only; rw [hm]
    simp only [hm] at h
    rw [hmkv] at hroom
    generalize -u128_to_i128_clamped (acct e idx).capital = mk at h hroom
  all_goals
    generalize hnp : i128_sat_add (acct e idx).pnl mk = np at h hroom
    generalize hq : (if (acct e idx).position_size > 0 then ((u128_sat_sub (acct e idx).position_size.natAbs c : Nat) : Int)
      else -((u128_sat_sub (acct e idx).position_size.natAbs c : Nat) : Int)) = q at h
    have hqa : q.natAbs + c = (acct e idx).position_size.natAbs ∧ q ≠ I128_MIN := by
      rw [← hq, u128_sat_sub_eq (by unfold U128_MAX; omega)]
      unfold I128_MIN; split <;> omega
    have hnpr := sat_add_range (acct e idx).pnl mk
    rw [hnp] at hnpr
    have hroom0 : PnlPosRoom e := by unfold PnlPosRoom; omega
    have hle0 : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot :=
      hinv.1.1.2.1 ▸ le_slotSum M e idx (fun a => clamp_pos_i128 a.pnl) hu
    have hppt := set_pnl_ppt (idx := idx) (np := np) (by unfold U128_MAX; omega) hle0
    have hc1 : CanonBut M (set_pnl e idx np) idx :=
      pnlWrite_canonBut (canonBut_of_canon hinv hu) hu hroom0
        (Or.inr ⟨np, ⟨by unfold I128_MIN at hnpr; simpa using hnpr.1, by simpa using hnpr.2⟩,
          by rw [local_set_pnl_copy_eq]⟩)
    have ha1 : acct (set_pnl e idx np) idx = { acct e idx with pnl := np } := acct_set_pnl_self e idx np hsz
    have hu1 : is_used M (set_pnl e idx np) idx = true := hu
    have hO1 : ∀ j, j ≠ idx → acct (set_pnl e idx np) j = acct e j := fun j hj => by
      unfold set_pnl; dsimp only; rw [acct_setAcct_ne _ _ _ _ hj]; rfl
    generalize hE1 : set_pnl e idx np = E1 at h hc1 ha1 hu1 hppt hO1
    have hpe1 : (acct E1 idx).position_size = (acct e idx).position_size := by rw [ha1]
    generalize hE2 : setAcct E1 idx { acct E1 idx with position_size := q } = E2 at h
    obtain ⟨_, s1, hs1, h⟩ := Kani.Q7c.ok_bind h
    rw [exec_set] at hs1; cases hs1
    obtain ⟨oi, s2, hs2, h⟩ := Kani.Q7c.ok_bind h
    unfold someOr at hs2
    split at hs2
    · rename_i a hoi
      rw [exec_pure] at hs2
      simp only [Prod.mk.injEq, Except.ok.injEq] at hs2
      obtain ⟨h1, h2⟩ := hs2
      subst h2; subst h1
      have hoi' := chkU_some hoi
      obtain ⟨_, s3, hs3, h⟩ := Kani.Q7c.ok_bind h
      rw [exec_set] at hs3; cases hs3
      generalize hE3 : { E2 with total_open_interest := a } = E3 at h
      have hszE1 : idx < E1.accounts.size := hc1.1.2.2.2.1 ▸ is_used_lt hu1
      have ha3' : acct E3 idx = { acct E1 idx with position_size := q } := by
        rw [← hE3, ← hE2]; exact acct_setAcct_same hszE1
      by_cases hlp : (acct E3 idx).is_lp = true
      · simp only [hlp, ↓reduceIte] at h
        have hlp1 : (acct E1 idx).is_lp = true := by
          rw [ha3'] at hlp; simpa [Account.is_lp] using hlp
        obtain ⟨n, s5, hs5, h⟩ := Kani.Q7c.ok_bind h
        unfold someOr at hs5
        split at hs5
        · rename_i n' hn
          rw [exec_pure] at hs5
          simp only [Prod.mk.injEq, Except.ok.injEq] at hs5
          obtain ⟨h1, h2⟩ := hs5
          subst h2; subst h1
          have hn' : n' = E2.net_lp_pos - (acct e idx).position_size + q := by
            cases hx : i128_checked_sub E2.net_lp_pos (acct e idx).position_size with
            | none => rw [hx] at hn; cases hn
            | some v =>
              rw [hx] at hn
              have h1 := i128_checked_sub_some hx
              have h3 := i128_checked_add_some (show i128_checked_add v (acct E3 idx).position_size = some n' from hn)
              rw [ha3'] at h3
              rw [h3, h1]
          obtain ⟨_, s6, hs6, h⟩ := Kani.Q7c.ok_bind h
          rw [exec_set] at hs6
          simp only [Prod.mk.injEq] at hs6
          obtain ⟨-, hT6⟩ := hs6
          obtain ⟨e1, s7, hs7, h⟩ := Kani.Q7c.ok_bind h
          rw [exec_get] at hs7
          simp only [Prod.mk.injEq, Except.ok.injEq] at hs7
          obtain ⟨h1, h2⟩ := hs7
          subst h2; subst h1
          obtain ⟨sv, s8, hs8, h⟩ := Kani.Q7c.ok_bind h
          unfold someOr at hs8
          split at hs8
          · rename_i sv' hsv
            rw [exec_pure] at hs8
            simp only [Prod.mk.injEq, Except.ok.injEq] at hs8
            obtain ⟨h1, h2⟩ := hs8
            subst h2; subst h1
            have hsv' := chkU_some hsv
            obtain ⟨_, s9, hs9, h⟩ := Kani.Q7c.ok_bind h
            rw [exec_set] at hs9
            simp only [Prod.mk.injEq] at hs9
            obtain ⟨-, hT9⟩ := hs9
            obtain ⟨_, s4, hs4, h⟩ := Kani.Q7c.ok_bind h
            have hw4 := Kani.Q7c.liftStep_ok hs4
            rw [exec_bind, exec_get] at h
            dsimp only at h
            obtain ⟨hcb3, ha3, hO3⟩ := pos_writes_canonBut (E := s9) (q := q)
              (en := (acct E1 idx).entry_price) (k := c) hc1 hu1 hqa.2
              (by rw [hpe1]; exact hqa.1) (by rw [← hT9, ← hT6, ← hE2]) (by rw [← hT9, ← hT6, ← hE2]; rfl)
              (by rw [← hT9, ← hT6, ← hE2]; rfl) (by rw [← hT9, ← hT6, ← hE2]; rfl)
              (by rw [← hT9, ← hT6, ← hE2]; rfl) (by rw [← hT9, ← hT6, ← hE2]; rfl)
              (by rw [← hT9, ← hT6]; rw [← hE2] at hoi'; simp only [setAcct] at hoi' ⊢; omega)
              (by rw [hlp1, hpe1]; simp only [ite_true]; rw [← hT9, ← hT6]; rw [hn', ← hE2]
                  simp only [setAcct]; omega)
              (by rw [hlp1]; simp only [ite_true]; rw [← hT9]; rw [← hT6] at hsv' ⊢; rw [← hE2] at hsv' ⊢
                  simp only [setAcct] at hsv' ⊢; omega)
              (by rw [← hT9, ← hT6, ← hE2]; rfl) (by rw [← hT9, ← hT6, ← hE2]; rfl)
              (by rw [← hT9, ← hT6, ← hE2]; rfl) (by rw [← hT9, ← hT6, ← hE2]; rfl)
              (by rw [← hT9, ← hT6, ← hE2]; rfl) (by rw [← hT9, ← hT6, ← hE2]; rfl)
              (by rw [← hT9, ← hT6, ← hE2]; rfl) (by rw [← hT9, ← hT6, ← hE2]; rfl)
            have hu3 : is_used M s9 idx = true := by rw [← hT9, ← hT6, ← hE2]; exact hu1
            have hp3 : (acct s9 idx).pnl = np := by rw [ha3]; show (acct E1 idx).pnl = np; rw [ha1]
            have hres3 : (acct s9 idx).reserved_pnl = 0 := by
              rw [ha3]; show (acct E1 idx).reserved_pnl = 0; rw [ha1]; exact hres
            have hP3 : PnlPosRoom s9 := by
              have : s9.pnl_pos_tot = E1.pnl_pos_tot := by rw [← hT9, ← hT6, ← hE2]; rfl
              unfold PnlPosRoom; rw [this]; omega
            obtain ⟨hcan, hU6, hR6, hP6, hnn6, hw6, hO6⟩ := warm_tail hcb3 hu3 hres3 hP3
              (by rw [hp3]; exact hnpr.1) (by rw [hp3]; exact hnpr.2) hw4
            have hn6 : ¬ (acct s4 idx).pnl < 0 := by omega
            simp only [hn6, ↓reduceIte] at h
            rw [exec_bind, exec_get] at h
            dsimp only at h
            rw [exec_pure] at h
            simp only [Prod.mk.injEq, Except.ok.injEq] at h
            obtain ⟨hr, he⟩ := h
            subst he; subst hr
            refine ⟨hcan, ?_, hR6, ?_, hnn6, hw6, fun j hj => ?_, rfl⟩
            · rw [hU6, ← hT9, ← hT6, ← hE2, ← hE1]; rfl
            · rw [hP6, ha3]; exact hqa.1
            · rw [hO6 j hj, hO3 j hj, hO1 j hj]
          · cases hs8
        · cases hs5
      · simp only [hlp, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, s4, hs4, h⟩ := Kani.Q7c.ok_bind h
        have hw4 := Kani.Q7c.liftStep_ok hs4
        rw [exec_bind, exec_get] at h
        dsimp only at h
        have hlp1 : (acct E1 idx).is_lp = false := by
          rw [ha3'] at hlp; simpa [Account.is_lp] using hlp
        obtain ⟨hcb3, ha3, hO3⟩ := pos_writes_canonBut (E := E3) (q := q)
          (en := (acct E1 idx).entry_price) (k := c) hc1 hu1 hqa.2
          (by rw [hpe1]; exact hqa.1) (by rw [← hE3, ← hE2]) (by rw [← hE3, ← hE2]; rfl)
          (by rw [← hE3, ← hE2]; rfl) (by rw [← hE3, ← hE2]; rfl) (by rw [← hE3, ← hE2]; rfl)
          (by rw [← hE3, ← hE2]; rfl)
          (by rw [← hE3]; rw [← hE2] at hoi'; simp only [setAcct] at hoi' ⊢; omega)
          (by rw [hlp1, ← hE3, ← hE2]; simp; rfl) (by rw [hlp1, ← hE3, ← hE2]; simp; rfl)
          (by rw [← hE3, ← hE2]; rfl) (by rw [← hE3, ← hE2]; rfl) (by rw [← hE3, ← hE2]; rfl)
          (by rw [← hE3, ← hE2]; rfl) (by rw [← hE3, ← hE2]; rfl) (by rw [← hE3, ← hE2]; rfl)
          (by rw [← hE3, ← hE2]; rfl) (by rw [← hE3, ← hE2]; rfl)
        have hu3 : is_used M E3 idx = true := by rw [← hE3, ← hE2]; exact hu1
        have hp3 : (acct E3 idx).pnl = np := by rw [ha3']; show (acct E1 idx).pnl = np; rw [ha1]
        have hres3 : (acct E3 idx).reserved_pnl = 0 := by
          rw [ha3']; show (acct E1 idx).reserved_pnl = 0; rw [ha1]; exact hres
        have hP3 : PnlPosRoom E3 := by
          have : E3.pnl_pos_tot = E1.pnl_pos_tot := by rw [← hE3, ← hE2]; rfl
          unfold PnlPosRoom; rw [this]; omega
        obtain ⟨hcan, hU6, hR6, hP6, hnn6, hw6, hO6⟩ := warm_tail hcb3 hu3 hres3 hP3
          (by rw [hp3]; exact hnpr.1) (by rw [hp3]; exact hnpr.2) hw4
        have hn6 : ¬ (acct s4 idx).pnl < 0 := by omega
        simp only [hn6, ↓reduceIte] at h
        rw [exec_bind, exec_get] at h
        dsimp only at h
        rw [exec_pure] at h
        simp only [Prod.mk.injEq, Except.ok.injEq] at h
        obtain ⟨hr, he⟩ := h
        subst he; subst hr
        refine ⟨hcan, ?_, hR6, ?_, hnn6, hw6, fun j hj => ?_, rfl⟩
        · rw [hU6, ← hE3, ← hE2, ← hE1]; rfl
        · rw [hP6, ha3]; exact hqa.1
        · rw [hO6 j hj, hO3 j hj, hO1 j hj]
    · cases hs2
end ColadaEngine.Percolator.FR
