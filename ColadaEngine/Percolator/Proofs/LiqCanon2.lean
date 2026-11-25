/-
  The full oracle close `oracle_close_position_core` (colada.rs:2162) keeps Kani's
  `canonical_inv` (`CanonInv`) for every state: the step of `liquidate_at_oracle` (colada.rs:2242)
  that closes a whole position, and its fallback close.
-/
import ColadaEngine.Percolator.Proofs.LiqCanon

namespace ColadaEngine.Percolator.FR
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.FS

/-- A saturating `i128` addition (`i128::saturating_add`) lands in the `i128` range. -/
theorem sat_add_range (a b : Int) : I128_MIN ≤ i128_sat_add a b ∧ i128_sat_add a b < 2 ^ 127 := by
  unfold i128_sat_add satI I128_MIN
  split
  · constructor <;> decide
  · split <;> constructor <;> omega

/-- `set_pnl` moves `pnl_pos_tot` by exactly the change of the account's positive PnL when the
    aggregate plus the new positive part fits a `u128` and covers the old positive part. -/
theorem set_pnl_ppt {e : RiskEngine} {idx : Nat} {np : Int}
    (hno : e.pnl_pos_tot + clamp_pos_i128 np ≤ U128_MAX)
    (hle : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot) :
    (set_pnl e idx np).pnl_pos_tot + clamp_pos_i128 (acct e idx).pnl =
      e.pnl_pos_tot + clamp_pos_i128 np := by
  show u128_sat_sub (u128_sat_add e.pnl_pos_tot (if np > 0 then np.toNat else 0))
      (if (acct e idx).pnl > 0 then (acct e idx).pnl.toNat else 0) + clamp_pos_i128 (acct e idx).pnl
    = e.pnl_pos_tot + clamp_pos_i128 np
  unfold clamp_pos_i128 at *
  rw [u128_sat_add_eq hno, u128_sat_sub_eq (by unfold Percolator.U128_MAX at *; omega)]
  omega

/-- `colada.rs:2177–2181`: the mark PnL the full oracle close realizes on account `idx` at price
    `o` (`mark_pnl_for_position`); when that overflows, a loss of all the account's capital. -/
def fullCloseMark (e : RiskEngine) (idx o : Nat) : Int :=
  match mark_pnl_for_position (acct e idx).position_size (acct e idx).entry_price o with
  | .ok p => p
  | .error _ => -u128_to_i128_clamped (acct e idx).capital

/-- The no-saturation hypothesis of an oracle close: the positive-PnL aggregate plus the account's
    positive PnL after the close's mark (`saturating_add`, colada.rs:2183/2100) is at most `2^127`.
    It makes the `set_pnl` of the close exact (colada.rs:894: `saturating_add` of the new positive
    part before the old is subtracted) and keeps `PnlPosRoom` for the warmup settlement after it. -/
def CloseRoom (e : RiskEngine) (idx : Nat) (mark : Int) : Prop :=
  e.pnl_pos_tot + clamp_pos_i128 (i128_sat_add (acct e idx).pnl mark) ≤ 2 ^ 127

/-- **The full oracle close keeps the canonical invariant** (`oracle_close_position_core`,
    colada.rs:2162), for every state, position, PnL and price: the mark is realized into PnL, the
    position goes to 0, open interest and the LP aggregates drop by exactly the closed size, the
    loss is paid from capital (the uncovered rest written off) or the matured profit converted,
    so no money is created, every aggregate stays exact and the account ends with no position,
    a nonnegative PnL and its reserve still 0. Every other account is untouched.
    Hypotheses: `hpos` — the position is open (`liquidate_at_oracle` returns at colada.rs:2253 on a
    flat account, and its fallback close runs only on a nonzero position, colada.rs:2295);
    `hres` — the account holds no reserved PnL (no step of the liquidation writes `reserved_pnl`;
    only `set_reserved_pnl`, colada.rs:1407, does); `hroom` — no saturation of the positive-PnL
    aggregate at the close's PnL write (`CloseRoom`). -/
theorem close_core_canon {M : Nat} {e e' : RiskEngine} {idx o : Nat} {r : ClosedOutcome}
    (hinv : CanonInv M e) (hu : is_used M e idx = true) (hpos : (acct e idx).position_size ≠ 0)
    (hres : (acct e idx).reserved_pnl = 0) (hroom : CloseRoom e idx (fullCloseMark e idx o))
    (h : (oracle_close_position_core M idx o).exec e = (.ok r, e')) :
    CanonInv M e' ∧ e'.used = e.used ∧ (acct e' idx).reserved_pnl = 0 ∧
      (acct e' idx).position_size = 0 ∧ 0 ≤ (acct e' idx).pnl ∧ (acct e' idx).pnl < 2 ^ 127 ∧
      (∀ j, j ≠ idx → acct e' j = acct e j) ∧ r.position_was_closed = true := by
  have hsz : idx < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  unfold oracle_close_position_core at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  simp only [keeper_acct_copy_eq, keeper_set_pnl_copy_eq, keeper_setAcct_copy_eq] at h
  simp only [hpos, ↓reduceIte] at h
  unfold CloseRoom at hroom
  cases hm : mark_pnl_for_position (acct e idx).position_size (acct e idx).entry_price o
  case' ok mk =>
    have hmkv : fullCloseMark e idx o = mk := by simp [fullCloseMark, hm]
    simp only [hm] at h
    rw [hmkv] at hroom
  case' error err =>
    have hmkv : fullCloseMark e idx o = -u128_to_i128_clamped (acct e idx).capital := by
      simp [fullCloseMark, hm]
    simp only [hm] at h
    rw [hmkv] at hroom
    generalize -u128_to_i128_clamped (acct e idx).capital = mk at h hroom
  all_goals
    generalize hnp : i128_sat_add (acct e idx).pnl mk = np at h hroom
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
    have hpm : (acct e idx).position_size ≠ I128_MIN := (hinv.2.2 idx hu).2.2.1
    have habs : (saturating_abs_i128 (acct e idx).position_size).toNat = (acct e idx).position_size.natAbs :=
      TradeInv.sat_abs_toNat hpm
    have hO1 : ∀ j, j ≠ idx → acct (set_pnl e idx np) j = acct e j := fun j hj => by
      unfold set_pnl; dsimp only; rw [acct_setAcct_ne _ _ _ _ hj]; rfl
    generalize hE1 : set_pnl e idx np = E1 at h hc1 ha1 hu1 hppt hO1
    generalize hE2 : setAcct E1 idx { acct E1 idx with position_size := 0, entry_price := o } = E2 at h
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
      obtain ⟨_, s3, hs3, h⟩ := Kani.Q7c.ok_bind h
      rw [exec_set] at hs3; cases hs3
      generalize hE3 : { E2 with total_open_interest := a } = E3 at h
      by_cases hlp : (acct E3 idx).is_lp = true
      · simp only [hlp, ↓reduceIte] at h
        have hoi' := chkU_some hoi
        have hszE1 : idx < E1.accounts.size := hc1.1.2.2.2.1 ▸ is_used_lt hu1
        have ha3' : acct E3 idx = { acct E1 idx with position_size := 0, entry_price := o } := by
          rw [← hE3, ← hE2]; exact acct_setAcct_same hszE1
        have hlp1 : (acct E1 idx).is_lp = true := by
          rw [ha3'] at hlp; simpa [Account.is_lp] using hlp
        have hpe1 : (acct E1 idx).position_size = (acct e idx).position_size := by rw [ha1]
        obtain ⟨n, s5, hs5, h⟩ := Kani.Q7c.ok_bind h
        unfold someOr at hs5
        split at hs5
        · rename_i n' hn
          rw [exec_pure] at hs5
          simp only [Prod.mk.injEq, Except.ok.injEq] at hs5
          obtain ⟨h1, h2⟩ := hs5
          subst h2; subst h1
          have hn' := i128_checked_sub_some hn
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
            obtain ⟨hcb3, ha3, hO3⟩ := pos_writes_canonBut (E := s9) (q := 0) (en := o)
              (k := (acct e idx).position_size.natAbs) hc1 hu1 (by decide)
              (by rw [ha1]; simp) (by rw [← hT9, ← hT6, ← hE2]) (by rw [← hT9, ← hT6, ← hE2]; rfl)
              (by rw [← hT9, ← hT6, ← hE2]; rfl) (by rw [← hT9, ← hT6, ← hE2]; rfl)
              (by rw [← hT9, ← hT6, ← hE2]; rfl) (by rw [← hT9, ← hT6, ← hE2]; rfl)
              (by rw [← hT9, ← hT6]; rw [← hE2] at hoi'; simp only [habs] at hoi'
                  simp only [setAcct] at hoi' ⊢; omega)
              (by rw [hlp1, hpe1]; simp only [ite_true]; rw [← hT9, ← hT6]; rw [hn', ← hE2]
                  simp only [setAcct]; omega)
              (by rw [hlp1]; simp only [ite_true]; rw [← hT9]; rw [← hT6] at hsv' ⊢; rw [← hE2] at hsv' ⊢
                  simp only [habs, setAcct] at hsv' ⊢; omega)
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
            · rw [hP6, ha3]
            · rw [hO6 j hj, hO3 j hj, hO1 j hj]
          · cases hs8
        · cases hs5
      · simp only [hlp, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, s4, hs4, h⟩ := Kani.Q7c.ok_bind h
        have hw4 := Kani.Q7c.liftStep_ok hs4
        rw [exec_bind, exec_get] at h
        dsimp only at h
        have hoi' := chkU_some hoi
        have hszE1 : idx < E1.accounts.size := hc1.1.2.2.2.1 ▸ is_used_lt hu1
        have ha3' : acct E3 idx = { acct E1 idx with position_size := 0, entry_price := o } := by
          rw [← hE3, ← hE2]; exact acct_setAcct_same hszE1
        have hlp1 : (acct E1 idx).is_lp = false := by
          rw [ha3'] at hlp; simpa [Account.is_lp] using hlp
        obtain ⟨hcb3, ha3, hO3⟩ := pos_writes_canonBut (E := E3) (q := 0) (en := o)
          (k := (acct e idx).position_size.natAbs) hc1 hu1 (by decide)
          (by rw [ha1]; simp) (by rw [← hE3, ← hE2]) (by rw [← hE3, ← hE2]; rfl)
          (by rw [← hE3, ← hE2]; rfl) (by rw [← hE3, ← hE2]; rfl) (by rw [← hE3, ← hE2]; rfl)
          (by rw [← hE3, ← hE2]; rfl)
          (by rw [← hE3]; rw [← hE2] at hoi'; simp only [habs] at hoi'; simp only [setAcct] at hoi' ⊢; omega)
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
        · rw [hP6, ha3']
        · rw [hO6 j hj, hO3 j hj, hO1 j hj]
    · cases hs2
end ColadaEngine.Percolator.FR
