/-
  The partial oracle close `oracle_close_position_slice_core` (colada.rs:2056) never fails under the
  LP room hypothesis: the fallback of `liquidate_at_oracle` on its `Err(Overflow)` (colada.rs:2285)
  is unreachable.
-/
import ColadaEngine.Percolator.Proofs.LiqCanon3

namespace ColadaEngine.Percolator.FR
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.FS

/-- A failing bind: the first step failed, or it succeeded and the rest failed. -/
theorem err_bind {α β : Type} {m : EngM α} {f : α → EngM β} {e s : RiskEngine} {x : Fault}
    (h : (m >>= f).exec e = (.error x, s)) :
    m.exec e = (.error x, s) ∨ ∃ a e1, m.exec e = (.ok a, e1) ∧ (f a).exec e1 = (.error x, s) := by
  rw [exec_bind] at h
  split at h
  · rename_i a s1 hm; exact Or.inr ⟨a, s1, hm, h⟩
  · rename_i y s1 hm; cases h; exact Or.inl hm

/-- A lifted step fails only when the step itself returns an error. -/
theorem liftStep_err {g : RiskEngine → Result RiskEngine} {e s : RiskEngine} {x : Fault}
    (h : (liftStep g).exec e = (.error x, s)) : ∃ err, g e = .error err := by
  unfold liftStep at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  split at h
  · cases h
  · rename_i err _; exact ⟨err, by assumption⟩

/-- A checked `i128` operation on an in-range value succeeds with it. -/
theorem chkI_of_InI {x : Int} (h : InI 128 x) : chkI 128 x = some x := by
  unfold chkI; exact if_pos h

/-- The LP room hypothesis: for an LP account, `net_lp_pos` minus its position is an `i128`
    (`net_lp_pos.checked_sub(pos)`, colada.rs:2124 and 2205, does not overflow). It holds whenever
    every used `|position| ≤ MAX_POSITION_ABS` and `MAX_ACCOUNTS · MAX_POSITION_ABS < 2^127`, since
    `net_lp_pos − pos` is then the sum of the other LP positions (`lpRoom_of_bounds` would discharge it;
    see `docs/scope/fr.md`). -/
def LpRoom (e : RiskEngine) (idx : Nat) : Prop :=
  (acct e idx).is_lp = true → InI 128 (e.net_lp_pos - (acct e idx).position_size)

/-- The keeper's warmup settlement fails only on an unused slot. -/
theorem warm_no_err {M : Nat} {E : RiskEngine} {idx : Nat} {err : RiskError}
    (hu : is_used M E idx = true) (h : KeeperLocal.settle_warmup_to_capital M E idx = .error err) :
    False := by
  rw [settle_warmup_split] at h
  simp only [keeper_is_used_copy_eq, hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  unfold warmProfit at h
  dsimp only at h
  split at h <;> cases h

/-- The end of an oracle close after the warmup settlement (the write-off and the outcome) never
    fails. -/
theorem tail_no_err {E s : RiskEngine} {idx : Nat} {x : Fault} {f : RiskEngine → ClosedOutcome}
    (h : (do
          let e ← get
          if (acct e idx).pnl < 0 then set (set_pnl e idx 0)
          let e ← get
          pure (f e) : EngM ClosedOutcome).exec E = (.error x, s)) : False := by
  rw [exec_bind, exec_get] at h
  dsimp only at h
  by_cases hneg : (acct E idx).pnl < 0
  · simp only [hneg, ↓reduceIte] at h
    rw [exec_bind, exec_set] at h; dsimp only at h
    rw [exec_bind, exec_get] at h; dsimp only at h
    rw [exec_pure] at h; cases h
  · simp only [hneg, ↓reduceIte] at h
    first
      | (rw [exec_bind, exec_get] at h; dsimp only at h; rw [exec_pure] at h; cases h)
      | (rw [exec_bind, exec_pure] at h; dsimp only at h
         rw [exec_bind, exec_get] at h; dsimp only at h; rw [exec_pure] at h; cases h)

/-- **The partial oracle close never fails** (`oracle_close_position_slice_core`, colada.rs:2056)
    under the LP room hypothesis, so the fallback that `liquidate_at_oracle` runs on its
    `Err(Overflow)` (colada.rs:2285) from the partly written state is never reached: open interest
    and `lp_sum_abs` cover the closed size (they are exact sums), the LP net position stays an
    `i128`, and the warmup settlement fails only on an unused slot.
    Hypotheses: `hc0`, `hc`, `hpw` — as for `slice_core_canon`; `hoiw`, `hlaw`, `hnetw` — the
    aggregates are machine words (`RiskEngine.WF`: `total_open_interest`, `lp_sum_abs` are `u128`,
    `net_lp_pos` an `i128`); `hlp` — `LpRoom`. -/
theorem slice_no_error {M : Nat} {e s : RiskEngine} {idx o c : Nat} {x : Fault}
    (hinv : CanonInv M e) (hu : is_used M e idx = true) (hc0 : 0 < c)
    (hc : c < (acct e idx).position_size.natAbs)
    (hpw : (acct e idx).position_size.natAbs < 2 ^ 127)
    (hoiw : e.total_open_interest ≤ U128_MAX) (hlaw : e.lp_sum_abs ≤ U128_MAX)
    (hnetw : InI 128 e.net_lp_pos) (hlp : LpRoom e idx)
    (h : (oracle_close_position_slice_core M idx o c).exec e = (.error x, s)) : False := by
  have hsz : idx < e.accounts.size := hinv.1.2.2.2.1 ▸ is_used_lt hu
  have hpm : (acct e idx).position_size ≠ I128_MIN := (hinv.2.2 idx hu).2.2.1
  have habs : (saturating_abs_i128 (acct e idx).position_size).toNat = (acct e idx).position_size.natAbs :=
    TradeInv.sat_abs_toNat hpm
  have hoige : (acct e idx).position_size.natAbs ≤ e.total_open_interest :=
    hinv.1.1.2.2.1 ▸ le_slotSum M e idx (fun a => a.position_size.natAbs) hu
  unfold oracle_close_position_slice_core at h
  rw [exec_bind, exec_get] at h
  dsimp only at h
  rw [keeper_acct_copy_eq, keeper_set_pnl_copy_eq, keeper_setAcct_copy_eq] at h
  simp only [habs] at h
  have hg1 : ¬ (c = 0 ∨ (acct e idx).position_size.natAbs = 0) := by omega
  have hg2 : ¬ c ≥ (acct e idx).position_size.natAbs := by omega
  simp only [hg1, hg2, ↓reduceIte] at h
  generalize i128_sat_add (acct e idx).pnl _ = np at h
  generalize hq : (if (acct e idx).position_size > 0 then ((u128_sat_sub (acct e idx).position_size.natAbs c : Nat) : Int)
    else -((u128_sat_sub (acct e idx).position_size.natAbs c : Nat) : Int)) = q at h
  have hq' : (0 < (acct e idx).position_size ∧ q = (acct e idx).position_size - c) ∨
      ((acct e idx).position_size < 0 ∧ q = (acct e idx).position_size + c) := by
    rw [← hq, u128_sat_sub_eq (by unfold U128_MAX; omega)]
    split <;> omega
  have hO1 : ∀ j, j ≠ idx → acct (set_pnl e idx np) j = acct e j := fun j hj => by
    unfold set_pnl; dsimp only; rw [acct_setAcct_ne _ _ _ _ hj]; rfl
  have ha1 : acct (set_pnl e idx np) idx = { acct e idx with pnl := np } := acct_set_pnl_self e idx np hsz
  generalize hE1 : set_pnl e idx np = E1 at h ha1 hO1
  have hszE1 : idx < E1.accounts.size := by rw [← hE1]; unfold set_pnl; simp [setAcct, hsz]
  generalize hE2 : setAcct E1 idx { acct E1 idx with position_size := q } = E2 at h
  have hE2v : E2.total_open_interest = e.total_open_interest ∧ E2.net_lp_pos = e.net_lp_pos ∧
      E2.lp_sum_abs = e.lp_sum_abs ∧ E2.used = e.used := by
    rw [← hE2, ← hE1]; exact ⟨rfl, rfl, rfl, rfl⟩
  rcases err_bind h with h1 | ⟨_, s1, hs1, h⟩
  · rw [exec_set] at h1; cases h1
  rw [exec_set] at hs1; cases hs1
  have hoiv : u128_checked_sub E2.total_open_interest c = some (E2.total_open_interest - c) := by
    unfold u128_checked_sub chkU; rw [if_pos (by unfold U128_MAX at hoiw; omega)]; simp
  rcases err_bind h with h1 | ⟨oi, s2, hs2, h⟩
  · unfold someOr at h1; rw [hoiv] at h1; rw [exec_pure] at h1; cases h1
  unfold someOr at hs2; rw [hoiv, exec_pure] at hs2
  simp only [Prod.mk.injEq, Except.ok.injEq] at hs2
  obtain ⟨h1, h2⟩ := hs2
  subst h2; subst h1
  rcases err_bind h with h1 | ⟨_, s3, hs3, h⟩
  · rw [exec_set] at h1; cases h1
  rw [exec_set] at hs3; cases hs3
  generalize hE3 : { E2 with total_open_interest := E2.total_open_interest - c } = E3 at h
  have ha3' : acct E3 idx = { acct E1 idx with position_size := q } := by
    rw [← hE3, ← hE2]; exact acct_setAcct_same hszE1
  have hu3 : is_used M E3 idx = true := by
    rw [← hE3]; show is_used M E2 idx = true; rw [is_used_congr hE2v.2.2.2]; exact hu
  by_cases hlpb : (acct E3 idx).is_lp = true
  · simp only [hlpb, ↓reduceIte] at h
    have hl1 : (acct e idx).is_lp = true := by
      have h0 : (acct E1 idx).is_lp = true := by
        rw [ha3'] at hlpb; simpa [Account.is_lp] using hlpb
      rw [ha1] at h0; simpa [Account.is_lp] using h0
    have hr1 := hlp hl1
    have hp3 : (acct E3 idx).position_size = q := by rw [ha3']
    have hnv : ((i128_checked_sub E2.net_lp_pos (acct e idx).position_size).bind
        fun v => i128_checked_add v (acct E3 idx).position_size) =
        some (e.net_lp_pos - (acct e idx).position_size + q) := by
      rw [hE2v.2.1, hp3]
      unfold i128_checked_sub i128_checked_add
      rw [chkI_of_InI hr1]
      simp only [Option.bind]
      apply chkI_of_InI
      unfold InI at hr1 hnetw ⊢
      rcases hq' with ⟨_, hqv⟩ | ⟨_, hqv⟩ <;> rw [hqv] <;> omega
    rcases err_bind h with h1 | ⟨n, s5, hs5, h⟩
    · unfold someOr at h1; rw [hnv, exec_pure] at h1; cases h1
    unfold someOr at hs5; rw [hnv, exec_pure] at hs5
    simp only [Prod.mk.injEq, Except.ok.injEq] at hs5
    obtain ⟨h1, h2⟩ := hs5
    subst h2; subst h1
    rcases err_bind h with h1 | ⟨_, s6, hs6, h⟩
    · rw [exec_set] at h1; cases h1
    rw [exec_set] at hs6
    simp only [Prod.mk.injEq] at hs6
    obtain ⟨-, hT6⟩ := hs6
    rcases err_bind h with h1 | ⟨e1, s7, hs7, h⟩
    · rw [exec_get] at h1; cases h1
    rw [exec_get] at hs7
    simp only [Prod.mk.injEq, Except.ok.injEq] at hs7
    obtain ⟨h1, h2⟩ := hs7
    subst h2; subst h1
    have hlage : (acct e idx).position_size.natAbs ≤ e.lp_sum_abs := by
      have h1 := le_slotSum M e idx (fun a => if a.is_lp then a.position_size.natAbs else 0) hu
      have h2 : e.lp_sum_abs = sum_lp_abs M e := hinv.1.1.2.2.2.2.1
      unfold sum_lp_abs at h2
      simp only [hl1, ite_true] at h1
      omega
    have hla6 : s6.lp_sum_abs = e.lp_sum_abs := by rw [← hT6]; exact hE2v.2.2.1
    have hsvv : u128_checked_sub s6.lp_sum_abs c = some (s6.lp_sum_abs - c) := by
      rw [hla6]
      unfold u128_checked_sub chkU; rw [if_pos (by unfold U128_MAX at hlaw; omega)]; simp
    rcases err_bind h with h1 | ⟨sv, s8, hs8, h⟩
    · unfold someOr at h1; rw [hsvv, exec_pure] at h1; cases h1
    unfold someOr at hs8; rw [hsvv, exec_pure] at hs8
    simp only [Prod.mk.injEq, Except.ok.injEq] at hs8
    obtain ⟨h1, h2⟩ := hs8
    subst h2; subst h1
    rcases err_bind h with h1 | ⟨_, s9, hs9, h⟩
    · rw [exec_set] at h1; cases h1
    rw [exec_set] at hs9
    simp only [Prod.mk.injEq] at hs9
    obtain ⟨-, hT9⟩ := hs9
    have hu9 : is_used M s9 idx = true := by
      rw [← hT9, ← hT6]; show is_used M E2 idx = true; rw [is_used_congr hE2v.2.2.2]; exact hu
    rcases err_bind h with h1 | ⟨_, s4, hs4, h⟩
    · obtain ⟨err, herr⟩ := liftStep_err h1
      exact warm_no_err hu9 herr
    · exact tail_no_err h
  · simp only [hlpb, Bool.false_eq_true, ↓reduceIte] at h
    rcases err_bind h with h1 | ⟨_, s4, hs4, h⟩
    · obtain ⟨err, herr⟩ := liftStep_err h1
      exact warm_no_err hu3 herr
    · exact tail_no_err h
end ColadaEngine.Percolator.FR
