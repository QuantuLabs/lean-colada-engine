/-
  `execute_trade` commit (`colada.rs:3350–3416`, model `tradeCommit`): both legs, the fee and the
  six aggregates written in one step keep the slab invariant.
-/
import ColadaEngine.Percolator.Proofs.TradeInvPair
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.TradeInv
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.Q6
open ColadaEngine.Percolator.Kani

theorem sat_abs_toNat {v : Int} (h : v ≠ I128_MIN) : (saturating_abs_i128 v).toNat = v.natAbs := by
  unfold saturating_abs_i128; simp [h]

theorem sum_map_le {L : List Nat} {f g : Nat → Nat} (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

/-- `colada.rs:3186–3194`: while no step saturates, the projected `pnl_pos_tot` replaces the two
    old positive parts by the two new ones exactly. -/
theorem projectPnlPosTot_exact {T a b c d : Nat} (h1 : a + c ≤ T) (h2 : T + b + d ≤ U128_MAX) :
    projectPnlPosTot T a b c d + a + c = T + b + d := by
  unfold projectPnlPosTot
  have e1 : u128_sat_add T b = T + b := u128_sat_add_eq (by omega)
  rw [e1]
  have e2 : u128_sat_sub (T + b) a = T + b - a := u128_sat_sub_eq (by omega)
  rw [e2]
  have e3 : u128_sat_add (T + b - a) d = T + b - a + d := u128_sat_add_eq (by omega)
  rw [e3]
  have e4 : u128_sat_sub (T + b - a + d) c = T + b - a + d - c := u128_sat_sub_eq (by omega)
  rw [e4]
  omega

theorem posPart_eq_clamp (x : Int) : Local.posPart x = clamp_pos_i128 x := rfl

/-- An incrementally maintained sum moved by `deltaUpdate` is exact while the increase fits. -/
theorem deltaUpdate_exact {v o n r : Nat} (h : deltaUpdate v o n = .ok r) (hfit : v + n ≤ U128_MAX) :
    r + o = v + n := by
  obtain ⟨h1, h2⟩ := deltaUpdate_ok h
  by_cases hno : n > o
  · rw [h1 hno, u128_sat_add_eq (by omega)]; omega
  · have := h2 hno; omega

/-- **The commit of a fill keeps the slab invariant** (`colada.rs:3350–3416`). The user's PnL,
    position and capital (minus the fee) and the LP's PnL and position are written, the fee goes
    to insurance, and `c_tot`, `pnl_pos_tot`, `total_open_interest`, `net_lp_pos`, `lp_sum_abs`,
    `lp_max_abs` are moved; every aggregate is still the exact sum over the used slots and the
    vault still covers capital plus insurance.
    Hypotheses: `hinv` — the slab invariant before; `hu`, `hl`, `hul`, `hlp`, `hnlp` — two used
    slots, an LP and a non-LP (`execute_trade` checks used slots and kinds, `colada.rs:2995–3016`);
    `hcap` — the user's capital after the fee (`tradeLegs_capital`, checked sub at 3180);
    `hou`…`hnl` — no position is `i128::MIN` (the new ones are bounded by `MAX_POSITION_ABS`
    at 3146, so are the old ones, which differ from them by a fill also bounded at 3063);
    `hpp`, `hoi` — no saturation of the `u128` sums (`NoSat`; the Rust adds saturating at 3187 and
    3383). -/
theorem tradeCommit_slab {M : Nat} {e e' : RiskEngine} {l u o fee : Nat} {g : TradeLegs}
    (hinv : SlabInv M e) (hu : is_used M e u = true) (hl : is_used M e l = true) (hul : u ≠ l)
    (hlp : (acct e l).is_lp = true) (hnlp : (acct e u).is_lp = false)
    (hcap : g.new_user_capital + fee = (acct e u).capital)
    (hou : (acct e u).position_size ≠ I128_MIN) (hol : (acct e l).position_size ≠ I128_MIN)
    (hnu : g.new_user_position ≠ I128_MIN) (hnl : g.new_lp_position ≠ I128_MIN)
    (hpp : e.pnl_pos_tot + clamp_pos_i128 g.new_user_pnl + clamp_pos_i128 g.new_lp_pnl ≤ U128_MAX)
    (hoi : e.total_open_interest + g.new_user_position.natAbs + g.new_lp_position.natAbs ≤
      U128_MAX)
    (h : tradeCommit e l u o fee (acct e u).position_size (acct e l).position_size g = .ok e') :
    SlabInv M e' := by
  have hagg := hinv.1
  have hcons : Conservation e := hinv.2.1
  have hszu : u < e.accounts.size := by rw [hinv.2.2.2.1]; exact is_used_lt hu
  have hct : e.c_tot ≤ U128_MAX := by
    have := hinv.2.2.2.2.2.2; unfold Conservation at hcons; omega
  obtain ⟨hpc, hpp2⟩ := pair_le_aggregates hagg hu hl hul
  have hoi2 : (acct e u).position_size.natAbs + (acct e l).position_size.natAbs ≤
      e.total_open_interest := by
    rw [hagg.2.2.1]
    exact two_le_sum_map (nodup_filter_range M (is_used M e)) (mem_usedSlots.2 hu)
      (mem_usedSlots.2 hl) hul (fun i => (acct e i).position_size.natAbs)
  have hla1 : (acct e l).position_size.natAbs ≤ e.lp_sum_abs := by
    have := le_slotSum M e l (fun a => if a.is_lp then a.position_size.natAbs else 0) hl
    rw [hagg.2.2.2.2.1]; unfold sum_lp_abs; simpa [hlp] using this
  have hlsa : e.lp_sum_abs ≤ e.total_open_interest := by
    rw [hagg.2.2.2.2.1, hagg.2.2.1]
    unfold sum_lp_abs sum_abs_pos slotSum
    exact sum_map_le (fun x _ => by dsimp only; split <;> omega)
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  rw [tl_acc_eq, tl_setAcc_eq] at h
  obtain ⟨oi, hoiU, net, hnet, sa, hsa, he'⟩ := h
  simp only [setAcct] at hoiU hsa hnet
  rw [sat_abs_toNat hou, sat_abs_toNat hol, sat_abs_toNat hnu, sat_abs_toNat hnl] at hoiU
  rw [sat_abs_toNat hol, sat_abs_toNat hnl] at hsa
  have hoiE := deltaUpdate_exact hoiU (by omega)
  have hsaE := deltaUpdate_exact hsa (by omega)
  have hnetE : net = e.net_lp_pos - (acct e l).position_size + g.new_lp_position := by
    cases h1 : i128_checked_sub e.net_lp_pos (acct e l).position_size with
    | none => simp [h1] at hnet
    | some n1 =>
      simp only [h1, Option.bind_some] at hnet
      rw [i128_checked_add_some hnet, i128_checked_sub_some h1]
  have hppE := projectPnlPosTot_exact (T := e.pnl_pos_tot)
    (b := Local.posPart g.new_user_pnl) (d := Local.posPart g.new_lp_pnl) hpp2 hpp
  -- the user's slot first
  obtain ⟨Emid, hEm⟩ : ∃ E : RiskEngine, E = { setAcct e u { acct e u with
        fee_credits := i128_sat_add (acct e u).fee_credits (u128_as_i128 fee),
        pnl := g.new_user_pnl, position_size := g.new_user_position, entry_price := o,
        capital := g.new_user_capital } with
      c_tot := e.c_tot - fee,
      pnl_pos_tot := e.pnl_pos_tot - clamp_pos_i128 (acct e u).pnl + clamp_pos_i128 g.new_user_pnl,
      total_open_interest := e.total_open_interest - (acct e u).position_size.natAbs +
        g.new_user_position.natAbs } := ⟨_, rfl⟩
  have hnlp' := hnlp
  simp only [Account.is_lp] at hnlp'
  have hE1 : AggregatesExact M Emid := by
    rw [hEm]
    exact aggregates_of_setAcct hszu hu hagg rfl rfl (by dsimp only [setAcct]; omega) (by dsimp only [setAcct]; omega)
      (by dsimp only [setAcct]; omega)
      (by simp only [Account.is_lp, hnlp']; simp [setAcct])
      (by simp only [Account.is_lp, hnlp']; simp [setAcct])
      (fun h => by simp only [Account.is_lp, hnlp'] at h; cases h) (Nat.le_refl _) rfl
  have hlu : acct Emid l = acct e l := by rw [hEm]; exact acct_setAcct_ne _ _ _ _ (Ne.symm hul)
  have hlp' := hlp
  simp only [Account.is_lp] at hlp'
  -- then the LP's slot
  have hE2 := aggregates_of_setAcct (M := M) (e := Emid) (idx := l) (E := e')
    (a := { acct e l with pnl := g.new_lp_pnl, position_size := g.new_lp_position, entry_price := o })
    (by rw [hEm]; simp [setAcct]; rw [hinv.2.2.2.1]; exact is_used_lt hl)
    (by rw [hEm]; exact hl) hE1 (by rw [← he', hEm]; rfl) (by rw [← he', hEm]; rfl)
    (by rw [hlu, ← he', hEm]; dsimp only [setAcct]; rw [u128_sat_sub_eq hct])
    (by rw [hlu, ← he', hEm]; dsimp only [setAcct]
        simp only [posPart_eq_clamp] at hppE ⊢
        omega)
    (by rw [hlu, ← he', hEm]; dsimp only [setAcct]; omega)
    (by rw [hlu, ← he', hEm]; dsimp only [setAcct]; simp only [Account.is_lp, hlp']; simp only [ite_true]; rw [hnetE]
        omega)
    (by rw [hlu, ← he', hEm]; dsimp only [setAcct]; simp only [Account.is_lp, hlp']; simp only [ite_true]; omega)
    (fun _ => by rw [← he']; dsimp only [setAcct]; rw [sat_abs_toNat hnl]; exact Nat.le_max_right _ _)
    (by rw [← he', hEm]; exact Nat.le_max_left _ _) (by rw [← he', hEm]; rfl)
  rw [← he'] at hE2 ⊢
  refine SlabInv_frame hinv hE2 ?_ rfl rfl rfl (by simp [setAcct]) rfl
  unfold Conservation at hcons ⊢
  dsimp only [setAcct]
  rw [u128_sat_sub_eq hct]
  have := u128_sat_add_le e.insurance_fund.balance fee
  unfold add_u128
  omega

end ColadaEngine.Percolator.TradeInv
