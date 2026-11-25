/-
  `NoSat` (`TradeInv.NoSat`) for a fill at the oracle price between two funding-settled traders
  holding positions (a closing or resizing trade through `NoOpMatcher`).
-/
import ColadaEngine.Percolator.Proofs.TradeCanon8

namespace ColadaEngine.Percolator.TradeCanon
open ColadaEngine.Percolator

/-- After a settled touch the account is the same but for its (equal) funding index. -/
theorem touch_settled_acc {M : Nat} {e e' : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hs : (Local.acc e i).funding_index = e.funding_index_qpb_e6)
    (h : Local.touch_account M e i = .ok e') :
    (Local.acc e' i).position_size = (Local.acc e i).position_size ∧
    (Local.acc e' i).entry_price = (Local.acc e i).entry_price ∧
    e'.funding_index_qpb_e6 = e.funding_index_qpb_e6 ∧ SamePnl e e' ∧
    e'.accounts.size = e.accounts.size := by
  rw [touch_account_settled hs h, Q3.modAcc_acc _ _ _ _ hi, if_pos rfl]
  exact ⟨rfl, rfl, rfl, modAcc_samePnl (fun _ => rfl), Q3.modAcc_size _ _ _⟩

theorem clamp_le_abs (p : Int) (m : Int) (D : Nat) (hm : m.natAbs ≤ D) :
    clamp_pos_i128 (p + m) ≤ clamp_pos_i128 p + D := by
  have := clamp_add_le p m; omega

theorem mark_abs_le (o : Nat) (en : Nat) (pos : Int) :
    ((((o : Int) - en) * pos).tdiv 1000000).natAbs ≤ ((o : Int) - en).natAbs * pos.natAbs := by
  refine Nat.le_trans (Int.natAbs_tdiv_le_natAbs _ _) ?_
  rw [Int.natAbs_mul]; exact Nat.le_refl _

/-- **`NoSat` for a fill at the oracle price between settled traders.** When both traders are at
    the global funding index (no funding to pay), their positions, entry prices and the oracle
    are within the engine's bounds (`MAX_POSITION_ABS`, `MAX_ORACLE_PRICE`), no `u128` sum of the
    trade saturates as soon as the input's positive-PnL total plus twice the traders' positive
    PnL and the bounds `|oracle − entry|·|pos|` of their mark PnL is below `2^127`, and the open
    interest has room for two maximal positions. -/
theorem noSat_settled_at_oracle {M : Nat} {e : RiskEngine} {l u now o : Nat} {x : Int}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hl : l < e.accounts.size)
    (hsu : (Local.acc e u).funding_index = e.funding_index_qpb_e6)
    (hsl : (Local.acc e l).funding_index = e.funding_index_qpb_e6)
    (hpu : (Local.acc e u).position_size.natAbs ≤ MAX_POSITION_ABS)
    (hpl : (Local.acc e l).position_size.natAbs ≤ MAX_POSITION_ABS)
    (heu : (Local.acc e u).entry_price ≤ MAX_ORACLE_PRICE)
    (hel : (Local.acc e l).entry_price ≤ MAX_ORACLE_PRICE) (ho : o ≤ MAX_ORACLE_PRICE)
    (hroom : e.pnl_pos_tot + 2 * (clamp_pos_i128 (Local.acc e u).pnl +
      clamp_pos_i128 (Local.acc e l).pnl +
      ((o : Int) - (Local.acc e u).entry_price).natAbs * (Local.acc e u).position_size.natAbs +
      ((o : Int) - (Local.acc e l).entry_price).natAbs * (Local.acc e l).position_size.natAbs) <
        2 ^ 127)
    (hoi : e.total_open_interest + 2 * MAX_POSITION_ABS ≤ U128_MAX) :
    TradeInv.NoSat M e l u now o o x := by
  have hmu := mark_abs_le o (Local.acc e u).entry_price (Local.acc e u).position_size
  have hml := mark_abs_le o (Local.acc e l).entry_price (Local.acc e l).position_size
  have cu := clamp_le_abs (Local.acc e u).pnl _ _ hmu
  have cl := clamp_le_abs (Local.acc e l).pnl _ _ hml
  -- the first three steps, shared by both clauses
  have first : ∀ e1 e2 e3, Local.touch_account M e u = .ok e1 →
      Local.touch_account M e1 l = .ok e2 → Local.settle_mark_to_oracle M e2 u o = .ok e3 →
      SamePnl e e1 ∧ SamePnl e e2 ∧ e3.accounts.size = e.accounts.size ∧
      Local.acc e3 l = Local.acc e2 l ∧
      (Local.acc e2 l).position_size = (Local.acc e l).position_size ∧
      (Local.acc e2 l).entry_price = (Local.acc e l).entry_price ∧
      (Local.acc e3 u).pnl = (Local.acc e u).pnl +
        (((o : Int) - (Local.acc e u).entry_price) * (Local.acc e u).position_size).tdiv 1000000 ∧
      e3.pnl_pos_tot ≤ e.pnl_pos_tot + clamp_pos_i128 (Local.acc e3 u).pnl := by
    intro e1 e2 e3 h1 h2 h3
    obtain ⟨p1, n1, f1, s1, z1⟩ := touch_settled_acc hu hsu h1
    have k1 : Local.acc e1 l = Local.acc e l := Kani.touch_account_keeps hul h1
    have hl1 : l < e1.accounts.size := by rw [z1]; exact hl
    obtain ⟨p2, n2, _, s2, z2⟩ := touch_settled_acc hl1 (by rw [k1, f1]; exact hsl) h2
    have k2 : Local.acc e2 u = Local.acc e1 u := Kani.touch_account_keeps (Ne.symm hul) h2
    have hu2 : u < e2.accounts.size := by rw [z2, z1]; exact hu
    obtain ⟨m3, _, q3⟩ := settle_mark_bounded hu2 (by rw [k2, p1]; exact hpu)
      (by rw [k2, n1]; exact heu) ho h3
    have k3 : Local.acc e3 l = Local.acc e2 l := Kani.settle_mark_to_oracle_keeps hul h3
    have z3 : e3.accounts.size = e2.accounts.size := (settle_mark_sameRes h3).size
    have s12 := s1.trans s2
    refine ⟨s1, s12, by rw [z3, z2, z1], k3, by rw [p2, k1], by rw [n2, k1], ?_, ?_⟩
    · rw [m3, k2, s1.pnl u, p1, n1]
    · rw [s12.ppt] at q3; exact q3
  refine ⟨hoi, fun e1 e2 e3 h1 h2 h3 => ?_, fun es una lna fee g hs hg => ?_⟩
  · obtain ⟨s1, s12, _, _, _, _, m3, q3⟩ := first e1 e2 e3 h1 h2 h3
    rw [m3] at q3
    refine ⟨by omega, by rw [s1.ppt]; omega, by rw [s12.ppt]; omega, by omega⟩
  · unfold tradeSettle at hs
    simp only [ex_bind_ok, ex_pure_ok, Prod.mk.injEq] at hs
    obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, e5, h5, e6, h6, ⟨e7, p7⟩, h7, ⟨e8, p8⟩, h8, he, _, _⟩ := hs
    subst he
    obtain ⟨_, s12, z3, k3, p2, n2, m3, q3⟩ := first e1 e2 e3 h1 h2 h3
    have hl3 : l < e3.accounts.size := by rw [z3]; exact hl
    obtain ⟨m4, o4, q4⟩ := settle_mark_bounded hl3 (by rw [k3, p2]; exact hpl)
      (by rw [k3, n2]; exact hel) ho h4
    have s48 := (restartWarmupIf_samePnl h5).trans <| (restartWarmupIf_samePnl h6).trans <|
      (settle_maintenance_fee_samePnl h7).trans (settle_maintenance_fee_samePnl h8)
    obtain ⟨gu, gl, _⟩ := Kani.tradeLegs_pnl hg
    rw [Kani.trade_pnl_at_oracle] at gu gl
    have pu : (Local.acc e8 u).pnl = (Local.acc e u).pnl +
        (((o : Int) - (Local.acc e u).entry_price) * (Local.acc e u).position_size).tdiv 1000000 := by
      rw [s48.pnl u, o4 u hul, m3]
    have pl : (Local.acc e8 l).pnl = (Local.acc e l).pnl +
        (((o : Int) - (Local.acc e l).entry_price) * (Local.acc e l).position_size).tdiv 1000000 := by
      rw [s48.pnl l, m4, k3, s12.pnl l, p2, n2]
    rw [gu, gl, Int.add_zero, Int.sub_zero, s48.ppt, pu, pl]
    rw [m4, k3, s12.pnl l, p2, n2] at q4
    rw [m3] at q3
    omega

end ColadaEngine.Percolator.TradeCanon
