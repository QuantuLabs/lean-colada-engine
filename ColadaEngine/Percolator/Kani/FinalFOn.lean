/-
  Harness 145 (`proof_lifecycle_trade_then_touch_full_conservation`, `kani.rs:7682`): the
  canonical invariant after the user's full settlement, for every oracle price and funding rate.
-/
import ColadaEngine.Percolator.Kani.FinalFOm
import ColadaEngine.Percolator.Kani.FinalFOi
namespace ColadaEngine.Percolator.FO
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

theorem posPart_lt {p : Int} (h : InI 128 p) : Local.posPart p < 2 ^ 127 := by
  unfold Local.posPart; unfold InI at h; split <;> omega

/-- `pnl_pos_tot` after a PnL write on account `i` of a state whose total is exactly the positive
    part of `i`'s PnL: the positive part of the new PnL. -/
theorem set_pnl_ppt_single {e : RiskEngine} {i : Nat} {p : Int} (hp : InI 128 p)
    (hs : e.pnl_pos_tot = Local.posPart (Local.acc e i).pnl) (hb : Local.posPart (Local.acc e i).pnl < 2 ^ 127) :
    (Local.set_pnl e i p).pnl_pos_tot = Local.posPart p := by
  have h1 := posPart_lt hp
  show u128_sat_sub (u128_sat_add e.pnl_pos_tot (Local.posPart p)) (Local.posPart (Local.acc e i).pnl) = _
  rw [hs, u128_sat_add_eq (by unfold U128_MAX; omega), u128_sat_sub_eq (by unfold U128_MAX; omega)]
  omega

theorem set_pnl_acc_self {e : RiskEngine} {i : Nat} {p : Int} (hi : i < e.accounts.size) :
    (Local.acc (Local.set_pnl e i p) i).pnl = p := by
  unfold Local.set_pnl; dsimp only
  rw [acc_modAcc]; simp [hi]

/-- A `PnlWrite` (the funding or mark step) on account `i` keeps `pnl_pos_tot` equal to the
    positive part of `i`'s PnL, below `2^127`. -/
theorem pnlWrite_single {e e1 : RiskEngine} {i : Nat} (hi : i < e.accounts.size)
    (hw : FS.PnlWrite e e1 i)
    (hs : e.pnl_pos_tot = Local.posPart (Local.acc e i).pnl) (hb : Local.posPart (Local.acc e i).pnl < 2 ^ 127) :
    e1.pnl_pos_tot = Local.posPart (Local.acc e1 i).pnl ∧ Local.posPart (Local.acc e1 i).pnl < 2 ^ 127 := by
  rcases hw with rfl | ⟨p, hp, rfl⟩
  · exact ⟨hs, hb⟩
  · rw [set_pnl_ppt_single hp hs hb, set_pnl_acc_self hi]
    exact ⟨rfl, posPart_lt hp⟩

theorem modAcc_pnl_self {e : RiskEngine} {i : Nat} {f : Account → Account}
    (hf : ∀ a, (f a).pnl = a.pnl) : (Local.acc (Local.modAcc e i f) i).pnl = (Local.acc e i).pnl := by
  rw [acc_modAcc]; split
  · exact hf _
  · rfl

/-- One funding or mark step (`FS.touch_account_shape`, `FS.settle_mark_shape`: a PnL write, then a
    snapshot or entry-price write) keeps `pnl_pos_tot` equal to the positive part of `i`'s PnL. -/
theorem step_single {e e1 e' : RiskEngine} {i : Nat} {f : Account → Account}
    (hf : ∀ a, (f a).pnl = a.pnl) (hi : i < e.accounts.size) (hw : FS.PnlWrite e e1 i)
    (he : e' = Local.modAcc e1 i f)
    (hs : e.pnl_pos_tot = Local.posPart (Local.acc e i).pnl)
    (hb : Local.posPart (Local.acc e i).pnl < 2 ^ 127) :
    e'.pnl_pos_tot = Local.posPart (Local.acc e' i).pnl ∧
      Local.posPart (Local.acc e' i).pnl < 2 ^ 127 := by
  obtain ⟨h1, h2⟩ := pnlWrite_single hi hw hs hb
  subst he
  rw [modAcc_pnl_self hf]
  exact ⟨h1, h2⟩

/-- Facts of the state after harness 145's opening trade: `pnl_pos_tot = 0`, the user's PnL and
    reserve are 0, and the user's slot is inside the slab. -/
def life145Facts : Bool :=
  match lifeSetup kaniFeeParams 50000 200000 with
  | some (.ok (e, user, lp)) =>
    match execute_trade 4 NoOpMatcher e lp user 10 1000000 100 with
    | .ok e' => decide (e'.pnl_pos_tot = 0) && decide ((acct e' user).pnl = 0) &&
        decide ((acct e' user).reserved_pnl = 0) && decide (user < e'.accounts.size)
    | .error _ => false
  | _ => false

theorem life145Facts_ok : life145Facts = true := by decide +kernel

/-- **Harness 145, "INV must hold after touch_account_full on traded account"** (`kani.rs:7682`),
    for every `oracle_2` and every funding rate: after the opening trade, the funding-rate update,
    the accrual at slot 100 and the user's full settlement at `oracle_2`, `canonical_inv` holds.
    The state after the trade is evaluated by the kernel (`pnl_pos_tot = 0`, the user's PnL and
    reserve 0); from there each PnL write of the settlement keeps `pnl_pos_tot` equal to the
    user's positive PnL, an `i128`, so `FS.touch_account_full_canon` applies with no bound on the
    oracle price or the rate. -/
theorem kani145_user_touch : ∃ e user lp, lifeSetup kaniFeeParams 50000 200000 =
      some (.ok (e, user, lp)) ∧
    ∃ e', execute_trade 4 NoOpMatcher e lp user 10 1000000 100 = .ok e' ∧
      ∀ (r : Int) (o2 : Nat) e2 e3 et, set_funding_rate_for_next_interval e' r = .ok e2 →
        accrue_funding e2 100 o2 = .ok e3 → Local.touch_account_full 4 e3 user 100 o2 = .ok et →
        CanonInv 4 et := by
  obtain ⟨e, user, lp, hs, _, e', ht, hc'⟩ := lifeCheck_sound kani145_prefix
  have hfa := life145Facts_ok
  unfold life145Facts at hfa
  rw [hs] at hfa
  dsimp only at hfa
  rw [ht] at hfa
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfa
  obtain ⟨⟨⟨fppt, fpnl⟩, fres⟩, fsz⟩ := hfa
  refine ⟨e, user, lp, hs, e', ht, fun r o2 e2 e3 et hr ha htf => ?_⟩
  have hc3 := canon_rate_accrue hc' hr ha
  unfold set_funding_rate_for_next_interval at hr
  split at hr
  · cases hr
  cases hr
  obtain ⟨fi, he3⟩ := accrue_funding_shape ha
  rw [he3] at hc3 htf
  have htf' := htf
  unfold Local.touch_account_full at htf'
  simp only [ex_bind_ok] at htf'
  obtain ⟨e1, h1, ef, hf, em, hm, _⟩ := htf'
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  have hpnl0 : (Local.acc e' user).pnl = 0 := by rw [tl_acc_eq]; exact fpnl
  obtain ⟨_, ea, hwa, hea⟩ := FS.touch_account_shape hf
  have sa := step_single (by intro; rfl) (by exact fsz) hwa hea
    (by show e'.pnl_pos_tot = Local.posPart (Local.acc e' user).pnl; rw [fppt, hpnl0]; rfl)
    (by show Local.posPart (Local.acc e' user).pnl < 2 ^ 127; rw [hpnl0]; decide)
  have hszf : user < ef.accounts.size := by rw [(touch_account_samePos hf).size]; exact fsz
  obtain ⟨_, eb, hwb, heb⟩ := FS.settle_mark_shape hm
  have sb := step_single (by intro; rfl) hszf hwb heb sa.1 sa.2
  refine (FS.touch_account_full_canon hc3 ?_ ?_ hf hm ?_ ?_ ?_ ?_ htf).1
  · show I128_MIN ≤ (acct e' user).pnl; rw [fpnl]; decide
  · show (acct e' user).pnl < 2 ^ 127; rw [fpnl]; decide
  · show e'.pnl_pos_tot ≤ 2 ^ 127; rw [fppt]; decide
  · unfold FS.PnlPosRoom; rw [sa.1]; exact Nat.le_of_lt sa.2
  · unfold FS.PnlPosRoom; rw [sb.1]; exact Nat.le_of_lt sb.2
  · unfold FS.ReserveOk; show (acct e' user).reserved_pnl ≤ _; rw [fres]; exact Nat.zero_le _

end ColadaEngine.Percolator.FO
