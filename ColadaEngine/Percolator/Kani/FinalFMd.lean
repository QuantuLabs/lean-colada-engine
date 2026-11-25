/-
  Kani harness 95 (`proof_sequence_deposit_crank_withdraw`, kani.rs:4649): deposit, keeper crank,
  withdrawal on the fresh one-account engine at `MAX_ACCOUNTS = 4` (`kani.rs:43`). For each
  deposit the kernel runs the deposit, the crank and the settlement prefix of the withdrawal
  (`withdrawPre`, which does not read the amount, `FinalFLd.lean`); the commit and the invariant
  after the withdrawal are proven for every amount (`withdrawCommit_ok_flat`,
  `FD.withdraw_flat_canon`). This file holds the check and its soundness; the chunks are in
  `FinalFMd1.lean` … and the theorem in `FinalFMe.lean`.
-/
import ColadaEngine.Percolator.Kani.FinalFF2
import ColadaEngine.Percolator.Kani.FinalFLd
import ColadaEngine.Percolator.Kani.FinalFDc

namespace ColadaEngine.Percolator.KaniFM
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani ColadaEngine.Percolator.KaniFL

/-- `kani.rs:4650–4657`: vault 100 000, insurance 10 000, slot 100, last crank and sweep start
    at 50; one user (slot 0). -/
def h95Pre : Option (RiskEngine × Nat) := do
  let e ← RiskEngine.new 4 kaniTestParams
  let e := { e with vault := 100000, insurance_fund := { e.insurance_fund with balance := 10000 },
                    current_slot := 100, last_crank_slot := 50,
                    last_full_sweep_start_slot := 50 }
  let (e, user) ← (add_user e 0).toOption
  pure (e, user)

/-- The canonical invariant reads only these fields: the accounts, the bitmap, the free list,
    the aggregates, the vault, the insurance balance, the account cap and the three cursors. A
    state that agrees with an invariant state on all of them (cursors in range) satisfies it. -/
theorem canon_of_same {M : Nat} {e e' : RiskEngine} (hinv : CanonInv M e)
    (hA : e'.accounts = e.accounts) (hU : e'.used = e.used) (hN : e'.next_free = e.next_free)
    (hF : e'.free_head = e.free_head) (hc : e'.c_tot = e.c_tot)
    (hp : e'.pnl_pos_tot = e.pnl_pos_tot) (ho : e'.total_open_interest = e.total_open_interest)
    (hn : e'.net_lp_pos = e.net_lp_pos) (hs : e'.lp_sum_abs = e.lp_sum_abs)
    (hm : e'.lp_max_abs = e.lp_max_abs) (hnum : e'.num_used_accounts = e.num_used_accounts)
    (hv : e'.vault = e.vault) (hi : e'.insurance_fund.balance = e.insurance_fund.balance)
    (hmax : e'.params.max_accounts = e.params.max_accounts) (hcc : e'.crank_cursor < M)
    (hgc : e'.gc_cursor < M) (hlc : e'.liq_cursor < M) : CanonInv M e' := by
  obtain ⟨⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, hcons, ⟨l, hch, hnd, hl, hlen⟩, hsz, husz, hnsz, hvb⟩,
    ⟨hmx, -, -, -⟩, hpa⟩ := hinv
  have hus : usedSlots M e' = usedSlots M e := usedSlots_congr hU
  have hac : ∀ i, acct e' i = acct e i := fun i => by unfold acct; rw [hA]
  have hiu : ∀ i, is_used M e' i = is_used M e i := is_used_congr hU
  have hsum : ∀ g : Account → Nat, slotSum M e' g = slotSum M e g := fun g => slotSum_congr g hU hA
  have hsumI : ∀ g : Account → Int, slotSumI M e' g = slotSumI M e g :=
    fun g => slotSumI_congr g hU hA
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨l, ?_, hnd, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩,
    ⟨by rw [hmax]; exact hmx, hcc, hgc, hlc⟩, ?_⟩
  · unfold sum_capital; rw [hc, hsum]; exact a1
  · unfold sum_pos_pnl; rw [hp, hsum]; exact a2
  · unfold sum_abs_pos; rw [ho, hsum]; exact a3
  · unfold sum_lp_pos; rw [hn, hsumI]; exact a4
  · unfold sum_lp_abs; rw [hs, hsum]; exact a5
  · intro i hi hlp; rw [hus] at hi; rw [hac] at hlp ⊢; rw [hm]; exact a6 i hi hlp
  · rw [hnum, hus]; exact a7
  · unfold Conservation at hcons ⊢; rw [hc, hi, hv]; exact hcons
  · rw [hN, hF]; exact hch
  · intro i hi; rw [hiu]; exact hl i hi
  · rw [hus]; exact hlen
  · rw [hA]; exact hsz
  · rw [hU]; exact husz
  · rw [hN]; exact hnsz
  · rw [hv]; exact hvb
  · intro i hi; rw [hiu] at hi; rw [hac]; exact hpa i hi

/-- The crank's state `e2` agrees with `e1` on every field the canonical invariant reads, with
    the cursors in range. -/
def sameView (e1 e2 : RiskEngine) : Bool :=
  decide (e2.accounts = e1.accounts) && decide (e2.used = e1.used) &&
  decide (e2.next_free = e1.next_free) && decide (e2.free_head = e1.free_head) &&
  decide (e2.c_tot = e1.c_tot) && decide (e2.pnl_pos_tot = e1.pnl_pos_tot) &&
  decide (e2.total_open_interest = e1.total_open_interest) &&
  decide (e2.net_lp_pos = e1.net_lp_pos) && decide (e2.lp_sum_abs = e1.lp_sum_abs) &&
  decide (e2.lp_max_abs = e1.lp_max_abs) &&
  decide (e2.num_used_accounts = e1.num_used_accounts) && decide (e2.vault = e1.vault) &&
  decide (e2.insurance_fund.balance = e1.insurance_fund.balance) &&
  decide (e2.params.max_accounts = e1.params.max_accounts) &&
  decide (e2.crank_cursor < 4) && decide (e2.gc_cursor < 4) && decide (e2.liq_cursor < 4)

theorem sameView_sound {e1 e2 : RiskEngine} (h : sameView e1 e2 = true) (hinv : CanonInv 4 e1) :
    CanonInv 4 e2 := by
  unfold sameView at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA, hU⟩, hN⟩, hF⟩, hc⟩, hp⟩, ho⟩, hn⟩, hs⟩, hm⟩, hnum⟩, hv⟩, hi⟩,
    hmax⟩, hcc⟩, hgc⟩, hlc⟩ := h
  exact canon_of_same hinv hA hU hN hF hc hp ho hn hs hm hnum hv hi hmax hcc hgc hlc

/-- The hypotheses of `FD.withdraw_flat_canon` for account `u` of `e`. -/
def flatOk (e : RiskEngine) (u : Nat) : Bool :=
  decide ((acct e u).position_size = 0) && decide (e.pnl_pos_tot ≤ U128_MAX) &&
  decide (e.pnl_pos_tot + clamp_pos_i128 (acct e u).pnl ≤ U128_MAX) &&
  decide (I128_MIN ≤ (acct e u).pnl) && decide ((acct e u).pnl < 2 ^ 127)

theorem flatOk_sound {e : RiskEngine} {u : Nat} (h : flatOk e u = true) :
    (acct e u).position_size = 0 ∧ e.pnl_pos_tot ≤ U128_MAX ∧
      e.pnl_pos_tot + clamp_pos_i128 (acct e u).pnl ≤ U128_MAX ∧
      I128_MIN ≤ (acct e u).pnl ∧ (acct e u).pnl < 2 ^ 127 := by
  unfold flatOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- The withdrawal's settlement prefix succeeds and leaves account `u` flat with capital at
    least `c`. -/
def preOk (e : RiskEngine) (u c : Nat) : Bool :=
  match withdrawPre 4 e u 100 1000000 with
  | .ok e3 => decide ((Local.acc e3 u).position_size = 0) && decide (c ≤ (Local.acc e3 u).capital)
  | .error _ => false

theorem preOk_sound {e : RiskEngine} {u c : Nat} (h : preOk e u c = true) :
    ∃ e3, withdrawPre 4 e u 100 1000000 = .ok e3 ∧ (Local.acc e3 u).position_size = 0 ∧
      c ≤ (Local.acc e3 u).capital := by
  unfold preOk at h
  split at h
  · next e3 hw =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨e3, hw, h.1, h.2⟩
  · cases h

/-- What the kernel checks for deposit `d`: the deposit and the crank at slot 100 succeed, the
    crank leaves every field the canonical invariant reads as the deposit left it (`sameView`),
    the account is then flat with the hypotheses of `FD.withdraw_flat_canon` (`flatOk`), and the
    withdrawal's settlement succeeds and leaves the account flat with capital at least `d/2`
    (`preOk`). -/
def h95CheckOf (S : Option (RiskEngine × Nat)) (d : Nat) : Bool :=
  match S with
  | some (e, user) =>
    match deposit 4 e user d 100 with
    | .ok e1 =>
      match (keeper_crank 4 user 100 1000000 0 false).exec e1 with
      | (.ok _, e2) => sameView e1 e2 && flatOk e2 user && preOk e2 user (d / 2)
      | (.error _, _) => false
    | .error _ => false
  | none => false

def h95Check (d : Nat) : Bool := h95CheckOf h95Pre d

/-- What a passing check says. -/
theorem h95CheckOf_sound {S : Option (RiskEngine × Nat)} {d : Nat} (h : h95CheckOf S d = true) :
    ∃ e user, S = some (e, user) ∧
      ∃ e1, deposit 4 e user d 100 = .ok e1 ∧
      ∃ out e2, (keeper_crank 4 user 100 1000000 0 false).exec e1 = (.ok out, e2) ∧
        sameView e1 e2 = true ∧ flatOk e2 user = true ∧ preOk e2 user (d / 2) = true := by
  cases S with
  | none => cases h
  | some p =>
    obtain ⟨e, user⟩ := p
    unfold h95CheckOf at h
    refine ⟨e, user, rfl, ?_⟩
    dsimp only at h
    split at h
    · next e1 hd =>
      refine ⟨e1, hd, ?_⟩
      split at h
      · next out e2 hx =>
        rw [Bool.and_eq_true, Bool.and_eq_true] at h
        exact ⟨out, e2, hx, h.1.1, h.1.2, h.2⟩
      · cases h
    · cases h

/-- Two adjacent checked ranges make one (a proof device for gluing the chunks; the lengths
    are explicit so that gluing never re-evaluates a check). -/
theorem allFrom_append {f : Int → Bool} : ∀ {m : Nat} {lo lo2 : Int} {n k : Nat},
    allFrom f lo m = true → allFrom f lo2 n = true → lo2 = lo + m → k = m + n →
      allFrom f lo k = true
  | 0, lo, lo2, n, k, _, h2, he, hk => by
    subst hk; rw [Nat.zero_add]; rw [he] at h2; simpa using h2
  | m + 1, lo, lo2, n, k, h1, h2, he, hk => by
    subst hk
    unfold allFrom at h1
    rw [Bool.and_eq_true] at h1
    rw [show m + 1 + n = (m + n) + 1 by omega]
    unfold allFrom
    rw [Bool.and_eq_true]
    exact ⟨h1.1, allFrom_append h1.2 h2 (by omega) rfl⟩

end ColadaEngine.Percolator.KaniFM
