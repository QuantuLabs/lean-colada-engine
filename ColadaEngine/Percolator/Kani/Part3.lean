/-
  Kani harnesses 99–147 of `percolator/tests/kani.rs`, restated for every `MAX_ACCOUNTS` and
  every value, about the executable model (`Percolator/*.lean`). Harness numbers are the
  order of `#[kani::proof]` in that file. See `docs/scope/r.md` for the harness ↔ theorem map.
-/
import ColadaEngine.Percolator.Proofs.Accounts

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator

/-! ## `set_pnl` / `set_capital` and conservation (harnesses 135, 142, 143, 144) -/

/-- Harness 142 (`kani.rs:7544`). Writing an account's PnL never moves a token: the vault,
    `c_tot` and the insurance fund are untouched, so `vault ≥ c_tot + insurance` survives any
    PnL write, of any size and sign. No hypothesis. -/
theorem set_pnl_frame (e : RiskEngine) (idx : Nat) (p : Int) :
    (set_pnl e idx p).vault = e.vault ∧ (set_pnl e idx p).c_tot = e.c_tot ∧
    (set_pnl e idx p).insurance_fund = e.insurance_fund := ⟨rfl, rfl, rfl⟩

/-- Harness 142: conservation is preserved by `set_pnl`. -/
theorem set_pnl_conservation (e : RiskEngine) (idx : Nat) (p : Int) (h : Conservation e) :
    Conservation (set_pnl e idx p) := h

/-- `u128::saturating_sub` never returns more than its left operand. -/
theorem u128_sat_sub_le_left (a b : Nat) : u128_sat_sub a b ≤ a := by
  unfold u128_sat_sub satU; split <;> (try split) <;> omega

/-- Harness 143 (`kani.rs:7600`). Lowering an account's capital (fee, loss, liquidation) can
    only lower `c_tot`, so the vault keeps covering capital plus insurance. Holds for every
    engine, also when `c_tot` is already out of step with the accounts (the saturating
    subtraction floors at 0). Hypothesis `hdec`: the caller lowers capital (the harness's own
    case; an increase must be backed by a vault inflow, which `set_capital` does not do). -/
theorem set_capital_decrease_conservation (e : RiskEngine) (idx new : Nat)
    (hdec : new ≤ (acct e idx).capital) (h : Conservation e) :
    Conservation (set_capital e idx new) := by
  unfold Conservation at *
  show (if new ≥ (acct e idx).capital then u128_sat_add e.c_tot (new - (acct e idx).capital)
      else u128_sat_sub e.c_tot ((acct e idx).capital - new)) + e.insurance_fund.balance ≤ e.vault
  split
  · have : new - (acct e idx).capital = 0 := by omega
    rw [this]
    have := u128_sat_add_le e.c_tot 0
    omega
  · have := u128_sat_sub_le_left e.c_tot ((acct e idx).capital - new)
    omega

/-- Harness 144 (`kani.rs:7630`). `set_capital` moves `c_tot` by exactly the change of the
    account's capital, up or down, for every amount. Hypotheses: the aggregates are exact and
    the slot is used (what `add_user` gives the harness); `hno`: an increase does
    not push `c_tot` past `u128::MAX` — Rust saturates there and would then lose track
    (callers only raise capital after a checked vault inflow, and `c_tot ≤ vault ≤ u128::MAX`). -/
theorem set_capital_c_tot_delta {M : Nat} (e : RiskEngine) (idx new : Nat)
    (hu : is_used M e idx = true) (h : AggregatesExact M e)
    (hct : e.c_tot ≤ U128_MAX)
    (hno : (acct e idx).capital ≤ new → e.c_tot + (new - (acct e idx).capital) ≤ U128_MAX) :
    (set_capital e idx new).c_tot + (acct e idx).capital = e.c_tot + new := by
  have hle : (acct e idx).capital ≤ e.c_tot := h.1 ▸ le_slotSum M e idx (·.capital) hu
  show (if new ≥ (acct e idx).capital then u128_sat_add e.c_tot (new - (acct e idx).capital)
      else u128_sat_sub e.c_tot ((acct e idx).capital - new)) + (acct e idx).capital = e.c_tot + new
  split
  · rw [u128_sat_add_eq (hno (by omega))]; omega
  · rw [u128_sat_sub_eq hct]; omega

/-- Harness 135 (`kani.rs:7159`, `should_panic`). Writing a used account's PnL directly,
    without `set_pnl`, keeps the aggregates exact ONLY when the positive part of the PnL is
    unchanged: any change of profit that bypasses `set_pnl` leaves `pnl_pos_tot` (and so the
    haircut) wrong. This is the exact condition under which the negative harness fails; its
    `new ≠ old` assumption alone is not enough (two different losses keep the invariant).
    Hypotheses: exact aggregates before, slot used and in the slab. -/
theorem direct_pnl_write_breaks_aggregates {M : Nat} (e : RiskEngine) (idx : Nat) (p : Int)
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) (h : AggregatesExact M e)
    (h' : AggregatesExact M (setAcct e idx { acct e idx with pnl := p })) :
    clamp_pos_i128 p = clamp_pos_i128 (acct e idx).pnl := by
  generalize hA : ({ acct e idx with pnl := p } : Account) = A at h'
  have hp : A.pnl = p := by rw [← hA]
  have s := (sums_setAcct (M := M) (a := A) hsz hu).2.1
  have h1 := h.2.1
  have h2 := h'.2.1
  have : (setAcct e idx A).pnl_pos_tot = e.pnl_pos_tot := rfl
  rw [hp] at s
  omega

/-- Harness 135, both directions: a direct PnL write keeps every aggregate exact if and only if
    it leaves the account's positive PnL unchanged. -/
theorem direct_pnl_write_keeps_aggregates_iff {M : Nat} (e : RiskEngine) (idx : Nat) (p : Int)
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) (h : AggregatesExact M e) :
    AggregatesExact M (setAcct e idx { acct e idx with pnl := p }) ↔
      clamp_pos_i128 p = clamp_pos_i128 (acct e idx).pnl := by
  constructor
  · exact direct_pnl_write_breaks_aggregates e idx p hsz hu h
  · intro hp
    apply aggregates_of_setAcct (E := setAcct e idx { acct e idx with pnl := p })
      (a := { acct e idx with pnl := p }) hsz hu h rfl rfl
    all_goals first | rfl | exact Nat.le_refl _ | exact lp_max_of_used h hu | skip
    show e.pnl_pos_tot + clamp_pos_i128 (acct e idx).pnl = e.pnl_pos_tot + clamp_pos_i128 p
    rw [hp]

/-! ## Force-close through `set_pnl` (harnesses 130, 131) -/

/-- The force-close step that harnesses 130/131 hand-write (`kani.rs:6949`, `:7002`): realize
    the PnL through `set_pnl`, zero the position and entry price, and remove the position from
    the open interest. -/
def forceCloseStep (e : RiskEngine) (idx : Nat) (new_pnl : Int) : RiskEngine :=
  let e1 := set_pnl e idx new_pnl
  { setAcct e1 idx { acct e1 idx with position_size := 0, entry_price := 0 } with
    total_open_interest := e.total_open_interest - (acct e idx).position_size.natAbs }

/-- Harnesses 130 and 131. Closing a user position by writing the realized PnL through
    `set_pnl` keeps every aggregate exact — `c_tot`, `pnl_pos_tot`, open interest, the LP
    sums — whatever the old PnL, the position and the settlement price (Kani: |pos| < 10⁴,
    prices < 10⁷, ≤ 2 accounts). So the haircut, which reads `pnl_pos_tot`, stays correct after
    any number of force-closes (131 is two applications). Hypotheses: exact aggregates before;
    slot used and in the slab; the account is not an LP (the harnesses close users; an LP close
    must also move `net_lp_pos`, which this step does not); `hno`: `pnl_pos_tot + max(new, 0)`
    fits `u128` (Rust's `set_pnl` saturates there — see `docs/scope/r.md`, Open). -/
theorem force_close_aggregates {M : Nat} (e : RiskEngine) (idx : Nat) (new_pnl : Int)
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) (h : AggregatesExact M e)
    (hlp : (acct e idx).is_lp = false)
    (hno : e.pnl_pos_tot + clamp_pos_i128 new_pnl ≤ U128_MAX) :
    AggregatesExact M (forceCloseStep e idx new_pnl) := by
  have h1 : AggregatesExact M (set_pnl e idx new_pnl) := set_pnl_aggregates hsz hu h hno
  have hsz1 : idx < (set_pnl e idx new_pnl).accounts.size := by
    show idx < (setAcct _ idx _).accounts.size
    rw [size_setAcct]; exact hsz
  have hu1 : is_used M (set_pnl e idx new_pnl) idx = true := hu
  have ha1 : acct (set_pnl e idx new_pnl) idx = { acct e idx with pnl := new_pnl } :=
    acct_setAcct_self _ idx _ hsz
  have hoi : (acct e idx).position_size.natAbs ≤ e.total_open_interest :=
    h.2.2.1 ▸ le_slotSum M e idx (fun a => a.position_size.natAbs) hu
  have hlp1 : (acct (set_pnl e idx new_pnl) idx).is_lp = false := by rw [ha1]; exact hlp
  have hoi1 : (set_pnl e idx new_pnl).total_open_interest = e.total_open_interest := rfl
  apply aggregates_of_setAcct (e := set_pnl e idx new_pnl) (E := forceCloseStep e idx new_pnl)
    (a := { acct (set_pnl e idx new_pnl) idx with position_size := 0, entry_price := 0 })
    hsz1 hu1 h1 rfl rfl rfl rfl
  · show e.total_open_interest - (acct e idx).position_size.natAbs +
        (acct (set_pnl e idx new_pnl) idx).position_size.natAbs =
      (set_pnl e idx new_pnl).total_open_interest + (0 : Int).natAbs
    rw [ha1, hoi1]; simp only [Int.natAbs_zero]; omega
  · show (set_pnl e idx new_pnl).net_lp_pos + _ = (set_pnl e idx new_pnl).net_lp_pos + _
    simp only [hlp1, Account.is_lp] at *
    simp [hlp1]
  · show (set_pnl e idx new_pnl).lp_sum_abs + _ = (set_pnl e idx new_pnl).lp_sum_abs + _
    simp only [hlp1, Account.is_lp] at *
    simp [hlp1]
  · intro hl; simp [Account.is_lp] at hl hlp1; simp_all
  · exact Nat.le_refl _
  · rfl

/-! ## A new engine (harness 141) -/

/-- No slot of a freshly created engine is in use. -/
theorem is_used_new {M : Nat} {p : RiskParams} {e : RiskEngine} (h : RiskEngine.new M p = some e)
    (i : Nat) : is_used M e i = false := by
  unfold RiskEngine.new at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨_, _, rfl⟩ := h
  unfold is_used
  split
  · rfl
  · simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> simp

/-- Harness 141 (`kani.rs:7518`). A freshly created engine holds no tokens and owes none:
    vault, `c_tot` and insurance are 0, so `vault ≥ c_tot + insurance`, and every O(1)
    aggregate equals its account-level sum (all zero, no slot used), for every `MAX_ACCOUNTS`
    and every parameter set `new` accepts. Kani's structural and per-account parts of
    `canonical_inv` (free list, account widths) are not restated here (`docs/scope/r.md`). -/
theorem new_inv {M : Nat} {p : RiskParams} {e : RiskEngine} (h : RiskEngine.new M p = some e) :
    e.vault = 0 ∧ e.c_tot = 0 ∧ e.insurance_fund.balance = 0 ∧ Conservation e ∧
      AggregatesExact M e := by
  have hs : usedSlots M e = [] := by
    unfold usedSlots
    simp [is_used_new h]
  have hz : e.vault = 0 ∧ e.c_tot = 0 ∧ e.insurance_fund.balance = 0 ∧ e.pnl_pos_tot = 0 ∧
      e.total_open_interest = 0 ∧ e.net_lp_pos = 0 ∧ e.lp_sum_abs = 0 ∧
      e.num_used_accounts = 0 := by
    unfold RiskEngine.new at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    simp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hz
  refine ⟨h1, h2, h3, by unfold Conservation; omega, ?_⟩
  unfold AggregatesExact sum_capital sum_pos_pnl sum_abs_pos sum_lp_pos sum_lp_abs slotSum slotSumI
  simp [hs, h2, h4, h5, h6, h7, h8]

/-! ## The haircut in closed form (harnesses 103, 104) -/

/-- Harness 103 (`kani.rs:5303`). When some account has profit, the haircut is exactly
    `min(Residual, pnl_pos_tot) / pnl_pos_tot` with `Residual = vault ∸ c_tot ∸ insurance`:
    profit is paid in full when the surplus covers it, and otherwise the whole surplus — no more,
    no less — is shared pro rata. Holds for every value, including when `c_tot + insurance`
    overflows `u128` (Rust's saturating obligations sum then gives a zero residual, as the exact
    formula does). Hypotheses: the vault is a `u128` (`RiskEngine.WF`); `hp` selects the branch
    that computes a ratio (else it is `(1, 1)` by definition). Kani bounded every value by 10⁵. -/
theorem haircut_ratio_closed_form (e : RiskEngine) (hv : e.vault ≤ U128_MAX)
    (hp : e.pnl_pos_tot ≠ 0) :
    (haircut_ratio e).1 = min (e.vault - e.c_tot - e.insurance_fund.balance) e.pnl_pos_tot ∧
      (haircut_ratio e).2 = e.pnl_pos_tot := by
  have hs2 : u128_sat_add e.c_tot e.insurance_fund.balance = e.c_tot + e.insurance_fund.balance ∨
      (u128_sat_add e.c_tot e.insurance_fund.balance = U128_MAX ∧
        e.c_tot + e.insurance_fund.balance > U128_MAX) := by
    unfold u128_sat_add satU U128_MAX; split <;> (try split) <;> omega
  simp only [haircut_ratio, hp, ite_false, signed_residual]
  generalize U128_MAX = m at *
  by_cases hge : e.vault ≥ u128_sat_add e.c_tot e.insurance_fund.balance
  · simp only [hge, ite_true]
    refine ⟨?_, trivial⟩
    rcases hs2 with h | ⟨h, h'⟩
    · rw [h]; congr 1; omega
    · rw [h]
      have h0 : e.vault - e.c_tot - e.insurance_fund.balance = 0 := by omega
      have h1 : e.vault - m = 0 := by omega
      rw [h0, h1]
  · simp only [hge, ite_false, Bool.false_eq_true]
    refine ⟨?_, trivial⟩
    have h0 : e.vault - e.c_tot - e.insurance_fund.balance = 0 := by
      rcases hs2 with h | ⟨h, h'⟩ <;> omega
    rw [h0]

/-- Harness 104, non-vacuity clause (`kani.rs:5382`). When the surplus does not cover all
    profit (`Residual < pnl_pos_tot`), every account in profit is paid STRICTLY less than its
    profit: an under-backed market never pays any winner in full. Hypotheses: the vault is a
    `u128` (`RiskEngine.WF`); `hres`: the market is under-backed. Kani also assumed
    `pnl ≤ pnl_pos_tot`; it is not needed. -/
theorem effective_pos_pnl_lt_when_underbacked (e : RiskEngine) (pnl : Int)
    (hv : e.vault ≤ U128_MAX) (hpos : 0 < pnl)
    (hres : e.vault - e.c_tot - e.insurance_fund.balance < e.pnl_pos_tot) :
    effective_pos_pnl e pnl < pnl.toNat := by
  have hp : e.pnl_pos_tot ≠ 0 := by omega
  obtain ⟨h1, h2⟩ := haircut_ratio_closed_form e hv hp
  have hnum : (haircut_ratio e).1 < (haircut_ratio e).2 := by
    rw [h1, h2]; exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hres
  have hden : 0 < (haircut_ratio e).2 := by rw [h2]; omega
  unfold effective_pos_pnl
  simp only [show ¬ pnl ≤ 0 from by omega, ite_false]
  have hd : (haircut_ratio e).2 ≠ 0 := by omega
  simp only [hd, ite_false]
  have hm := mul_u128_le pnl.toNat (haircut_ratio e).1
  generalize (haircut_ratio e).1 = a at *
  generalize (haircut_ratio e).2 = b at *
  have hpt : 0 < pnl.toNat := by omega
  have hlt : pnl.toNat * a < pnl.toNat * b := Nat.mul_lt_mul_of_pos_left hnum hpt
  have : mul_u128 pnl.toNat a < pnl.toNat * b := Nat.lt_of_le_of_lt hm hlt
  exact (Nat.div_lt_iff_lt_mul hden).2 this

/-! ## Haircut payouts are backed (harness 107, upper half) -/

theorem div_add_div_le (a b d : Nat) : a / d + b / d ≤ (a + b) / d := by
  by_cases hd : d = 0
  · subst hd; simp
  · apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).2
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a d) (Nat.div_mul_le_self b d)

theorem sum_map_div_le (l : List Nat) (f : Nat → Nat) (d : Nat) :
    (l.map (fun i => f i / d)).sum ≤ (l.map f).sum / d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (div_add_div_le _ _ _)

theorem sum_map_le_map (l : List Nat) (f g : Nat → Nat) (h : ∀ i, f i ≤ g i) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (h x) ih

theorem sum_map_mul_right (l : List Nat) (f : Nat → Nat) (c : Nat) :
    (l.map (fun i => f i * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

/-- One account's haircut profit is at most its exact pro-rata share
    `max(pnl, 0) · h_num / h_den` (the saturating product can only lower it). -/
theorem effective_pos_pnl_le_share (e : RiskEngine) (pnl : Int) (hp : e.pnl_pos_tot ≠ 0) :
    effective_pos_pnl e pnl ≤ clamp_pos_i128 pnl * (haircut_ratio e).1 / e.pnl_pos_tot := by
  have h2 : (haircut_ratio e).2 = e.pnl_pos_tot := by simp [haircut_ratio, hp]
  unfold effective_pos_pnl clamp_pos_i128
  split
  · exact Nat.zero_le _
  · rename_i hn
    simp only [show pnl > 0 from by omega, ite_true]
    rw [h2]
    simp only [hp, ite_false]
    exact Nat.div_le_div_right (mul_u128_le _ _)

/-- Harness 107 (`kani.rs:5625`), the safety half, for every engine and any number of accounts.
    The haircut profits of ALL used accounts together never exceed the vault surplus
    `vault ∸ c_tot ∸ insurance` (nor the total profit): however many winners there are and
    however the floors fall, the engine can never promise more profit than it holds beyond
    capital and insurance. Kani checked two accounts with PnL ≤ 100 and vault ≤ 400.
    Hypotheses: the vault is a `u128` and the aggregates are exact (`pnl_pos_tot = Σ max(pnl,0)`,
    which every operation maintains). -/
theorem sum_effective_pos_pnl_le_residual {M : Nat} (e : RiskEngine) (hv : e.vault ≤ U128_MAX)
    (h : AggregatesExact M e) :
    ((usedSlots M e).map (fun i => effective_pos_pnl e (acct e i).pnl)).sum ≤
      min (e.vault - e.c_tot - e.insurance_fund.balance) e.pnl_pos_tot := by
  have hagg : e.pnl_pos_tot = ((usedSlots M e).map (fun i => clamp_pos_i128 (acct e i).pnl)).sum :=
    h.2.1
  by_cases hp : e.pnl_pos_tot = 0
  · have := sum_map_le_map (usedSlots M e) (fun i => effective_pos_pnl e (acct e i).pnl)
      (fun i => clamp_pos_i128 (acct e i).pnl) (fun i => effective_pos_pnl_le e _)
    omega
  · obtain ⟨h1, _⟩ := haircut_ratio_closed_form e hv hp
    have s1 := sum_map_le_map (usedSlots M e) (fun i => effective_pos_pnl e (acct e i).pnl)
      (fun i => clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1 / e.pnl_pos_tot)
      (fun i => effective_pos_pnl_le_share e _ hp)
    have s2 := sum_map_div_le (usedSlots M e)
      (fun i => clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1) e.pnl_pos_tot
    rw [sum_map_mul_right, ← hagg, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)] at s2
    rw [← h1]
    exact Nat.le_trans s1 s2

/-! ## Haircut payouts: the rounding slack (harness 107, lower half) -/

theorem sum_le_sum_div_mul_add (l : List Nat) (f : Nat → Nat) (d : Nat) (hd : 0 < d) :
    (l.map f).sum ≤ (l.map (fun i => f i / d)).sum * d +
      (l.map (fun i => if f i = 0 then 0 else 1)).sum * (d - 1) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    have hx : f x ≤ f x / d * d + (if f x = 0 then 0 else 1) * (d - 1) := by
      have h1 := Nat.div_add_mod (f x) d
      have h2 := Nat.mod_lt (f x) hd
      rw [Nat.mul_comm (f x / d) d]
      split
      · omega
      · omega
    omega

theorem mul_u128_eq_of_le {a b : Nat} (h : a * b ≤ U128_MAX) : mul_u128 a b = a * b := by
  unfold mul_u128 u128_sat_mul satU
  rw [← Int.natCast_mul]
  generalize a * b = m at *
  unfold U128_MAX at h
  split <;> (try split) <;> omega

/-- One account's haircut profit is exactly its pro-rata share `⌊max(pnl,0)·h_num / h_den⌋`
    when that product fits in `u128`. -/
theorem effective_pos_pnl_eq_share (e : RiskEngine) (pnl : Int) (hp : e.pnl_pos_tot ≠ 0)
    (hfit : clamp_pos_i128 pnl * (haircut_ratio e).1 ≤ U128_MAX) :
    effective_pos_pnl e pnl = clamp_pos_i128 pnl * (haircut_ratio e).1 / e.pnl_pos_tot := by
  have h2 : (haircut_ratio e).2 = e.pnl_pos_tot := by simp [haircut_ratio, hp]
  unfold effective_pos_pnl
  unfold clamp_pos_i128 at hfit ⊢
  split
  · rename_i hn; simp [show ¬ pnl > 0 from by omega]
  · rename_i hn
    simp only [show pnl > 0 from by omega, ite_true] at hfit ⊢
    rw [h2]
    simp only [hp, ite_false]
    rw [mul_u128_eq_of_le hfit]

/-- Harness 107 (`kani.rs:5625`), the liveness half. When the market is under-backed
    (`Residual ≤ pnl_pos_tot`) and every account's product `max(pnl,0) · h_num` fits in `u128`,
    the haircut profits of all used accounts together fall short of the surplus by LESS than the
    number `K` of accounts in profit: rounding (one floor per account) is the only loss. Kani
    checked K = 2 with PnL ≤ 100. The product hypothesis `hfit` cannot be dropped: without it the
    statement is false (`result.md`, Finding F1: vault 10¹⁹, one account with PnL 4·10¹⁹ is paid
    8.5·10¹⁸ of a 10¹⁹ surplus). Other hypotheses: vault a `u128`, exact aggregates, some profit. -/
theorem sum_eq_zero_of_count_zero (l : List Nat) (g : Nat → Nat)
    (h : (l.map (fun i => if g i = 0 then 0 else 1)).sum = 0) : (l.map g).sum = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons] at h ⊢
    have hx : g x = 0 := by
      by_cases hg : g x = 0
      · exact hg
      · simp [hg] at h
    have hl : (l.map (fun i => if g i = 0 then 0 else 1)).sum = 0 := by
      simp only [hx, ite_true] at h; omega
    rw [hx, ih hl]

theorem residual_lt_sum_effective_add_count {M : Nat} (e : RiskEngine) (hv : e.vault ≤ U128_MAX)
    (h : AggregatesExact M e) (hp : e.pnl_pos_tot ≠ 0)
    (hres : e.vault - e.c_tot - e.insurance_fund.balance ≤ e.pnl_pos_tot)
    (hfit : ∀ i ∈ usedSlots M e, clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1 ≤ U128_MAX) :
    e.vault - e.c_tot - e.insurance_fund.balance <
      ((usedSlots M e).map (fun i => effective_pos_pnl e (acct e i).pnl)).sum +
      ((usedSlots M e).map (fun i => if clamp_pos_i128 (acct e i).pnl = 0 then 0 else 1)).sum := by
  obtain ⟨h1, _⟩ := haircut_ratio_closed_form e hv hp
  have hR : (haircut_ratio e).1 = e.vault - e.c_tot - e.insurance_fund.balance := by
    rw [h1]; exact Nat.min_eq_left hres
  have hagg : e.pnl_pos_tot = ((usedSlots M e).map (fun i => clamp_pos_i128 (acct e i).pnl)).sum :=
    h.2.1
  have heff : (usedSlots M e).map (fun i => effective_pos_pnl e (acct e i).pnl) =
      (usedSlots M e).map (fun i => clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1 /
        e.pnl_pos_tot) :=
    List.map_congr_left (fun i hi => effective_pos_pnl_eq_share e _ hp (hfit i hi))
  have hcnt : ((usedSlots M e).map (fun i => if clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1 = 0
      then 0 else 1)).sum ≤
      ((usedSlots M e).map (fun i => if clamp_pos_i128 (acct e i).pnl = 0 then 0 else 1)).sum :=
    sum_map_le_map _ _ _ (fun i => by
      by_cases hc : clamp_pos_i128 (acct e i).pnl = 0
      · simp [hc]
      · simp only [hc, ite_false]; split <;> omega)
  have hK1 : 0 < ((usedSlots M e).map
      (fun i => if clamp_pos_i128 (acct e i).pnl = 0 then 0 else 1)).sum := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact hp (hagg.trans (sum_eq_zero_of_count_zero _ _ hz))
  have key := sum_le_sum_div_mul_add (usedSlots M e)
    (fun i => clamp_pos_i128 (acct e i).pnl * (haircut_ratio e).1) e.pnl_pos_tot
    (Nat.pos_of_ne_zero hp)
  rw [sum_map_mul_right, ← hagg, ← heff] at key
  rw [hR] at key hcnt
  generalize e.vault - e.c_tot - e.insurance_fund.balance = R at *
  generalize ((usedSlots M e).map (fun i => effective_pos_pnl e (acct e i).pnl)).sum = S at *
  generalize ((usedSlots M e).map (fun i => if clamp_pos_i128 (acct e i).pnl = 0 then 0 else 1)).sum
    = K at *
  generalize ((usedSlots M e).map (fun i => if clamp_pos_i128 (acct e i).pnl * R = 0
    then 0 else 1)).sum = K' at *
  generalize e.pnl_pos_tot = P at *
  have hP : 0 < P := Nat.pos_of_ne_zero hp
  have hK : K' * (P - 1) ≤ K * (P - 1) := Nat.mul_le_mul_right _ hcnt
  have h3 : K * (P - 1) < K * P := Nat.mul_lt_mul_of_pos_left (by omega) hK1
  have h4 : P * R < S * P + K * P := by omega
  have : R * P < (S + K) * P := by rw [Nat.add_mul, Nat.mul_comm R P]; exact h4
  exact Nat.lt_of_mul_lt_mul_right this

/-! ## A new engine's free list (harness 141, structural part) -/

theorem getD_initial_next_free {M i : Nat} (hi : i < M) :
    (initial_next_free M).getD i 0 = if i + 1 < M then usize_as_u16 (i + 1) else U16_MAX := by
  unfold initial_next_free
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hi]

theorem freeChain_initial {M : Nat} (hM : M ≤ U16_MAX) :
    ∀ n i, i + n = M → 0 < n → FreeChain (initial_next_free M) i (List.range' i n) := by
  intro n
  induction n with
  | zero => intro i _ h; omega
  | succ n ih =>
    intro i hin _
    rw [List.range'_succ]
    have hi : i < M := by omega
    apply FreeChain.cons (by unfold U16_MAX at hM ⊢; omega)
    rw [getD_initial_next_free hi]
    by_cases hn : n = 0
    · subst hn
      rw [if_neg (by omega)]
      exact FreeChain.nil
    · rw [if_pos (by omega)]
      have hu : usize_as_u16 (i + 1) = i + 1 := by
        unfold usize_as_u16 wrapU
        unfold U16_MAX at hM
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      rw [hu]
      exact ih (i + 1) (by omega) (by omega)

/-- Harness 141 (`kani.rs:7518`), structural part. A freshly created engine's free list runs
    `0 → 1 → … → MAX_ACCOUNTS−1 → sentinel`: no cycle, every slot free and listed once, free +
    used = `MAX_ACCOUNTS`. Hypotheses: `1 ≤ MAX_ACCOUNTS < u16::MAX` — slot `u16::MAX` would
    collide with the sentinel (Rust only asserts a power of two; the shipped sizes 4/64/4096
    satisfy it). -/
theorem new_freeListOK {M : Nat} {p : RiskParams} {e : RiskEngine} (h : RiskEngine.new M p = some e)
    (h1 : 1 ≤ M) (hM : M < U16_MAX) : FreeListOK M e := by
  have hs : usedSlots M e = [] := by unfold usedSlots; simp [is_used_new h]
  have hfh : e.free_head = 0 ∧ e.next_free = initial_next_free M := by
    unfold RiskEngine.new at h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  refine ⟨List.range M, ?_, List.nodup_range, ?_, ?_⟩
  · rw [hfh.1, hfh.2, List.range_eq_range']
    exact freeChain_initial (Nat.le_of_lt hM) M 0 (by omega) (by omega)
  · intro i hi
    exact ⟨List.mem_range.1 hi, is_used_new h i⟩
  · rw [hs]; simp

end ColadaEngine.Percolator.Kani
