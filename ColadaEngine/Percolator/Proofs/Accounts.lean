/-
  Proofs about the account slab, the haircut and the fee operations
  (`Percolator/Aggregates.lean`, `Accounts.lean`, `Fees.lean`).
-/
import ColadaEngine.Percolator.Fees

namespace ColadaEngine.Percolator

/-! ## Saturating arithmetic below the bound is exact -/

theorem u128_sat_add_eq {a b : Nat} (h : a + b ≤ U128_MAX) : u128_sat_add a b = a + b := by
  unfold u128_sat_add satU U128_MAX at *
  split <;> (try split) <;> omega

theorem u128_sat_add_le (a b : Nat) : u128_sat_add a b ≤ a + b := by
  unfold u128_sat_add satU
  split <;> (try split) <;> omega

theorem u128_sat_sub_eq {a b : Nat} (h : a ≤ U128_MAX) : u128_sat_sub a b = a - b := by
  unfold u128_sat_sub satU U128_MAX at *
  split <;> (try split) <;> omega

theorem u128_sat_sub_le (a b : Nat) : u128_sat_sub a b ≤ a := by
  unfold u128_sat_sub satU
  split <;> (try split) <;> omega

theorem u128_checked_add_isSome {a b : Nat} (h : (u128_checked_add a b).isSome = true) :
    a + b ≤ U128_MAX := by
  unfold u128_checked_add chkU at h
  unfold U128_MAX
  split at h <;> simp_all <;> omega

theorem mul_u128_le (a b : Nat) : mul_u128 a b ≤ a * b := by
  unfold mul_u128 u128_sat_mul satU
  split <;> (try split) <;> omega

/-! ## Haircut -/

/-- The haircut is a fraction in `[0, 1]` with a non-zero denominator: no account is ever
    credited more than its full positive PnL, and the division never fails. -/
theorem haircut_ratio_le_one (e : RiskEngine) :
    (haircut_ratio e).1 ≤ (haircut_ratio e).2 ∧ 0 < (haircut_ratio e).2 := by
  by_cases h : e.pnl_pos_tot = 0
  · simp [haircut_ratio, h]
  · simp only [haircut_ratio, h, ite_false]
    exact ⟨Nat.min_le_right _ _, Nat.pos_of_ne_zero h⟩

/-- When some account has profit, the haircut numerator never exceeds the vault surplus
    `V − (C_tot + I)` (zero when there is none): positive PnL is only paid out of tokens that are
    neither capital nor insurance. Hypotheses: the vault is a `u128` (`RiskEngine.WF`);
    `pnl_pos_tot ≠ 0` selects the branch where the ratio is computed (else it is `(1, 1)`). -/
theorem haircut_num_le_residual (e : RiskEngine) (hv : e.vault ≤ U128_MAX)
    (hp : e.pnl_pos_tot ≠ 0) :
    (haircut_ratio e).1 ≤ e.vault - (e.c_tot + e.insurance_fund.balance) := by
  have hs2 : u128_sat_add e.c_tot e.insurance_fund.balance = e.c_tot + e.insurance_fund.balance ∨
      u128_sat_add e.c_tot e.insurance_fund.balance = U128_MAX := by
    unfold u128_sat_add satU U128_MAX; split <;> (try split) <;> omega
  simp only [haircut_ratio, hp, ite_false, signed_residual]
  unfold U128_MAX at *
  by_cases hge : e.vault ≥ u128_sat_add e.c_tot e.insurance_fund.balance
  · simp only [hge, ite_true]
    omega
  · simp only [hge, ite_false, Bool.false_eq_true]
    omega

/-- An account's haircut profit never exceeds its actual positive PnL. -/
theorem effective_pos_pnl_le (e : RiskEngine) (pnl : Int) :
    effective_pos_pnl e pnl ≤ clamp_pos_i128 pnl := by
  unfold effective_pos_pnl clamp_pos_i128
  have ⟨h1, h2⟩ := haircut_ratio_le_one e
  split
  · simp
  · rename_i hpnl
    simp only [show pnl > 0 from by omega, ite_true]
    split
    · simp
    · have hm := mul_u128_le pnl.toNat (haircut_ratio e).1
      calc mul_u128 pnl.toNat (haircut_ratio e).1 / (haircut_ratio e).2
          ≤ pnl.toNat * (haircut_ratio e).1 / (haircut_ratio e).2 := Nat.div_le_div_right hm
        _ ≤ pnl.toNat * (haircut_ratio e).2 / (haircut_ratio e).2 :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ h1)
        _ = pnl.toNat := Nat.mul_div_cancel _ h2
theorem satI_ge (x : Int) : I128_MIN ≤ satI 128 x := by
  unfold satI I128_MIN; split <;> (try split) <;> omega
theorem satI_le (x : Int) : satI 128 x ≤ I128_MAX := by
  unfold satI I128_MAX; split <;> (try split) <;> omega
/-- A saturating `i128` result is either below the exact value (and in range) or the minimum. -/
theorem satI_cases (x : Int) : (satI 128 x ≤ x ∧ I128_MIN ≤ satI 128 x) ∨ satI 128 x = I128_MIN := by
  unfold satI I128_MIN; split <;> (try split) <;> omega

/-- An account's effective equity (capital, minus losses, plus haircut profit) never exceeds
    its un-haircut equity `max(0, capital + pnl)`, for every input, saturation included: the
    haircut and the clamps only ever take value away. -/
theorem effective_equity_le (e : RiskEngine) (a : Account) :
    effective_equity e a ≤ ((a.capital : Int) + a.pnl).toNat := by
  have hf := effective_pos_pnl_le e a.pnl
  have hb : (0 < a.pnl ∧ (clamp_pos_i128 a.pnl : Int) = a.pnl) ∨
      (a.pnl ≤ 0 ∧ clamp_pos_i128 a.pnl = 0) := by
    unfold clamp_pos_i128; split <;> omega
  have hm : (a.pnl ≤ 0 ∧ min a.pnl 0 = a.pnl) ∨ (0 < a.pnl ∧ min a.pnl 0 = 0) := by
    by_cases h : a.pnl ≤ 0
    · exact Or.inl ⟨h, Int.min_eq_left h⟩
    · exact Or.inr ⟨by omega, Int.min_eq_right (by omega)⟩
  have hc1 : u128_to_i128_clamped a.capital ≤ a.capital := by
    unfold u128_to_i128_clamped; split <;> omega
  have hc2 : u128_to_i128_clamped (effective_pos_pnl e a.pnl) ≤ effective_pos_pnl e a.pnl := by
    unfold u128_to_i128_clamped; split <;> omega
  have hc3 : 0 ≤ u128_to_i128_clamped (effective_pos_pnl e a.pnl) := by
    unfold u128_to_i128_clamped I128_MAX; split <;> omega
  have hc4 : u128_to_i128_clamped (effective_pos_pnl e a.pnl) ≤ I128_MAX := by
    unfold u128_to_i128_clamped; split <;> omega
  unfold effective_equity i128_sat_add
  dsimp only
  generalize u128_to_i128_clamped a.capital = c at *
  generalize u128_to_i128_clamped (effective_pos_pnl e a.pnl) = f at *
  generalize min a.pnl 0 = n at *
  have hs1 := satI_cases (c + n)
  generalize satI 128 (c + n) = s1 at *
  have hs2 := satI_cases (s1 + f)
  generalize satI 128 (s1 + f) = s2 at *
  unfold I128_MIN I128_MAX at *
  split <;> omega
/-! ## Sums over a duplicate-free list under a one-point change -/

theorem sum_map_update_nat {l : List Nat} (hl : l.Nodup) {idx : Nat} (hidx : idx ∈ l)
    (f g : Nat → Nat) (h : ∀ i, i ≠ idx → f i = g i) :
    (l.map f).sum + g idx = (l.map g).sum + f idx := by
  induction l with
  | nil => cases hidx
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : x = idx
    · subst hx
      have : l.map f = l.map g :=
        List.map_congr_left (fun i hi => h i (fun he => hl.1 (he ▸ hi)))
      rw [this]; omega
    · have hi : idx ∈ l := by
        cases hidx with
        | head => exact absurd rfl hx
        | tail _ h' => exact h'
      have := ih hl.2 hi
      rw [h x hx]; omega

theorem sum_map_update_int {l : List Nat} (hl : l.Nodup) {idx : Nat} (hidx : idx ∈ l)
    (f g : Nat → Int) (h : ∀ i, i ≠ idx → f i = g i) :
    (l.map f).sum + g idx = (l.map g).sum + f idx := by
  induction l with
  | nil => cases hidx
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : x = idx
    · subst hx
      have : l.map f = l.map g :=
        List.map_congr_left (fun i hi => h i (fun he => hl.1 (he ▸ hi)))
      rw [this]; omega
    · have hi : idx ∈ l := by
        cases hidx with
        | head => exact absurd rfl hx
        | tail _ h' => exact h'
      have := ih hl.2 hi
      rw [h x hx]; omega

/-- Filtering with a predicate that additionally admits one new element `idx` adds exactly its
    term to the sum. -/
theorem sum_filter_insert_nat {l : List Nat} (hl : l.Nodup) {idx : Nat} (hidx : idx ∈ l)
    (p q : Nat → Bool) (hp : p idx = false) (hq : q idx = true) (hpq : ∀ i, i ≠ idx → q i = p i)
    (g : Nat → Nat) :
    ((l.filter q).map g).sum = ((l.filter p).map g).sum + g idx := by
  induction l with
  | nil => cases hidx
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    by_cases hx : x = idx
    · subst hx
      have : l.filter q = l.filter p :=
        List.filter_congr (fun i hi => hpq i (fun he => hl.1 (he ▸ hi)))
      simp [hp, hq, this]; omega
    · have hi : idx ∈ l := by
        cases hidx with
        | head => exact absurd rfl hx
        | tail _ h' => exact h'
      have := ih hl.2 hi
      rw [List.filter_cons, List.filter_cons, hpq x hx]
      split <;> simp [this] <;> omega

theorem sum_filter_insert_int {l : List Nat} (hl : l.Nodup) {idx : Nat} (hidx : idx ∈ l)
    (p q : Nat → Bool) (hp : p idx = false) (hq : q idx = true) (hpq : ∀ i, i ≠ idx → q i = p i)
    (g : Nat → Int) :
    ((l.filter q).map g).sum = ((l.filter p).map g).sum + g idx := by
  induction l with
  | nil => cases hidx
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    by_cases hx : x = idx
    · subst hx
      have : l.filter q = l.filter p :=
        List.filter_congr (fun i hi => hpq i (fun he => hl.1 (he ▸ hi)))
      simp [hp, hq, this]; omega
    · have hi : idx ∈ l := by
        cases hidx with
        | head => exact absurd rfl hx
        | tail _ h' => exact h'
      have := ih hl.2 hi
      rw [List.filter_cons, List.filter_cons, hpq x hx]
      split <;> simp [this] <;> omega

theorem nodup_filter_range (M : Nat) (p : Nat → Bool) : ((List.range M).filter p).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

/-! ## Slab accessors -/

theorem acct_setAcct (e : RiskEngine) (idx i : Nat) (a : Account) (h : idx < e.accounts.size) :
    acct (setAcct e idx a) i = if i = idx then a else acct e i := by
  unfold acct setAcct
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hi : i = idx
  · subst hi; simp [h]
  · simp [hi, Ne.symm hi]

theorem is_used_setAcct (M : Nat) (e : RiskEngine) (idx : Nat) (a : Account) (i : Nat) :
    is_used M (setAcct e idx a) i = is_used M e i := rfl

theorem usedSlots_setAcct (M : Nat) (e : RiskEngine) (idx : Nat) (a : Account) :
    usedSlots M (setAcct e idx a) = usedSlots M e := rfl

theorem mem_usedSlots {M : Nat} {e : RiskEngine} {i : Nat} :
    i ∈ usedSlots M e ↔ is_used M e i = true := by
  unfold usedSlots
  rw [List.mem_filter, List.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    unfold is_used at h
    by_cases hc : i < M
    · exact hc
    · simp [show i ≥ M by omega] at h

/-- Replacing one used account changes a slot sum by exactly the change of its term. -/
theorem slotSum_setAcct (M : Nat) (e : RiskEngine) (idx : Nat) (a : Account) (g : Account → Nat)
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) :
    slotSum M (setAcct e idx a) g + g (acct e idx) = slotSum M e g + g a := by
  unfold slotSum
  rw [usedSlots_setAcct]
  have := sum_map_update_nat (nodup_filter_range M (is_used M e)) (mem_usedSlots.2 hu)
    (fun i => g (acct (setAcct e idx a) i)) (fun i => g (acct e i))
    (fun i hi => by simp [acct_setAcct e idx i a hsz, hi])
  simpa [usedSlots, acct_setAcct e idx idx a hsz] using this

theorem slotSumI_setAcct (M : Nat) (e : RiskEngine) (idx : Nat) (a : Account) (g : Account → Int)
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) :
    slotSumI M (setAcct e idx a) g + g (acct e idx) = slotSumI M e g + g a := by
  unfold slotSumI
  rw [usedSlots_setAcct]
  have := sum_map_update_int (nodup_filter_range M (is_used M e)) (mem_usedSlots.2 hu)
    (fun i => g (acct (setAcct e idx a) i)) (fun i => g (acct e i))
    (fun i hi => by simp [acct_setAcct e idx i a hsz, hi])
  simpa [usedSlots, acct_setAcct e idx idx a hsz] using this

theorem le_slotSum (M : Nat) (e : RiskEngine) (idx : Nat) (g : Account → Nat)
    (hu : is_used M e idx = true) : g (acct e idx) ≤ slotSum M e g := by
  unfold slotSum
  have hm := mem_usedSlots.2 hu
  generalize usedSlots M e = l at hm
  induction l with
  | nil => cases hm
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    cases hm with
    | head => omega
    | tail _ h => have := ih h; omega

/-! ## Conservation: account creation -/

theorem check_inflow_ok {e : RiskEngine} {a ti tc cap : Nat} (h : check_inflow e a ti tc cap = .ok ()) :
    e.vault + a ≤ U128_MAX ∧ e.insurance_fund.balance + ti ≤ U128_MAX ∧
    e.insurance_fund.fee_revenue + ti ≤ U128_MAX ∧ e.c_tot + tc ≤ U128_MAX ∧ cap + tc ≤ U128_MAX := by
  unfold check_inflow at h; dsimp only at h
  split at h
  · rename_i hok
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
    exact ⟨u128_checked_add_isSome h1, u128_checked_add_isSome h2, u128_checked_add_isSome h3,
      u128_checked_add_isSome h4, u128_checked_add_isSome h5⟩
  · cases h

theorem alloc_slot_fields {e e' : RiskEngine} {i : Nat} (h : alloc_slot e = .ok (e', i)) :
    e'.vault = e.vault ∧ e'.c_tot = e.c_tot ∧ e'.insurance_fund = e.insurance_fund ∧
    e'.accounts = e.accounts ∧ e'.current_slot = e.current_slot ∧
    e'.funding_index_qpb_e6 = e.funding_index_qpb_e6 ∧ e'.next_account_id = e.next_account_id := by
  unfold alloc_slot at h
  split at h
  · cases h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [set_used]

/-- Opening an account (user or LP) keeps the vault covering all capital plus insurance: the
    whole payment enters the vault, the fee goes to insurance and only the excess becomes
    capital. -/
theorem add_account_conservation {e e' : RiskEngine} {kind : AccountKind} {prog ctx : Bytes32}
    {fee idx : Nat} (h : Conservation e) (hr : add_account e kind prog ctx fee = .ok (e', idx)) :
    Conservation e' := by
  simp only [add_account] at hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  rename_i hfee
  split at hr
  · cases hr
  rename_i hci
  have hc := check_inflow_ok hci
  split at hr
  · cases hr
  rename_i e2 i2 halloc
  have ha := alloc_slot_fields halloc
  simp only [Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  obtain ⟨hv, hct, hins, -⟩ := ha
  unfold Conservation at *
  have e1 := u128_sat_add_eq hc.1
  have e2 := u128_sat_add_eq hc.2.1
  have e3 := u128_sat_add_eq hc.2.2.2.1
  have hx : u128_sat_sub fee e.params.new_account_fee = fee - e.params.new_account_fee :=
    u128_sat_sub_eq (by unfold Percolator.U128_MAX at hc ⊢; omega)
  simp only [setAcct, hv, hct, hins]
  simp only [Percolator.U128_MAX] at *
  split <;> simp only [] <;> omega
/-- `add_user` preserves conservation. -/
theorem add_user_conservation {e e' : RiskEngine} {fee idx : Nat} (h : Conservation e)
    (hr : add_user e fee = .ok (e', idx)) : Conservation e' :=
  add_account_conservation h hr

/-- `add_lp` preserves conservation. -/
theorem add_lp_conservation {e e' : RiskEngine} {prog ctx : Bytes32} {fee idx : Nat}
    (h : Conservation e) (hr : add_lp e prog ctx fee = .ok (e', idx)) : Conservation e' :=
  add_account_conservation h hr

/-! ## Aggregates stay exact -/

theorem slotSum_setAcct_same (M : Nat) (e : RiskEngine) (idx : Nat) (a : Account) (g : Account → Nat)
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) (hg : g a = g (acct e idx)) :
    slotSum M (setAcct e idx a) g = slotSum M e g := by
  have := slotSum_setAcct M e idx a g hsz hu; omega

theorem slotSumI_setAcct_same (M : Nat) (e : RiskEngine) (idx : Nat) (a : Account) (g : Account → Int)
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) (hg : g a = g (acct e idx)) :
    slotSumI M (setAcct e idx a) g = slotSumI M e g := by
  have := slotSumI_setAcct M e idx a g hsz hu; omega

/-- An account rewrite that keeps capital, PnL, position and kind leaves every aggregate exact. -/
theorem aggregates_setAcct_inert {M : Nat} {e : RiskEngine} {idx : Nat} {a : Account}
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true)
    (hc : a.capital = (acct e idx).capital) (hp : a.pnl = (acct e idx).pnl)
    (hpos : a.position_size = (acct e idx).position_size) (hk : a.kind = (acct e idx).kind)
    (h : AggregatesExact M e) : AggregatesExact M (setAcct e idx a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hlp : a.is_lp = (acct e idx).is_lp := by simp [Account.is_lp, hk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [sum_capital] at *; rw [slotSum_setAcct_same M e idx a _ hsz hu (by simp [hc])]; exact h1
  · simp only [sum_pos_pnl] at *; rw [slotSum_setAcct_same M e idx a _ hsz hu (by simp [hp])]; exact h2
  · simp only [sum_abs_pos] at *; rw [slotSum_setAcct_same M e idx a _ hsz hu (by simp [hpos])]; exact h3
  · simp only [sum_lp_pos] at *; rw [slotSumI_setAcct_same M e idx a _ hsz hu (by simp [hpos, hlp])]; exact h4
  · simp only [sum_lp_abs] at *; rw [slotSum_setAcct_same M e idx a _ hsz hu (by simp [hpos, hlp])]; exact h5
  · intro i hi hl
    rw [usedSlots_setAcct] at hi
    rw [acct_setAcct e idx i a hsz] at hl ⊢
    by_cases hii : i = idx
    · subst hii; simp only [ite_true] at hl ⊢; rw [hpos]; exact h6 i hi (hlp ▸ hl)
    · simp only [hii, ite_false] at hl ⊢; exact h6 i hi hl
  · exact h7

/-- Fields outside the slab and the aggregates do not matter to `AggregatesExact`. -/
theorem aggregates_insurance (M : Nat) (e : RiskEngine) (f : InsuranceFund) :
    AggregatesExact M { e with insurance_fund := f } ↔ AggregatesExact M e := Iff.rfl

/-- Every aggregate sum after rewriting one used account: each moves by the change of that
    account's term; the set of used slots does not change. -/
theorem sums_setAcct {M : Nat} {e : RiskEngine} {idx : Nat} {a : Account}
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) :
    sum_capital M (setAcct e idx a) + (acct e idx).capital = sum_capital M e + a.capital ∧
    sum_pos_pnl M (setAcct e idx a) + clamp_pos_i128 (acct e idx).pnl =
      sum_pos_pnl M e + clamp_pos_i128 a.pnl ∧
    sum_abs_pos M (setAcct e idx a) + (acct e idx).position_size.natAbs =
      sum_abs_pos M e + a.position_size.natAbs ∧
    sum_lp_pos M (setAcct e idx a) + (if (acct e idx).is_lp then (acct e idx).position_size else 0) =
      sum_lp_pos M e + (if a.is_lp then a.position_size else 0) ∧
    sum_lp_abs M (setAcct e idx a) +
        (if (acct e idx).is_lp then (acct e idx).position_size.natAbs else 0) =
      sum_lp_abs M e + (if a.is_lp then a.position_size.natAbs else 0) :=
  ⟨slotSum_setAcct M e idx a _ hsz hu, slotSum_setAcct M e idx a _ hsz hu,
   slotSum_setAcct M e idx a _ hsz hu, slotSumI_setAcct M e idx a _ hsz hu,
   slotSum_setAcct M e idx a _ hsz hu⟩

theorem usedSlots_congr {M : Nat} {e1 e2 : RiskEngine} (h : e1.used = e2.used) :
    usedSlots M e1 = usedSlots M e2 := by
  unfold usedSlots is_used; rw [h]

theorem slotSum_congr {M : Nat} {e1 e2 : RiskEngine} (g : Account → Nat) (hU : e1.used = e2.used)
    (hA : e1.accounts = e2.accounts) : slotSum M e1 g = slotSum M e2 g := by
  unfold slotSum acct; rw [usedSlots_congr hU, hA]

theorem slotSumI_congr {M : Nat} {e1 e2 : RiskEngine} (g : Account → Int) (hU : e1.used = e2.used)
    (hA : e1.accounts = e2.accounts) : slotSumI M e1 g = slotSumI M e2 g := by
  unfold slotSumI acct; rw [usedSlots_congr hU, hA]

/-- The aggregates stay exact through any step whose net effect on the slab is to rewrite one
    used account, provided each aggregate moves by exactly the change of that account's term. -/
theorem aggregates_of_setAcct {M : Nat} {e E : RiskEngine} {idx : Nat} {a : Account}
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) (h : AggregatesExact M e)
    (hU : E.used = e.used) (hA : E.accounts = (setAcct e idx a).accounts)
    (hc : E.c_tot + (acct e idx).capital = e.c_tot + a.capital)
    (hp : E.pnl_pos_tot + clamp_pos_i128 (acct e idx).pnl = e.pnl_pos_tot + clamp_pos_i128 a.pnl)
    (hoi : E.total_open_interest + (acct e idx).position_size.natAbs =
      e.total_open_interest + a.position_size.natAbs)
    (hlp : E.net_lp_pos + (if (acct e idx).is_lp then (acct e idx).position_size else 0) =
      e.net_lp_pos + (if a.is_lp then a.position_size else 0))
    (hla : E.lp_sum_abs + (if (acct e idx).is_lp then (acct e idx).position_size.natAbs else 0) =
      e.lp_sum_abs + (if a.is_lp then a.position_size.natAbs else 0))
    (hmax : a.is_lp → a.position_size.natAbs ≤ E.lp_max_abs) (hmax' : e.lp_max_abs ≤ E.lp_max_abs)
    (hn : E.num_used_accounts = e.num_used_accounts) : AggregatesExact M E := by
  have hU' : E.used = (setAcct e idx a).used := hU
  have ⟨s1, s2, s3, s4, s5⟩ := sums_setAcct (M := M) (a := a) hsz hu
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e1 : sum_capital M E = sum_capital M (setAcct e idx a) := slotSum_congr _ hU' hA
  have e2 : sum_pos_pnl M E = sum_pos_pnl M (setAcct e idx a) := slotSum_congr _ hU' hA
  have e3 : sum_abs_pos M E = sum_abs_pos M (setAcct e idx a) := slotSum_congr _ hU' hA
  have e4 : sum_lp_pos M E = sum_lp_pos M (setAcct e idx a) := slotSumI_congr _ hU' hA
  have e5 : sum_lp_abs M E = sum_lp_abs M (setAcct e idx a) := slotSum_congr _ hU' hA
  have eu : usedSlots M E = usedSlots M e := usedSlots_congr hU
  refine ⟨by omega, by omega, by omega, by omega, by omega, ?_, by rw [eu, hn]; exact h7⟩
  intro i hi hl
  rw [eu] at hi
  have hai : acct E i = acct (setAcct e idx a) i := by unfold acct; rw [hA]
  rw [hai, acct_setAcct e idx i a hsz] at hl ⊢
  by_cases hii : i = idx
  · subst hii; simp only [ite_true] at hl ⊢; exact hmax hl
  · simp only [hii, ite_false] at hl ⊢; exact Nat.le_trans (h6 i hi hl) hmax'

theorem lp_max_of_used {M : Nat} {e : RiskEngine} {idx : Nat} (h : AggregatesExact M e)
    (hu : is_used M e idx = true) :
    (acct e idx).is_lp = true → (acct e idx).position_size.natAbs ≤ e.lp_max_abs :=
  h.2.2.2.2.2.1 idx (mem_usedSlots.2 hu)

theorem size_setAcct (e : RiskEngine) (idx : Nat) (a : Account) :
    (setAcct e idx a).accounts.size = e.accounts.size := Array.size_setIfInBounds

/-- `set_capital` keeps `c_tot = Σ capital` (and every other aggregate), provided an increase
    does not overflow `u128` (a decrease never can). -/
theorem set_capital_aggregates {M : Nat} {e : RiskEngine} {idx new : Nat}
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) (h : AggregatesExact M e)
    (hct : e.c_tot ≤ U128_MAX)
    (hno : (acct e idx).capital ≤ new → e.c_tot + (new - (acct e idx).capital) ≤ U128_MAX) :
    AggregatesExact M (set_capital e idx new) := by
  have hle : (acct e idx).capital ≤ e.c_tot := h.1 ▸ le_slotSum M e idx (·.capital) hu
  apply aggregates_of_setAcct (E := set_capital e idx new) (a := { acct e idx with capital := new })
    hsz hu h rfl rfl
  · show (if new ≥ (acct e idx).capital then u128_sat_add e.c_tot (new - (acct e idx).capital)
      else u128_sat_sub e.c_tot ((acct e idx).capital - new)) + (acct e idx).capital = e.c_tot + new
    split
    · rw [u128_sat_add_eq (hno (by omega))]; omega
    · rw [u128_sat_sub_eq hct]; omega
  all_goals first | rfl | exact Nat.le_refl _ | exact lp_max_of_used h hu

/-- `set_pnl` keeps `pnl_pos_tot = Σ max(pnl, 0)` (and every other aggregate), provided the
    intermediate `pnl_pos_tot + max(new, 0)` fits `u128`: Rust adds the new positive part
    BEFORE subtracting the old one, both saturating. -/
theorem set_pnl_aggregates {M : Nat} {e : RiskEngine} {idx : Nat} {new : Int}
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) (h : AggregatesExact M e)
    (hno : e.pnl_pos_tot + clamp_pos_i128 new ≤ U128_MAX) :
    AggregatesExact M (set_pnl e idx new) := by
  have hle : clamp_pos_i128 (acct e idx).pnl ≤ e.pnl_pos_tot :=
    h.2.1 ▸ le_slotSum M e idx (fun a => clamp_pos_i128 a.pnl) hu
  apply aggregates_of_setAcct (E := set_pnl e idx new) (a := { acct e idx with pnl := new })
    hsz hu h rfl rfl
  all_goals first | rfl | exact Nat.le_refl _ | exact lp_max_of_used h hu | skip
  show u128_sat_sub (u128_sat_add e.pnl_pos_tot (if new > 0 then new.toNat else 0))
      (if (acct e idx).pnl > 0 then (acct e idx).pnl.toNat else 0) + clamp_pos_i128 (acct e idx).pnl
    = e.pnl_pos_tot + clamp_pos_i128 new
  unfold clamp_pos_i128 at *
  rw [u128_sat_add_eq hno, u128_sat_sub_eq (by unfold Percolator.U128_MAX at *; omega)]
  omega

/-- A rewrite of one used account that keeps capital, PnL, position and kind keeps every
    aggregate exact. -/
theorem setAcct_inert_aggregates {M : Nat} {e : RiskEngine} {idx : Nat} {a : Account}
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) (h : AggregatesExact M e)
    (hc : a.capital = (acct e idx).capital) (hp : a.pnl = (acct e idx).pnl)
    (hpos : a.position_size = (acct e idx).position_size) (hk : a.kind = (acct e idx).kind) :
    AggregatesExact M (setAcct e idx a) := by
  have hlp : a.is_lp = (acct e idx).is_lp := by simp [Account.is_lp, hk]
  apply aggregates_of_setAcct (E := setAcct e idx a) (a := a) hsz hu h rfl rfl
  · simp [setAcct, hc]
  · simp [setAcct, hp]
  · simp [setAcct, hpos]
  · simp [setAcct, hpos, hlp]
  · simp [setAcct, hpos, hlp]
  · intro hl; rw [hpos]; exact lp_max_of_used h hu (hlp ▸ hl)
  · exact Nat.le_refl _
  · rfl

theorem acct_setAcct_self (e : RiskEngine) (idx : Nat) (a : Account) (h : idx < e.accounts.size) :
    acct (setAcct e idx a) idx = a := by simp [acct_setAcct e idx idx a h]

theorem is_used_set_capital (M : Nat) (e : RiskEngine) (idx new i : Nat) :
    is_used M (set_capital e idx new) i = is_used M e i := rfl

theorem size_set_capital (e : RiskEngine) (idx new : Nat) :
    (set_capital e idx new).accounts.size = e.accounts.size := Array.size_setIfInBounds

theorem acct_set_capital (e : RiskEngine) (idx new : Nat) (h : idx < e.accounts.size) :
    acct (set_capital e idx new) idx = { acct e idx with capital := new } :=
  acct_setAcct_self _ idx _ h

/-- Charging the maintenance fee keeps every aggregate exact (capital only decreases). -/
theorem charge_maintenance_fee_aggregates {M : Nat} {e : RiskEngine} {idx now dt : Nat}
    (hsz : idx < e.accounts.size) (hu : is_used M e idx = true) (h : AggregatesExact M e)
    (hct : e.c_tot ≤ U128_MAX) :
    AggregatesExact M (charge_maintenance_fee e idx now dt).1 := by
  unfold charge_maintenance_fee
  dsimp only
  have h1 := setAcct_inert_aggregates (a := { acct e idx with last_fee_slot := now }) hsz hu h
    rfl rfl rfl rfl
  have hsz1 : (setAcct e idx { acct e idx with last_fee_slot := now }).accounts.size =
    e.accounts.size := size_setAcct _ _ _
  have hct1 : (setAcct e idx { acct e idx with last_fee_slot := now }).c_tot ≤ U128_MAX := hct
  have hu1 : is_used M (setAcct e idx { acct e idx with last_fee_slot := now }) idx = true := hu
  generalize setAcct e idx { acct e idx with last_fee_slot := now } = e1 at h1 hsz1 hct1 hu1
  rw [← hsz1] at hsz
  have h2 := setAcct_inert_aggregates
    (a := { acct e1 idx with
        fee_credits := i128_sat_sub (acct e1 idx).fee_credits
          (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) hsz hu1 h1 rfl rfl rfl rfl
  have hsz2 := size_setAcct e1 idx { acct e1 idx with
        fee_credits := i128_sat_sub (acct e1 idx).fee_credits
          (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }
  have hu2 : is_used M (setAcct e1 idx { acct e1 idx with
        fee_credits := i128_sat_sub (acct e1 idx).fee_credits
          (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) idx = true := hu1
  have hct2 : (setAcct e1 idx { acct e1 idx with
        fee_credits := i128_sat_sub (acct e1 idx).fee_credits
          (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }).c_tot ≤ U128_MAX := hct1
  generalize setAcct e1 idx { acct e1 idx with
        fee_credits := i128_sat_sub (acct e1 idx).fee_credits
          (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) } = e2 at h2 hsz2 hu2 hct2
  rw [← hsz2] at hsz
  split
  · have h3 := set_capital_aggregates (new := u128_sat_sub (acct e2 idx).capital
        (min (neg_i128_to_u128 (acct e2 idx).fee_credits) (acct e2 idx).capital)) hsz hu2 h2 hct2
        (fun hle => by
          have := u128_sat_sub_le (acct e2 idx).capital
            (min (neg_i128_to_u128 (acct e2 idx).fee_credits) (acct e2 idx).capital)
          omega)
    exact setAcct_inert_aggregates (by simpa [size_set_capital] using hsz) hu2 h3 rfl rfl rfl rfl
  · exact h2

/-! ## Bitmap -/

theorem getD_setIfInBounds_nat (xs : Array Nat) (w j v : Nat) (hw : w < xs.size) :
    (xs.setIfInBounds w v).getD j 0 = if w = j then v else xs.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : w = j
  · subst h; simp [hw]
  · simp [h]

theorem testBit_u64_bit (b j : Nat) (hb : b < 64) : (u64_bit b).testBit j = decide (b = j) := by
  unfold u64_bit
  rw [Nat.one_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  by_cases h : b = j
  · subst h; simp [hb]
  · simp [h]

theorem testBit_u64_not (x j : Nat) (hj : j < 64) : (u64_not x).testBit j = !(x.testBit j) := by
  unfold u64_not Percolator.U64_MAX
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  have : (2 ^ 64 - 1 : Nat).testBit j = true := by
    rw [Nat.testBit_two_pow_sub_one]; simp [hj]
  rw [this]; simp [hj]

theorem slot_eq_iff (i idx : Nat) : (i / 64 = idx / 64 ∧ i % 64 = idx % 64) ↔ i = idx := by
  constructor
  · intro ⟨h1, h2⟩; omega
  · intro h; subst h; exact ⟨rfl, rfl⟩

/-- Marking slot `idx` used changes exactly that slot's bit. Hypotheses: `idx` is a slab index
    and the bitmap has its Rust length (`RiskEngine.WF`). -/
theorem is_used_set_used (M : Nat) (e : RiskEngine) (idx i : Nat) (hidx : idx < M)
    (hsz : e.used.size = BITMAP_WORDS M) :
    is_used M (set_used e idx) i = (is_used M e i || decide (i = idx)) := by
  have hw : idx / 64 < e.used.size := by rw [hsz]; unfold BITMAP_WORDS; omega
  have h63 : idx &&& 63 = idx % 64 := Nat.and_two_pow_sub_one_eq_mod idx 6
  have h6 : idx >>> 6 = idx / 64 := Nat.shiftRight_eq_div_pow idx 6
  by_cases hi : i < M
  · apply Bool.eq_iff_iff.2
    rw [is_used_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rw [is_used_iff]
    simp only [set_used, h63, h6]
    rw [getD_setIfInBounds_nat _ _ _ _ hw]
    by_cases hb : idx / 64 = i / 64
    · simp only [hb, ite_true, Nat.testBit_or, Bool.or_eq_true]
      rw [testBit_u64_bit _ _ (Nat.mod_lt _ (by decide))]
      simp only [decide_eq_true_eq]
      constructor
      · rintro ⟨-, h | h⟩
        · exact Or.inl ⟨hi, h⟩
        · exact Or.inr ((slot_eq_iff i idx).1 ⟨hb.symm, h.symm⟩)
      · rintro (⟨-, h⟩ | h)
        · exact ⟨hi, Or.inl h⟩
        · subst h; exact ⟨hi, Or.inr rfl⟩
    · simp only [hb, ite_false]
      constructor
      · rintro ⟨-, h⟩; exact Or.inl ⟨hi, h⟩
      · rintro (h | h)
        · exact ⟨hi, h.2⟩
        · subst h; exact absurd rfl hb
  · have h1 : is_used M (set_used e idx) i = false := by simp [is_used, show i ≥ M by omega]
    have h2 : is_used M e i = false := by simp [is_used, show i ≥ M by omega]
    rw [h1, h2]; simp; omega

/-- Clearing slot `idx` changes exactly that slot's bit. -/
theorem is_used_clear_used (M : Nat) (e : RiskEngine) (idx i : Nat) (hidx : idx < M)
    (hsz : e.used.size = BITMAP_WORDS M) :
    is_used M (clear_used e idx) i = (is_used M e i && !decide (i = idx)) := by
  have hw : idx / 64 < e.used.size := by rw [hsz]; unfold BITMAP_WORDS; omega
  have h63 : idx &&& 63 = idx % 64 := Nat.and_two_pow_sub_one_eq_mod idx 6
  have h6 : idx >>> 6 = idx / 64 := Nat.shiftRight_eq_div_pow idx 6
  by_cases hi : i < M
  · apply Bool.eq_iff_iff.2
    rw [is_used_iff]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    rw [is_used_iff]
    simp only [clear_used, h63, h6]
    rw [getD_setIfInBounds_nat _ _ _ _ hw]
    by_cases hb : idx / 64 = i / 64
    · simp only [hb, ite_true, Nat.testBit_and, Bool.and_eq_true]
      rw [testBit_u64_not _ _ (Nat.mod_lt _ (by decide)), testBit_u64_bit _ _ (Nat.mod_lt _ (by decide))]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · rintro ⟨-, h, hne⟩
        exact ⟨⟨hi, h⟩, fun he => hne (by subst he; rfl)⟩
      · rintro ⟨⟨-, h⟩, hne⟩
        exact ⟨hi, h, fun he => hne ((slot_eq_iff i idx).1 ⟨hb.symm, he.symm⟩)⟩
    · simp only [hb, ite_false]
      constructor
      · rintro ⟨-, h⟩; exact ⟨⟨hi, h⟩, fun he => hb (by subst he; rfl)⟩
      · rintro ⟨⟨-, h⟩, -⟩; exact ⟨hi, h⟩
  · have h1 : is_used M (clear_used e idx) i = false := by simp [is_used, show i ≥ M by omega]
    have h2 : is_used M e i = false := by simp [is_used, show i ≥ M by omega]
    rw [h1, h2]; simp

/-! ## Free list -/

/-- `FreeChain nf h l`: following `next_free` from `h` visits exactly the slots `l`, in order,
    and then reaches the sentinel `u16::MAX` (the walk of Kani's `inv_structural` S3). -/
inductive FreeChain (nf : Array Nat) : Nat → List Nat → Prop where
  | nil : FreeChain nf U16_MAX []
  | cons {i : Nat} {l : List Nat} : i ≠ U16_MAX → FreeChain nf (nf.getD i 0) l →
      FreeChain nf i (i :: l)

/-- The free-list invariant (Kani `inv_structural` S2–S3): the walk from `free_head` ends at the
    sentinel, never repeats a slot (no cycle), visits only in-range unused slots, and visits all
    of them (free + used = `MAX_ACCOUNTS`). -/
def FreeListOK (M : Nat) (e : RiskEngine) : Prop :=
  ∃ l, FreeChain e.next_free e.free_head l ∧ l.Nodup ∧
    (∀ i ∈ l, i < M ∧ is_used M e i = false) ∧ l.length + (usedSlots M e).length = M

theorem length_eq_sum_ones (l : List Nat) : l.length = (l.map (fun _ => (1 : Nat))).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]; omega

theorem usedSlots_length_set_used {M : Nat} {e : RiskEngine} {idx : Nat} (hidx : idx < M)
    (hsz : e.used.size = BITMAP_WORDS M) (hfree : is_used M e idx = false) :
    (usedSlots M (set_used e idx)).length = (usedSlots M e).length + 1 := by
  unfold usedSlots
  rw [length_eq_sum_ones, length_eq_sum_ones]
  exact sum_filter_insert_nat List.nodup_range (List.mem_range.2 hidx) (is_used M e)
    (is_used M (set_used e idx)) hfree (by rw [is_used_set_used M e idx idx hidx hsz]; simp)
    (fun i hi => by rw [is_used_set_used M e idx i hidx hsz]; simp [hi]) _

theorem usedSlots_length_clear_used {M : Nat} {e : RiskEngine} {idx : Nat} (hidx : idx < M)
    (hsz : e.used.size = BITMAP_WORDS M) (hu : is_used M e idx = true) :
    (usedSlots M (clear_used e idx)).length + 1 = (usedSlots M e).length := by
  unfold usedSlots
  rw [length_eq_sum_ones, length_eq_sum_ones]
  exact (sum_filter_insert_nat List.nodup_range (List.mem_range.2 hidx)
    (is_used M (clear_used e idx)) (is_used M e)
    (by rw [is_used_clear_used M e idx idx hidx hsz]; simp) hu
    (fun i hi => by rw [is_used_clear_used M e idx i hidx hsz]; simp [hi]) _).symm

theorem FreeChain.set_other {nf : Array Nat} {h : Nat} {l : List Nat} (c : FreeChain nf h l)
    {idx v : Nat} (hn : idx ∉ l) : FreeChain (nf.setIfInBounds idx v) h l := by
  induction c with
  | nil => exact .nil
  | @cons i l hi _ ih =>
    have hne : i ≠ idx := fun he => hn (he ▸ List.mem_cons_self)
    have hl : idx ∉ l := fun hm => hn (List.mem_cons_of_mem _ hm)
    refine .cons hi ?_
    have : (nf.setIfInBounds idx v).getD i 0 = nf.getD i 0 := by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, Ne.symm hne, ite_false]
    rw [this]; exact ih hl

theorem FreeChain.cons_inv {nf : Array Nat} {h : Nat} {l : List Nat} (c : FreeChain nf h l)
    (hne : h ≠ U16_MAX) : ∃ tail, l = h :: tail ∧ FreeChain nf (nf.getD h 0) tail := by
  cases c with
  | nil => exact absurd rfl hne
  | cons _ ht => exact ⟨_, rfl, ht⟩

theorem is_used_congr {M : Nat} {e1 e2 : RiskEngine} (h : e1.used = e2.used) (i : Nat) :
    is_used M e1 i = is_used M e2 i := by unfold is_used; rw [h]

/-- Allocation hands out an in-range slot that was free, marks exactly that slot used, and
    leaves a valid free list: a slot holding an account is never handed out again. Hypothesis:
    the bitmap has its Rust length (`RiskEngine.WF`). -/
theorem alloc_slot_fresh {M : Nat} {e e' : RiskEngine} {idx : Nat} (hfl : FreeListOK M e)
    (hsz : e.used.size = BITMAP_WORDS M) (h : alloc_slot e = .ok (e', idx)) :
    idx < M ∧ is_used M e idx = false ∧ is_used M e' idx = true ∧
    (∀ i, i ≠ idx → is_used M e' i = is_used M e i) ∧ FreeListOK M e' := by
  unfold alloc_slot at h
  split at h
  · cases h
  rename_i hne
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨l, hc, hnd, hmem, hlen⟩ := hfl
  obtain ⟨tail, rfl, htail⟩ := hc.cons_inv hne
  have ⟨hlt, hfree⟩ := hmem e.free_head List.mem_cons_self
  generalize hE : ({ set_used { e with free_head := e.next_free.getD e.free_head 0 } e.free_head with
    num_used_accounts := _ } : RiskEngine) = E
  have hU : E.used = (set_used e e.free_head).used := by rw [← hE]; rfl
  have hu : ∀ i, is_used M E i = (is_used M e i || decide (i = e.free_head)) := fun i => by
    rw [is_used_congr hU, is_used_set_used M e e.free_head i hlt hsz]
  have hnf : E.next_free = e.next_free := by rw [← hE]; rfl
  have hfh : E.free_head = e.next_free.getD e.free_head 0 := by rw [← hE]; rfl
  refine ⟨hlt, hfree, by rw [hu]; simp, fun i hi => by rw [hu]; simp [hi], ?_⟩
  rw [List.nodup_cons] at hnd
  refine ⟨tail, by rw [hnf, hfh]; exact htail, hnd.2, fun i hi => ?_, ?_⟩
  · have hi' := hmem i (List.mem_cons_of_mem _ hi)
    refine ⟨hi'.1, ?_⟩
    rw [hu]; simp only [hi'.2, Bool.false_or, decide_eq_false_iff_not]
    exact fun he => hnd.1 (he ▸ hi)
  · have h1 := usedSlots_length_set_used hlt hsz hfree
    rw [usedSlots_congr hU, h1]
    simp only [List.length_cons] at hlen
    omega

/-- Freeing a used slot clears exactly that slot and pushes it on a still-valid free list (no
    cycle, no duplicate, every free slot listed). Hypotheses: `idx` is a used slab index, the
    arrays have their Rust lengths (`RiskEngine.WF`), and `MAX_ACCOUNTS ≤ u16::MAX` so no slot
    index equals the sentinel (true for 4, 64 and 4096). -/
theorem free_slot_freelist {M : Nat} {e : RiskEngine} {idx : Nat} (hfl : FreeListOK M e)
    (hsz : e.used.size = BITMAP_WORDS M) (hnfs : e.next_free.size = M) (hM : M ≤ U16_MAX)
    (hidx : idx < M) (hu : is_used M e idx = true) :
    is_used M (free_slot e idx) idx = false ∧
    (∀ i, i ≠ idx → is_used M (free_slot e idx) i = is_used M e i) ∧
    FreeListOK M (free_slot e idx) := by
  obtain ⟨l, hc, hnd, hmem, hlen⟩ := hfl
  have hU : (free_slot e idx).used = (clear_used e idx).used := rfl
  have hus : ∀ i, is_used M (free_slot e idx) i = (is_used M e i && !decide (i = idx)) := fun i => by
    rw [is_used_congr hU, is_used_clear_used M e idx i hidx hsz]
  have hnotin : idx ∉ l := fun hm => by have := (hmem idx hm).2; rw [hu] at this; cases this
  refine ⟨by rw [hus]; simp, fun i hi => by rw [hus]; simp [hi], idx :: l, ?_, ?_, ?_, ?_⟩
  · show FreeChain (e.next_free.setIfInBounds idx e.free_head) idx (idx :: l)
    refine .cons (by unfold Percolator.U16_MAX at *; omega) ?_
    have : (e.next_free.setIfInBounds idx e.free_head).getD idx 0 = e.free_head := by
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds, hnfs, hidx]
    rw [this]; exact hc.set_other hnotin
  · exact List.nodup_cons.2 ⟨hnotin, hnd⟩
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨hidx, by rw [hus]; simp⟩
    · have := hmem i hi
      exact ⟨this.1, by rw [hus]; simp [this.2]⟩
  · have h1 := usedSlots_length_clear_used hidx hsz hu
    rw [usedSlots_congr hU]
    simp only [List.length_cons]
    omega

/-! ## Conservation: fees -/

theorem acct_setAcct_same {e : RiskEngine} {idx : Nat} {a : Account} (h : idx < e.accounts.size) :
    acct (setAcct e idx a) idx = a := acct_setAcct_self e idx a h

theorem setAcct_vault (e : RiskEngine) (i : Nat) (a : Account) : (setAcct e i a).vault = e.vault := rfl
theorem setAcct_c_tot (e : RiskEngine) (i : Nat) (a : Account) : (setAcct e i a).c_tot = e.c_tot := rfl
theorem setAcct_insurance (e : RiskEngine) (i : Nat) (a : Account) :
    (setAcct e i a).insurance_fund = e.insurance_fund := rfl
theorem setAcct_used (e : RiskEngine) (i : Nat) (a : Account) : (setAcct e i a).used = e.used := rfl
theorem setAcct_size (e : RiskEngine) (i : Nat) (a : Account) :
    (setAcct e i a).accounts.size = e.accounts.size := Array.size_setIfInBounds

/-- What the fee charge does to the money totals: the vault is untouched, `c_tot` drops by
    exactly the amount paid from capital, and insurance rises by at most that amount.
    Hypotheses: the account's capital is part of `c_tot` (true when the aggregates are exact) and
    `c_tot` is a `u128`. -/
theorem charge_maintenance_fee_money {e : RiskEngine} {idx now dt : Nat}
    (hsz : idx < e.accounts.size) (hcap : (acct e idx).capital ≤ e.c_tot) (hct : e.c_tot ≤ U128_MAX) :
    (charge_maintenance_fee e idx now dt).1.vault = e.vault ∧
    (charge_maintenance_fee e idx now dt).1.c_tot + (charge_maintenance_fee e idx now dt).2 = e.c_tot ∧
    (charge_maintenance_fee e idx now dt).1.insurance_fund.balance ≤
      e.insurance_fund.balance + (charge_maintenance_fee e idx now dt).2 := by
  unfold charge_maintenance_fee
  dsimp only
  split
  · simp only [set_capital, setAcct_vault, setAcct_c_tot, setAcct_insurance, acct_setAcct_same,
      setAcct_size, hsz]
    have hc : (acct e idx).capital ≤ U128_MAX := Nat.le_trans hcap hct
    generalize hp : min (neg_i128_to_u128 _) (acct e idx).capital = pay
    have hpay : pay ≤ (acct e idx).capital := by rw [← hp]; exact Nat.min_le_right _ _
    rw [u128_sat_sub_eq hc]
    refine ⟨trivial, ?_, u128_sat_add_le _ _⟩
    split
    · rw [u128_sat_add_eq (by omega)]; omega
    · rw [u128_sat_sub_eq hct]; omega
  · exact ⟨rfl, rfl, Nat.le_add_right _ _⟩

/-- Charging the maintenance fee preserves conservation (`V ≥ C_tot + I`): what leaves capital
    enters insurance, nothing more. -/
theorem charge_maintenance_fee_conservation {e : RiskEngine} {idx now dt : Nat}
    (hsz : idx < e.accounts.size) (hcap : (acct e idx).capital ≤ e.c_tot) (hct : e.c_tot ≤ U128_MAX)
    (h : Conservation e) : Conservation (charge_maintenance_fee e idx now dt).1 := by
  have ⟨h1, h2, h3⟩ := charge_maintenance_fee_money (now := now) (dt := dt) hsz hcap hct
  unfold Conservation at *
  omega

/-- The invariant this file proves preserved: exact aggregates, conservation, the free list,
    plus the array lengths and `u128` range of `c_tot` that `RiskEngine.WF` states. -/
def SlabInv (M : Nat) (e : RiskEngine) : Prop :=
  AggregatesExact M e ∧ Conservation e ∧ FreeListOK M e ∧ e.accounts.size = M ∧
  e.used.size = BITMAP_WORDS M ∧ e.next_free.size = M ∧ e.vault ≤ U128_MAX

theorem cap_le_c_tot {M : Nat} {e : RiskEngine} {idx : Nat} (h : AggregatesExact M e)
    (hu : is_used M e idx = true) : (acct e idx).capital ≤ e.c_tot :=
  h.1 ▸ le_slotSum M e idx (·.capital) hu

theorem is_used_lt {M : Nat} {e : RiskEngine} {idx : Nat} (hu : is_used M e idx = true) : idx < M := by
  unfold is_used at hu
  by_cases h : idx < M
  · exact h
  · simp [show idx ≥ M by omega] at hu

/-- The fee charge preserves the whole slab invariant. -/
theorem charge_maintenance_fee_inv {M : Nat} {e : RiskEngine} {idx now dt : Nat}
    (hinv : SlabInv M e) (hu : is_used M e idx = true) :
    SlabInv M (charge_maintenance_fee e idx now dt).1 := by
  obtain ⟨ha, hc, hf, hs, hus, hnf, hvm⟩ := hinv
  have hct : e.c_tot ≤ U128_MAX := by unfold Conservation at hc; omega
  have hsz : idx < e.accounts.size := hs ▸ is_used_lt hu
  have ⟨m1, m2, m3⟩ := charge_maintenance_fee_money (now := now) (dt := dt) hsz (cap_le_c_tot ha hu) hct
  have hU : (charge_maintenance_fee e idx now dt).1.used = e.used := by
    unfold charge_maintenance_fee; dsimp only; split <;> rfl
  have hN : (charge_maintenance_fee e idx now dt).1.next_free = e.next_free := by
    unfold charge_maintenance_fee; dsimp only; split <;> rfl
  have hH : (charge_maintenance_fee e idx now dt).1.free_head = e.free_head := by
    unfold charge_maintenance_fee; dsimp only; split <;> rfl
  have hS : (charge_maintenance_fee e idx now dt).1.accounts.size = e.accounts.size := by
    unfold charge_maintenance_fee; dsimp only
    split <;> simp only [set_capital, setAcct_size]
  refine ⟨charge_maintenance_fee_aggregates hsz hu ha hct,
    charge_maintenance_fee_conservation hsz (cap_le_c_tot ha hu) hct hc, ?_, hS ▸ hs, hU ▸ hus,
    hN ▸ hnf, m1 ▸ hvm⟩
  obtain ⟨l, hl1, hl2, hl3, hl4⟩ := hf
  refine ⟨l, hN ▸ hH ▸ hl1, hl2, fun i hi => ?_, ?_⟩
  · rw [is_used_congr hU]; exact hl3 i hi
  · rw [usedSlots_congr hU]; exact hl4

/-- `settle_maintenance_fee_best_effort_for_crank` preserves the slab invariant. -/
theorem settle_maintenance_fee_best_effort_inv {M : Nat} {e e' : RiskEngine} {idx now paid : Nat}
    (hinv : SlabInv M e)
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', paid)) : SlabInv M e' := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  rename_i hcond
  have hu : is_used M e idx = true := by simp_all
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hinv
  · simp only [Except.ok.injEq] at h
    have := charge_maintenance_fee_inv (now := now) (dt := u64_sat_sub now (acct e idx).last_fee_slot) hinv hu
    rw [h] at this; exact this

/-- `settle_maintenance_fee` preserves the slab invariant whenever it succeeds (whatever the
    margin predicate). -/
theorem settle_maintenance_fee_inv {M : Nat} {is_above_mm : RiskEngine → Account → Nat → Bool}
    {e e' : RiskEngine} {idx now oracle paid : Nat} (hinv : SlabInv M e)
    (h : settle_maintenance_fee M is_above_mm e idx now oracle = .ok (e', paid)) : SlabInv M e' := by
  unfold settle_maintenance_fee at h
  split at h
  · cases h
  rename_i hcond
  have hu : is_used M e idx = true := by simp_all
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hinv
  · split at h
    · cases h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]
      exact charge_maintenance_fee_inv hinv hu

/-! ## Freeing and closing -/

theorem acct_free_slot_other (e : RiskEngine) (idx i : Nat) (hsz : idx < e.accounts.size) (hi : i ≠ idx) :
    acct (free_slot e idx) i = acct e i := by
  show acct (setAcct e idx empty_account) i = acct e i
  rw [acct_setAcct e idx i _ hsz]; simp [hi]

theorem acct_free_slot_self (e : RiskEngine) (idx : Nat) (hsz : idx < e.accounts.size) :
    acct (free_slot e idx) idx = empty_account := acct_setAcct_self e idx _ hsz

/-- Freeing a used slot removes exactly its term from every slot sum. -/
theorem slotSum_free_slot {M : Nat} {e : RiskEngine} {idx : Nat} (g : Account → Nat)
    (hsz : idx < e.accounts.size) (hus : e.used.size = BITMAP_WORDS M) (hu : is_used M e idx = true) :
    slotSum M (free_slot e idx) g + g (acct e idx) = slotSum M e g := by
  have hidx := is_used_lt hu
  have hU : (free_slot e idx).used = (clear_used e idx).used := rfl
  have hp : ∀ i, is_used M (free_slot e idx) i = (is_used M e i && !decide (i = idx)) := fun i => by
    rw [is_used_congr hU, is_used_clear_used M e idx i hidx hus]
  unfold slotSum usedSlots
  have hmap : ((List.range M).filter (is_used M (free_slot e idx))).map (fun i => g (acct (free_slot e idx) i)) =
      ((List.range M).filter (is_used M (free_slot e idx))).map (fun i => g (acct e i)) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_filter, hp] at hi
    have : i ≠ idx := by simp at hi; exact hi.2.2
    rw [acct_free_slot_other e idx i hsz this]
  rw [hmap]
  exact (sum_filter_insert_nat List.nodup_range (List.mem_range.2 hidx) (is_used M (free_slot e idx))
    (is_used M e) (by rw [hp]; simp) hu (fun i hi => by rw [hp]; simp [hi]) _).symm

theorem slotSumI_free_slot {M : Nat} {e : RiskEngine} {idx : Nat} (g : Account → Int)
    (hsz : idx < e.accounts.size) (hus : e.used.size = BITMAP_WORDS M) (hu : is_used M e idx = true) :
    slotSumI M (free_slot e idx) g + g (acct e idx) = slotSumI M e g := by
  have hidx := is_used_lt hu
  have hU : (free_slot e idx).used = (clear_used e idx).used := rfl
  have hp : ∀ i, is_used M (free_slot e idx) i = (is_used M e i && !decide (i = idx)) := fun i => by
    rw [is_used_congr hU, is_used_clear_used M e idx i hidx hus]
  unfold slotSumI usedSlots
  have hmap : ((List.range M).filter (is_used M (free_slot e idx))).map (fun i => g (acct (free_slot e idx) i)) =
      ((List.range M).filter (is_used M (free_slot e idx))).map (fun i => g (acct e i)) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_filter, hp] at hi
    have : i ≠ idx := by simp at hi; exact hi.2.2
    rw [acct_free_slot_other e idx i hsz this]
  rw [hmap]
  exact (sum_filter_insert_int List.nodup_range (List.mem_range.2 hidx) (is_used M (free_slot e idx))
    (is_used M e) (by rw [hp]; simp) hu (fun i hi => by rw [hp]; simp [hi]) _).symm

/-- Freeing a used slot whose account holds nothing (no capital, no profit, no position) keeps
    the whole slab invariant. Hypothesis `M ≤ u16::MAX`: see `free_slot_freelist`. -/
theorem free_slot_inv {M : Nat} {e : RiskEngine} {idx : Nat} (hinv : SlabInv M e)
    (hM : M ≤ U16_MAX) (hu : is_used M e idx = true) (hc : (acct e idx).capital = 0)
    (hp : clamp_pos_i128 (acct e idx).pnl = 0) (hpos : (acct e idx).position_size = 0) :
    SlabInv M (free_slot e idx) := by
  obtain ⟨ha, hcons, hf, hs, hus, hnf, hvm⟩ := hinv
  have hidx := is_used_lt hu
  have hsz : idx < e.accounts.size := hs ▸ hidx
  have hfl := (free_slot_freelist hf hus hnf hM hidx hu).2.2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ha
  have s1 := slotSum_free_slot (·.capital) hsz hus hu
  have s2 := slotSum_free_slot (fun a => clamp_pos_i128 a.pnl) hsz hus hu
  have s3 := slotSum_free_slot (fun a => a.position_size.natAbs) hsz hus hu
  have s4 := slotSumI_free_slot (fun a => if a.is_lp then a.position_size else 0) hsz hus hu
  have s5 := slotSum_free_slot (fun a => if a.is_lp then a.position_size.natAbs else 0) hsz hus hu
  simp only [hc, hp, hpos, Int.natAbs_zero, ite_self] at s1 s2 s3 s4 s5
  have hU : (free_slot e idx).used = (clear_used e idx).used := rfl
  have hlen := usedSlots_length_clear_used hidx hus hu
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcons, hfl, ?_,
    by rw [hU]; simp only [clear_used, Array.size_setIfInBounds]; exact hus, ?_, hvm⟩
  · show e.c_tot = _; unfold sum_capital at *; omega
  · show e.pnl_pos_tot = _; unfold sum_pos_pnl at *; omega
  · show e.total_open_interest = _; unfold sum_abs_pos at *; omega
  · show e.net_lp_pos = _; unfold sum_lp_pos at *; omega
  · show e.lp_sum_abs = _; unfold sum_lp_abs at *; omega
  · intro i hi hl
    have hi' : i ≠ idx ∧ is_used M e i = true := by
      rw [mem_usedSlots, is_used_congr hU, is_used_clear_used M e idx i hidx hus] at hi
      simpa [and_comm] using hi
    rw [acct_free_slot_other e idx i hsz hi'.1] at hl ⊢
    exact h6 i (mem_usedSlots.2 hi'.2) hl
  · show u16_sat_sub e.num_used_accounts 1 = _
    rw [usedSlots_congr hU]
    unfold u16_sat_sub satU
    have : (usedSlots M e).length ≤ M := by
      unfold usedSlots; exact Nat.le_trans (List.length_filter_le _ _) (by simp)
    unfold Percolator.U16_MAX at hM
    split <;> (try split) <;> omega
  · show (setAcct e idx empty_account).accounts.size = M; rw [setAcct_size]; exact hs
  · show (e.next_free.setIfInBounds idx e.free_head).size = M; rw [Array.size_setIfInBounds]; exact hnf

/-- Paying out an account's capital: take it from the vault and zero it, keeping the slab
    invariant (both sides of `V ≥ C_tot + I` drop by the same amount). -/
theorem payout_capital_inv {M : Nat} {e : RiskEngine} {idx : Nat} (hinv : SlabInv M e)
    (hu : is_used M e idx = true) (hv : (acct e idx).capital ≤ e.vault) :
    SlabInv M (set_capital { e with vault := u128_sat_sub e.vault (acct e idx).capital } idx 0) ∧
    (set_capital { e with vault := u128_sat_sub e.vault (acct e idx).capital } idx 0).vault + (acct e idx).capital = e.vault ∧
    (set_capital { e with vault := u128_sat_sub e.vault (acct e idx).capital } idx 0).c_tot + (acct e idx).capital = e.c_tot := by
  obtain ⟨ha, hc, hf, hs, hus, hnf, hvm⟩ := hinv
  have hct : e.c_tot ≤ U128_MAX := by unfold Conservation at hc; omega
  have hsz : idx < e.accounts.size := hs ▸ is_used_lt hu
  have hcap := cap_le_c_tot ha hu
  have hvault : u128_sat_sub e.vault (acct e idx).capital = e.vault - (acct e idx).capital :=
    u128_sat_sub_eq hvm
  have ha' : AggregatesExact M { e with vault := u128_sat_sub e.vault (acct e idx).capital } := ha
  have hagg := set_capital_aggregates (new := 0) hsz hu ha' hct (fun h0 => by
    show e.c_tot + (0 - (acct e idx).capital) ≤ U128_MAX; omega)
  have hctot : (set_capital { e with vault := u128_sat_sub e.vault (acct e idx).capital } idx 0).c_tot =
      e.c_tot - (acct e idx).capital := by
    show (if 0 ≥ (acct e idx).capital then u128_sat_add e.c_tot (0 - (acct e idx).capital)
      else u128_sat_sub e.c_tot ((acct e idx).capital - 0)) = _
    split
    · rw [u128_sat_add_eq (by omega)]; omega
    · rw [u128_sat_sub_eq hct]; omega
  have hvault' : (set_capital { e with vault := u128_sat_sub e.vault (acct e idx).capital } idx 0).vault =
      e.vault - (acct e idx).capital := hvault
  refine ⟨⟨hagg, ?_, ?_, ?_, hus, hnf, ?_⟩, ?_, ?_⟩
  · unfold Conservation at *
    rw [hctot, hvault']
    show e.c_tot - (acct e idx).capital + e.insurance_fund.balance ≤ e.vault - (acct e idx).capital
    omega
  · obtain ⟨l, h1, h2, h3, h4⟩ := hf
    exact ⟨l, h1, h2, h3, h4⟩
  · show (setAcct _ idx _).accounts.size = M; rw [setAcct_size]; exact hs
  · rw [hvault']; omega
  · rw [hvault']; omega
  · rw [hctot]; omega

/-- `close_account` pays out exactly the account's capital after settlement and leaves no
    residue: the vault and `c_tot` each drop by exactly that amount, insurance is untouched, the
    slot is wiped to `empty_account` and marked free, and the slab invariant (exact aggregates,
    conservation, free list) still holds. Hypotheses: the invariant holds before;
    `touch_account_full` (defined with the crank, passed as a parameter) preserves it and does
    not free the slot; `MAX_ACCOUNTS ≤ u16::MAX`. -/
theorem close_account_spec {M : Nat}
    {touch_full : RiskEngine → Nat → Nat → Nat → Result RiskEngine}
    (htouch : ∀ e0 e1 : RiskEngine, ∀ i n o : Nat, SlabInv M e0 → is_used M e0 i = true →
      touch_full e0 i n o = .ok e1 → SlabInv M e1 ∧ is_used M e1 i = true)
    (hM : M ≤ U16_MAX) {e e' : RiskEngine} {idx now oracle c : Nat} (hinv : SlabInv M e)
    (h : close_account M touch_full e idx now oracle = .ok (e', c)) :
    SlabInv M e' ∧ ∃ e1 : RiskEngine, SlabInv M e1 ∧ c = (acct e1 idx).capital ∧
      e'.vault + c = e1.vault ∧ e'.c_tot + c = e1.c_tot ∧
      e'.insurance_fund = e1.insurance_fund ∧
      is_used M e' idx = false ∧ acct e' idx = empty_account := by
  unfold close_account at h
  split at h
  · cases h
  rename_i e0 hslot
  have hinv0 : SlabInv M e0 := by
    unfold set_current_slot_monotonic at hslot
    split at hslot
    · cases hslot
    · simp only [Except.ok.injEq] at hslot; rw [← hslot]; exact hinv
  split at h
  · cases h
  rename_i hcond
  have hu0 : is_used M e0 idx = true := by simp_all
  split at h
  · cases h
  rename_i e1 htf
  have ⟨hinv1, hu1⟩ := htouch e0 e1 idx now oracle hinv0 hu0 htf
  split at h
  · cases h
  rename_i hpos
  dsimp only at h
  generalize he2 : (if (acct e1 idx).fee_credits < 0 then
      setAcct e1 idx { acct e1 idx with fee_credits := 0 } else e1) = e2 at h
  have hsz1 : idx < e1.accounts.size := hinv1.2.2.2.1 ▸ is_used_lt hu1
  have hacc : acct e2 idx = { acct e1 idx with fee_credits := if (acct e1 idx).fee_credits < 0 then 0
      else (acct e1 idx).fee_credits } := by
    rw [← he2]; split
    · rw [acct_setAcct_same hsz1]; try simp [*]
    · simp [*]
  have hinv2 : SlabInv M e2 ∧ is_used M e2 idx = true ∧ e2.vault = e1.vault ∧ e2.c_tot = e1.c_tot ∧
      e2.insurance_fund = e1.insurance_fund := by
    rw [← he2]; split
    · obtain ⟨ha, hc, hf, hs, hus, hnf, hvm⟩ := hinv1
      refine ⟨⟨setAcct_inert_aggregates hsz1 hu1 ha rfl rfl rfl rfl, hc, ?_, by rw [setAcct_size]; exact hs,
        hus, hnf, hvm⟩, hu1, rfl, rfl, rfl⟩
      obtain ⟨l, h1, h2, h3, h4⟩ := hf; exact ⟨l, h1, h2, h3, h4⟩
    · exact ⟨hinv1, hu1, rfl, rfl, rfl⟩
  obtain ⟨hinv2, hu2, hv2, hc2, hi2⟩ := hinv2
  have hcap2 : (acct e2 idx).capital = (acct e1 idx).capital := by rw [hacc]
  have hpnl2 : (acct e2 idx).pnl = (acct e1 idx).pnl := by rw [hacc]
  have hpos2 : (acct e2 idx).position_size = (acct e1 idx).position_size := by rw [hacc]
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hp1 hp2 hvlt
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have ⟨hpinv, hpv, hpc⟩ := payout_capital_inv hinv2 hu2 (by omega)
  have hsz3 : idx < (set_capital { e2 with vault := u128_sat_sub e2.vault (acct e2 idx).capital } idx 0).accounts.size := by
    rw [hpinv.2.2.2.1]; exact is_used_lt hu2
  have hacc3 : acct (set_capital { e2 with vault := u128_sat_sub e2.vault (acct e2 idx).capital } idx 0) idx =
      { acct e2 idx with capital := 0 } := acct_setAcct_self _ idx _ (by
        show idx < e2.accounts.size; exact hinv2.2.2.2.1 ▸ is_used_lt hu2)
  have hfree := free_slot_inv hpinv hM hu2 (by rw [hacc3]) (by
      rw [hacc3]; show clamp_pos_i128 (acct e2 idx).pnl = 0
      unfold clamp_pos_i128; rw [hpnl2]; split <;> omega)
    (by rw [hacc3]; show (acct e2 idx).position_size = 0; rw [hpos2]; omega)
  refine ⟨hfree, e2, hinv2, hcap2.symm ▸ rfl, ?_, ?_, rfl, ?_, acct_free_slot_self _ idx hsz3⟩
  · show (set_capital _ idx 0).vault + _ = _; exact hpv
  · show (set_capital _ idx 0).c_tot + _ = _; exact hpc
  · exact (free_slot_freelist hpinv.2.2.1 hpinv.2.2.2.2.1 hpinv.2.2.2.2.2.1 hM (is_used_lt hu2) hu2).1

/-! ## Other account operations -/

/-- Rewriting a used account without touching capital, PnL, position or kind keeps the slab
    invariant. -/
theorem setAcct_inert_inv {M : Nat} {e : RiskEngine} {idx : Nat} {a : Account} (hinv : SlabInv M e)
    (hu : is_used M e idx = true) (hc : a.capital = (acct e idx).capital) (hp : a.pnl = (acct e idx).pnl)
    (hpos : a.position_size = (acct e idx).position_size) (hk : a.kind = (acct e idx).kind) :
    SlabInv M (setAcct e idx a) := by
  obtain ⟨ha, hcons, hf, hs, hus, hnf, hvm⟩ := hinv
  have hsz : idx < e.accounts.size := hs ▸ is_used_lt hu
  refine ⟨setAcct_inert_aggregates hsz hu ha hc hp hpos hk, hcons, ?_, by rw [setAcct_size]; exact hs,
    hus, hnf, hvm⟩
  obtain ⟨l, h1, h2, h3, h4⟩ := hf; exact ⟨l, h1, h2, h3, h4⟩

/-- `pay_fee_debt_from_capital` (sweep capital into insurance against fee debt) keeps the slab
    invariant. -/
theorem pay_fee_debt_from_capital_inv {M : Nat} {e : RiskEngine} {idx : Nat} (hinv : SlabInv M e)
    (hu : is_used M e idx = true) : SlabInv M (pay_fee_debt_from_capital e idx) := by
  unfold pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · rename_i _ hpay
      obtain ⟨ha, hc, hf, hs, hus, hnf, hvm⟩ := hinv
      have hct : e.c_tot ≤ U128_MAX := by unfold Conservation at hc; omega
      have hsz : idx < e.accounts.size := hs ▸ is_used_lt hu
      have hcap := cap_le_c_tot ha hu
      generalize hp : min (neg_i128_to_u128 (acct e idx).fee_credits) (acct e idx).capital = pay at *
      have hpc : pay ≤ (acct e idx).capital := by rw [← hp]; exact Nat.min_le_right _ _
      have hnew : u128_sat_sub (acct e idx).capital pay = (acct e idx).capital - pay :=
        u128_sat_sub_eq (Nat.le_trans hcap hct)
      have hagg := set_capital_aggregates (new := u128_sat_sub (acct e idx).capital pay) hsz hu ha hct
        (fun h0 => by omega)
      have hctot : (set_capital e idx (u128_sat_sub (acct e idx).capital pay)).c_tot = e.c_tot - pay := by
        show (if _ ≥ (acct e idx).capital then u128_sat_add e.c_tot _ else u128_sat_sub e.c_tot _) = _
        rw [hnew]; split
        · rw [u128_sat_add_eq (by omega)]; omega
        · rw [u128_sat_sub_eq hct]; omega
      have hsz' : idx < (set_capital e idx (u128_sat_sub (acct e idx).capital pay)).accounts.size := by
        rw [size_set_capital]; exact hsz
      have hinv' : SlabInv M { set_capital e idx (u128_sat_sub (acct e idx).capital pay) with
          insurance_fund := { balance := u128_sat_add (set_capital e idx (u128_sat_sub (acct e idx).capital pay)).insurance_fund.balance pay
                              fee_revenue := u128_sat_add (set_capital e idx (u128_sat_sub (acct e idx).capital pay)).insurance_fund.fee_revenue pay } } := by
        refine ⟨hagg, ?_, ?_, by rw [← hs]; exact size_set_capital _ _ _, hus, hnf, hvm⟩
        · unfold Conservation at *
          have := u128_sat_add_le e.insurance_fund.balance pay
          show (set_capital e idx (u128_sat_sub (acct e idx).capital pay)).c_tot +
            u128_sat_add e.insurance_fund.balance pay ≤ e.vault
          rw [hctot]; omega
        · obtain ⟨l, h1, h2, h3, h4⟩ := hf; exact ⟨l, h1, h2, h3, h4⟩
      exact setAcct_inert_inv hinv' hu rfl rfl rfl rfl
    · exact hinv
  · exact hinv

/-- `set_owner` keeps the slab invariant. -/
theorem set_owner_inv {M : Nat} {e e' : RiskEngine} {idx : Nat} {caller owner : Bytes32}
    (hinv : SlabInv M e) (h : set_owner M e idx caller owner = .ok e') : SlabInv M e' := by
  unfold set_owner at h
  split at h; · cases h
  have hu : is_used M e idx = true := by simp_all
  split at h; · cases h
  dsimp only at h
  by_cases hauth : (if (acct e idx).owner = ZERO32 then caller = owner else caller = (acct e idx).owner)
  · rw [if_neg (fun hn => hn hauth)] at h
    simp only [Except.ok.injEq] at h; rw [← h]
    exact setAcct_inert_inv hinv hu rfl rfl rfl rfl
  · rw [if_pos hauth] at h; cases h

/-- `set_reserved_pnl` keeps the slab invariant. -/
theorem set_reserved_pnl_inv {M : Nat} {e e' : RiskEngine} {idx r : Nat}
    (hinv : SlabInv M e) (h : set_reserved_pnl M e idx r = .ok e') : SlabInv M e' := by
  unfold set_reserved_pnl at h
  split at h; · cases h
  have hu : is_used M e idx = true := by simp_all
  split at h; · cases h
  simp only [Except.ok.injEq] at h; rw [← h]
  exact setAcct_inert_inv hinv hu rfl rfl rfl rfl

/-- `deposit_fee_credits` keeps the slab invariant: the deposit enters the vault and the
    insurance fund in equal amounts (both checked not to overflow). -/
theorem deposit_fee_credits_inv {M : Nat} {e e' : RiskEngine} {idx amount now : Nat}
    (hinv : SlabInv M e) (h : deposit_fee_credits M e idx amount now = .ok e') : SlabInv M e' := by
  unfold deposit_fee_credits at h
  by_cases hc0 : idx ≥ M ∨ !is_used M e idx
  · rw [if_pos hc0] at h; exact absurd h (by simp)
  rw [if_neg hc0] at h
  have hu : is_used M e idx = true := by simp_all
  cases hopt : (i128_try_from_u128 amount).bind (i128_checked_add (acct e idx).fee_credits) with
  | none => rw [hopt] at h; exact absurd h (by simp)
  | some nc =>
    rw [hopt] at h
    cases hci : check_inflow e amount amount 0 0 with
    | error err => rw [hci] at h; exact absurd h (by simp)
    | ok u =>
      have hc := check_inflow_ok hci
      rw [hci] at h
      cases hslot : set_current_slot_monotonic e now with
      | error err => rw [hslot] at h; exact absurd h (by simp)
      | ok e1 =>
        rw [hslot] at h
        have he1 : e1 = { e with current_slot := now } := by
          unfold set_current_slot_monotonic at hslot
          by_cases hn : now < e.current_slot
          · rw [if_pos hn] at hslot; exact absurd hslot (by simp)
          · rw [if_neg hn] at hslot; simp only [Except.ok.injEq] at hslot; exact hslot.symm
        subst he1
        simp only [Except.ok.injEq] at h; rw [← h]
        obtain ⟨ha, hcons, hf, hs, hus, hnf, hvm⟩ := hinv
        have hinv' : SlabInv M { e with
            current_slot := now
            vault := u128_sat_add e.vault amount
            insurance_fund :=
              { balance := u128_sat_add e.insurance_fund.balance amount
                fee_revenue := u128_sat_add e.insurance_fund.fee_revenue amount } } := by
          refine ⟨ha, ?_, ?_, hs, hus, hnf, ?_⟩
          · unfold Conservation at *
            show e.c_tot + u128_sat_add e.insurance_fund.balance amount ≤ u128_sat_add e.vault amount
            rw [u128_sat_add_eq hc.1, u128_sat_add_eq hc.2.1]; omega
          · obtain ⟨l, h1, h2, h3, h4⟩ := hf; exact ⟨l, h1, h2, h3, h4⟩
          · show u128_sat_add e.vault amount ≤ U128_MAX; rw [u128_sat_add_eq hc.1]; exact hc.1
        exact setAcct_inert_inv hinv' hu rfl rfl rfl rfl

/-! ## Opening an account -/

/-- Marking a free slot used and writing an account into it adds exactly that account's term
    to every slot sum. -/
theorem slotSum_insert {M : Nat} {e E : RiskEngine} {idx : Nat} {a : Account} (g : Account → Nat)
    (hidx : idx < M) (hfree : is_used M e idx = false)
    (hU : ∀ i, is_used M E i = (is_used M e i || decide (i = idx)))
    (hA : ∀ i, acct E i = if i = idx then a else acct e i) :
    slotSum M E g = slotSum M e g + g a := by
  unfold slotSum usedSlots
  have hq : (List.range M).filter (is_used M E) = (List.range M).filter (fun i => is_used M e i || decide (i = idx)) :=
    List.filter_congr (fun i _ => hU i)
  have hmap : ((List.range M).filter (is_used M e)).map (fun i => g (acct E i)) =
      ((List.range M).filter (is_used M e)).map (fun i => g (acct e i)) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_filter] at hi
    have : i ≠ idx := fun he => by subst he; rw [hfree] at hi; exact Bool.false_ne_true hi.2
    rw [hA i]; simp [this]
  rw [hq, sum_filter_insert_nat List.nodup_range (List.mem_range.2 hidx) (is_used M e) _ hfree
    (by simp) (fun i hi => by simp [hi])]
  rw [hmap, hA idx]; simp

theorem slotSumI_insert {M : Nat} {e E : RiskEngine} {idx : Nat} {a : Account} (g : Account → Int)
    (hidx : idx < M) (hfree : is_used M e idx = false)
    (hU : ∀ i, is_used M E i = (is_used M e i || decide (i = idx)))
    (hA : ∀ i, acct E i = if i = idx then a else acct e i) :
    slotSumI M E g = slotSumI M e g + g a := by
  unfold slotSumI usedSlots
  have hq : (List.range M).filter (is_used M E) = (List.range M).filter (fun i => is_used M e i || decide (i = idx)) :=
    List.filter_congr (fun i _ => hU i)
  have hmap : ((List.range M).filter (is_used M e)).map (fun i => g (acct E i)) =
      ((List.range M).filter (is_used M e)).map (fun i => g (acct e i)) := by
    apply List.map_congr_left
    intro i hi
    rw [List.mem_filter] at hi
    have : i ≠ idx := fun he => by subst he; rw [hfree] at hi; exact Bool.false_ne_true hi.2
    rw [hA i]; simp [this]
  rw [hq, sum_filter_insert_int List.nodup_range (List.mem_range.2 hidx) (is_used M e) _ hfree
    (by simp) (fun i hi => by simp [hi])]
  rw [hmap, hA idx]; simp

/-- The aggregates stay exact when a free slot becomes used with an account that has no PnL
    and no position, and `c_tot` grows by its capital. -/
theorem aggregates_insert {M : Nat} {e E : RiskEngine} {idx : Nat} {a : Account}
    (ha : AggregatesExact M e) (hidx : idx < M) (hfree : is_used M e idx = false)
    (hU : ∀ i, is_used M E i = (is_used M e i || decide (i = idx)))
    (hA : ∀ i, acct E i = if i = idx then a else acct e i)
    (hp0 : a.pnl = 0) (hpos0 : a.position_size = 0)
    (hC : E.c_tot = e.c_tot + a.capital) (hP : E.pnl_pos_tot = e.pnl_pos_tot)
    (hO : E.total_open_interest = e.total_open_interest) (hL : E.net_lp_pos = e.net_lp_pos)
    (hLA : E.lp_sum_abs = e.lp_sum_abs) (hLM : E.lp_max_abs = e.lp_max_abs)
    (hN : E.num_used_accounts = e.num_used_accounts + 1)
    (hlen : (usedSlots M E).length = (usedSlots M e).length + 1) : AggregatesExact M E := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sum_capital; rw [slotSum_insert _ hidx hfree hU hA, hC, h1]; rfl
  · unfold sum_pos_pnl; rw [slotSum_insert _ hidx hfree hU hA, hP, h2, hp0]; rfl
  · unfold sum_abs_pos; rw [slotSum_insert _ hidx hfree hU hA, hO, h3, hpos0]; rfl
  · unfold sum_lp_pos; rw [slotSumI_insert _ hidx hfree hU hA, hL, h4, hpos0]; simp; rfl
  · unfold sum_lp_abs; rw [slotSum_insert _ hidx hfree hU hA, hLA, h5, hpos0]; simp; rfl
  · intro i hi hl
    rw [hLM]
    rw [mem_usedSlots, hU] at hi
    rw [hA] at hl ⊢
    by_cases hii : i = idx
    · simp only [hii, ite_true, hpos0, Int.natAbs_zero]; exact Nat.zero_le _
    · simp only [hii, ite_false, decide_false, Bool.or_false] at hl hi ⊢
      exact h6 i (mem_usedSlots.2 hi) hl
  · rw [hN, hlen, h7]

theorem FreeListOK_congr {M : Nat} {e1 e2 : RiskEngine} (h : FreeListOK M e1)
    (hn : e1.next_free = e2.next_free) (hh : e1.free_head = e2.free_head) (hu : e1.used = e2.used) :
    FreeListOK M e2 := by
  obtain ⟨l, hc, hnd, hm, hl⟩ := h
  refine ⟨l, hn ▸ hh ▸ hc, hnd, fun i hi => ?_, by rw [usedSlots_congr hu.symm]; exact hl⟩
  rw [is_used_congr hu.symm]; exact hm i hi

theorem u128_sat_add_le_max (a b : Nat) : u128_sat_add a b ≤ U128_MAX := by
  unfold u128_sat_add satU Percolator.U128_MAX
  split <;> (try split) <;> omega

/-- Opening an account (user or LP) keeps the whole slab invariant: the new account occupies a
    slot that was free, enters every aggregate exactly once (with its excess payment as
    capital), the free list stays valid and the vault still covers capital plus insurance.
    Hypothesis `MAX_ACCOUNTS ≤ u16::MAX`: the slot count must fit the `u16` counter
    `num_used_accounts` (`colada.rs:1023`); production has 4096. -/
theorem add_account_inv {M : Nat} {e e' : RiskEngine} {kind : AccountKind} {prog ctx : Bytes32}
    {fee idx : Nat} (hinv : SlabInv M e) (hM : M ≤ U16_MAX)
    (h : add_account e kind prog ctx fee = .ok (e', idx)) :
    SlabInv M e' ∧ is_used M e idx = false ∧ is_used M e' idx = true := by
  have hcons' := add_account_conservation hinv.2.1 h
  obtain ⟨ha, hcons, hf, hs, hus, hnf, hvm⟩ := hinv
  simp only [add_account] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hci
  have hc := check_inflow_ok hci
  split at h
  · cases h
  rename_i e2 i2 halloc
  obtain ⟨hlt, hfree, -, -, hfl2⟩ := alloc_slot_fresh (M := M) (by exact hf) (by exact hus) halloc
  unfold alloc_slot at halloc
  split at halloc
  · cases halloc
  simp only [Except.ok.injEq, Prod.mk.injEq] at halloc
  obtain ⟨rfl, rfl⟩ := halloc
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨he', rfl⟩ := h
  have hsz : e.free_head < e.accounts.size := hs ▸ hlt
  have hexc : u128_sat_sub fee e.params.new_account_fee = fee - e.params.new_account_fee :=
    u128_sat_sub_eq (by unfold Percolator.U128_MAX at hc ⊢; omega)
  have hU' : e'.used = (set_used e e.free_head).used := by rw [← he']; split <;> rfl
  have hNF : e'.next_free = e.next_free := by rw [← he']; split <;> rfl
  have hFH : e'.free_head = e.next_free.getD e.free_head 0 := by rw [← he']; split <;> rfl
  obtain ⟨a, hAcc, hp0, hpos0, hcap⟩ : ∃ a : Account,
      e'.accounts = (setAcct e e.free_head a).accounts ∧ a.pnl = 0 ∧ a.position_size = 0 ∧
      a.capital = fee - e.params.new_account_fee := by
    rw [← he']; split <;> exact ⟨_, rfl, rfl, rfl, hexc⟩
  have hC : e'.c_tot = e.c_tot + a.capital := by
    rw [hcap, ← hexc, ← he']
    split
    · exact u128_sat_add_eq hc.2.2.2.1
    · rename_i hn
      show e.c_tot = e.c_tot + u128_sat_sub fee e.params.new_account_fee
      omega
  have hV : e'.vault = u128_sat_add e.vault fee := by rw [← he']; split <;> rfl
  have hUi : ∀ i, is_used M e' i = (is_used M e i || decide (i = e.free_head)) := fun i => by
    rw [is_used_congr hU']; exact is_used_set_used M e e.free_head i hlt hus
  have hAi : ∀ i, acct e' i = if i = e.free_head then a else acct e i := fun i => by
    have : acct e' i = acct (setAcct e e.free_head a) i := by unfold acct; rw [hAcc]
    rw [this]; exact acct_setAcct e e.free_head i a hsz
  have hlen : (usedSlots M e').length = (usedSlots M e).length + 1 := by
    rw [usedSlots_congr hU']; exact usedSlots_length_set_used hlt hus hfree
  have hfl' : FreeListOK M e' := FreeListOK_congr hfl2 hNF.symm hFH.symm hU'.symm
  have hlenM : (usedSlots M e).length + 1 ≤ M := by
    obtain ⟨l, -, -, -, hl4⟩ := hfl'
    omega
  have hN : e'.num_used_accounts = e.num_used_accounts + 1 := by
    have : e'.num_used_accounts = u16_sat_add e.num_used_accounts 1 := by
      rw [← he']; split <;> rfl
    rw [this, ha.2.2.2.2.2.2]
    unfold u16_sat_add satU
    unfold U16_MAX at hM
    split <;> (try split) <;> omega
  refine ⟨⟨aggregates_insert ha hlt hfree hUi hAi hp0 hpos0 hC
      (by rw [← he']; split <;> rfl) (by rw [← he']; split <;> rfl)
      (by rw [← he']; split <;> rfl) (by rw [← he']; split <;> rfl)
      (by rw [← he']; split <;> rfl) hN hlen,
    hcons', hfl',
    by rw [hAcc, size_setAcct, hs], by rw [hU']; unfold set_used; simp [hus],
    by rw [hNF, hnf], by rw [hV]; exact u128_sat_add_le_max _ _⟩, hfree, ?_⟩
  rw [hUi]; simp

/-! ## Dust collection -/

theorem SlabInv_frame {M : Nat} {e e' : RiskEngine} (hinv : SlabInv M e) (ha : AggregatesExact M e')
    (hc : Conservation e') (hu : e'.used = e.used) (hn : e'.next_free = e.next_free)
    (hh : e'.free_head = e.free_head) (hs : e'.accounts.size = e.accounts.size)
    (hv : e'.vault = e.vault) : SlabInv M e' := by
  obtain ⟨-, -, hf, hs0, hus, hnf, hvm⟩ := hinv
  refine ⟨ha, hc, FreeListOK_congr hf hn.symm hh.symm hu.symm, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact hs0
  · rw [hu]; exact hus
  · rw [hn]; exact hnf
  · rw [hv]; exact hvm

/-- Writing an account's PnL keeps the slab invariant, provided the new profit total fits
    in `u128` (`set_pnl` saturates otherwise, `colada.rs:898`). -/
theorem set_pnl_inv {M : Nat} {e : RiskEngine} {idx : Nat} {new : Int} (hinv : SlabInv M e)
    (hu : is_used M e idx = true) (hno : e.pnl_pos_tot + clamp_pos_i128 new ≤ U128_MAX) :
    SlabInv M (set_pnl e idx new) :=
  SlabInv_frame hinv
    (set_pnl_aggregates (by rw [hinv.2.2.2.1]; exact is_used_lt hu) hu hinv.1 hno)
    hinv.2.1 rfl rfl rfl (setAcct_size _ _ _) rfl

theorem acct_setAcct_ne (e : RiskEngine) (idx j : Nat) (a : Account) (hj : j ≠ idx) :
    acct (setAcct e idx a) j = acct e j := by
  unfold acct setAcct
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  simp [Ne.symm hj]

theorem charge_maintenance_fee_frame (e : RiskEngine) (idx now dt : Nat) :
    (charge_maintenance_fee e idx now dt).1.used = e.used ∧
    (charge_maintenance_fee e idx now dt).1.pnl_pos_tot = e.pnl_pos_tot ∧
    ∀ j, j ≠ idx → acct (charge_maintenance_fee e idx now dt).1 j = acct e j := by
  unfold charge_maintenance_fee
  dsimp only
  split
  · refine ⟨rfl, rfl, fun j hj => ?_⟩
    simp only [set_capital, setAcct, acct, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
      Ne.symm hj, ite_false]
  · refine ⟨rfl, rfl, fun j hj => ?_⟩
    simp only [acct_setAcct_ne _ _ _ _ hj]

theorem settle_best_effort_frame {M : Nat} {e e' : RiskEngine} {idx now paid : Nat}
    (h : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', paid)) :
    e'.used = e.used ∧ e'.pnl_pos_tot = e.pnl_pos_tot ∧ ∀ j, j ≠ idx → acct e' j = acct e j := by
  unfold settle_maintenance_fee_best_effort_for_crank at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact ⟨rfl, rfl, fun _ _ => rfl⟩
  · simp only [Except.ok.injEq] at h
    have he : e' = (charge_maintenance_fee e idx now (u64_sat_sub now (acct e idx).last_fee_slot)).1 := by
      rw [h]
    rw [he]; exact charge_maintenance_fee_frame e idx now _

theorem and_u64_bit_ne_zero {w b : Nat} (hb : b < 64) (h : w &&& u64_bit b ≠ 0) :
    w.testBit b = true := by
  cases hw : w.testBit b
  · exfalso; apply h
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, testBit_u64_bit b j hb]
    by_cases hj : b = j
    · subst hj; simp [hw]
    · simp [hj]
  · rfl

theorem u128_sat_sub_le_max (a b : Nat) : u128_sat_sub a b ≤ U128_MAX := by
  unfold u128_sat_sub satU Percolator.U128_MAX
  split <;> (try split) <;> omega

theorem acct_set_pnl_self (e : RiskEngine) (idx : Nat) (v : Int) (hsz : idx < e.accounts.size) :
    acct (set_pnl e idx v) idx = { acct e idx with pnl := v } :=
  acct_setAcct_self _ idx _ hsz

/-- The write-off step of dust collection keeps the slab invariant and leaves the account with
    zero PnL, the same capital and the same position. Hypotheses: the slot is used and its PnL
    is not positive (`garbage_collect_dust` checks both first, `colada.rs:1588`, `:1612`);
    `pnl_pos_tot` fits in `u128` (it is a `u128` field, `RiskEngine.WF`). -/
theorem gc_snap_spec {M : Nat} {e : RiskEngine} {idx : Nat} (hinv : SlabInv M e)
    (hP : e.pnl_pos_tot ≤ U128_MAX) (hu : is_used M e idx = true) (hpnl : (acct e idx).pnl ≤ 0) :
    SlabInv M (gc_snap_and_writeoff e idx) ∧ (gc_snap_and_writeoff e idx).pnl_pos_tot ≤ U128_MAX ∧
    (gc_snap_and_writeoff e idx).used = e.used ∧
    (∀ j, j ≠ idx → acct (gc_snap_and_writeoff e idx) j = acct e j) ∧
    (acct (gc_snap_and_writeoff e idx) idx).capital = (acct e idx).capital ∧
    (acct (gc_snap_and_writeoff e idx) idx).pnl = 0 ∧
    (acct (gc_snap_and_writeoff e idx) idx).position_size = (acct e idx).position_size := by
  have hsz : idx < e.accounts.size := by rw [hinv.2.2.2.1]; exact is_used_lt hu
  unfold gc_snap_and_writeoff
  dsimp only
  obtain ⟨e2, he2, hinv2, hU2, hF2, hc2, hp2, hpos2, hP2⟩ : ∃ e2,
      (if (acct e idx).funding_index ≠ e.funding_index_qpb_e6 then
        setAcct e idx { acct e idx with funding_index := e.funding_index_qpb_e6 } else e) = e2 ∧
      SlabInv M e2 ∧ e2.used = e.used ∧ (∀ j, j ≠ idx → acct e2 j = acct e j) ∧
      (acct e2 idx).capital = (acct e idx).capital ∧ (acct e2 idx).pnl = (acct e idx).pnl ∧
      (acct e2 idx).position_size = (acct e idx).position_size ∧ e2.pnl_pos_tot ≤ U128_MAX := by
    split
    · refine ⟨_, rfl, setAcct_inert_inv hinv hu rfl rfl rfl rfl, rfl,
        fun j hj => acct_setAcct_ne _ _ _ _ hj, ?_, ?_, ?_, hP⟩ <;> rw [acct_setAcct_self e idx _ hsz]
    · exact ⟨_, rfl, hinv, rfl, fun _ _ => rfl, rfl, rfl, rfl, hP⟩
  rw [he2]
  have hu2 : is_used M e2 idx = true := by rw [is_used_congr hU2]; exact hu
  have hsz2 : idx < e2.accounts.size := by rw [hinv2.2.2.2.1]; exact is_used_lt hu2
  split
  · refine ⟨set_pnl_inv hinv2 hu2 (by rw [show clamp_pos_i128 0 = 0 by decide]; omega),
      u128_sat_sub_le_max _ _, hU2, fun j hj => ?_, ?_, ?_, ?_⟩
    · rw [← hF2 j hj]; exact acct_setAcct_ne _ _ _ _ hj
    · rw [acct_set_pnl_self _ _ _ hsz2]; exact hc2
    · rw [acct_set_pnl_self _ _ _ hsz2]
    · rw [acct_set_pnl_self _ _ _ hsz2]; exact hpos2
  · rename_i hneg
    exact ⟨hinv2, hP2, hU2, hF2, hc2, by omega, hpos2⟩

/-- A slot queued for freeing: used, with no capital, no PnL and no position. -/
def Dust (M : Nat) (e : RiskEngine) (j : Nat) : Prop :=
  is_used M e j = true ∧ (acct e j).capital = 0 ∧ (acct e j).pnl = 0 ∧ (acct e j).position_size = 0

theorem Dust.transport {M : Nat} {e e' : RiskEngine} {j : Nat} (h : Dust M e j)
    (hu : e'.used = e.used) (ha : acct e' j = acct e j) : Dust M e' j := by
  refine ⟨by rw [is_used_congr hu]; exact h.1, ?_⟩
  rw [ha]; exact h.2

/-- One visit of the dust scan keeps the slab invariant, touches only slot `idx` (and never
    the bitmap), and queues `idx` only if it is a used slot left with no capital, PnL or
    position. Hypotheses: `idx < MAX_ACCOUNTS` (the scan masks it, `colada.rs:1583`);
    `pnl_pos_tot` fits in `u128` (`RiskEngine.WF`). -/
theorem gc_visit_spec {M : Nat} {e : RiskEngine} {idx : Nat} (hinv : SlabInv M e)
    (hP : e.pnl_pos_tot ≤ U128_MAX) (hidx : idx < M) :
    SlabInv M (gc_visit M e idx).1 ∧ (gc_visit M e idx).1.pnl_pos_tot ≤ U128_MAX ∧
    (gc_visit M e idx).1.used = e.used ∧
    (∀ j, j ≠ idx → acct (gc_visit M e idx).1 j = acct e j) ∧
    ((gc_visit M e idx).2 = true → Dust M (gc_visit M e idx).1 idx) := by
  unfold gc_visit
  dsimp only
  by_cases hb : e.used.getD (idx >>> 6) 0 &&& u64_bit (idx &&& 63) = 0
  · rw [if_pos hb]; exact ⟨hinv, hP, rfl, fun _ _ => rfl, fun h => by cases h⟩
  rw [if_neg hb]
  have hu : is_used M e idx = true := by
    have h63 : idx &&& 63 = idx % 64 := Nat.and_two_pow_sub_one_eq_mod idx 6
    have h6 : idx >>> 6 = idx / 64 := Nat.shiftRight_eq_div_pow idx 6
    rw [h63, h6] at hb
    exact (is_used_iff M e idx).2 ⟨hidx, and_u64_bit_ne_zero (Nat.mod_lt _ (by decide)) hb⟩
  by_cases hl : (acct e idx).is_lp = true
  · rw [if_pos hl]; exact ⟨hinv, hP, rfl, fun _ _ => rfl, fun h => by cases h⟩
  rw [if_neg hl]
  generalize hE1 : swallowState (settle_maintenance_fee_best_effort_for_crank M e idx e.current_slot) e = e1
  have ⟨hinv1, hP1, hU1, hF1⟩ : SlabInv M e1 ∧ e1.pnl_pos_tot ≤ U128_MAX ∧ e1.used = e.used ∧
      ∀ j, j ≠ idx → acct e1 j = acct e j := by
    rw [← hE1]; unfold swallowState
    split
    · rename_i hr
      obtain ⟨a1, a2, a3⟩ := settle_best_effort_frame hr
      exact ⟨settle_maintenance_fee_best_effort_inv hinv hr, by rw [a2]; exact hP, a1, a3⟩
    · exact ⟨hinv, hP, rfl, fun _ _ => rfl⟩
  have hu1 : is_used M e1 idx = true := by rw [is_used_congr hU1]; exact hu
  by_cases hd : (acct e1 idx).position_size ≠ 0 ∨ (acct e1 idx).capital ≠ 0 ∨
      (acct e1 idx).reserved_pnl ≠ 0 ∨ (acct e1 idx).pnl > 0 ∨ (acct e1 idx).fee_credits > 0
  · rw [if_pos hd]; exact ⟨hinv1, hP1, hU1, hF1, fun h => by cases h⟩
  rw [if_neg hd]
  have hpos : (acct e1 idx).position_size = 0 := by omega
  have hcap : (acct e1 idx).capital = 0 := by omega
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := gc_snap_spec hinv1 hP1 hu1 (by omega)
  refine ⟨s1, s2, s3.trans hU1, fun j hj => (s4 j hj).trans (hF1 j hj),
    fun _ => ⟨by rw [is_used_congr s3]; exact hu1, by rw [s5]; exact hcap, s6, by rw [s7]; exact hpos⟩⟩

theorem gc_scan_spec {M start : Nat} (hM : 0 < M) : ∀ (offs : List Nat) (e : RiskEngine) (q : List Nat),
    SlabInv M e → e.pnl_pos_tot ≤ U128_MAX → q.Nodup → (∀ j ∈ q, Dust M e j) →
    (offs.map (fun o => (start + o) &&& ACCOUNT_IDX_MASK M)).Nodup →
    (∀ o ∈ offs, (start + o) &&& ACCOUNT_IDX_MASK M ∉ q) →
    SlabInv M (gc_scan M start offs e q).1 ∧ (gc_scan M start offs e q).2.Nodup ∧
    ∀ j ∈ (gc_scan M start offs e q).2, Dust M (gc_scan M start offs e q).1 j := by
  intro offs
  induction offs with
  | nil => intro e q hinv _ hq hd _ _; exact ⟨hinv, hq, hd⟩
  | cons o rest ih =>
    intro e q hinv hP hq hd hn hnq
    simp only [gc_scan]
    split
    · exact ⟨hinv, hq, hd⟩
    have hidx : (start + o) &&& ACCOUNT_IDX_MASK M < M :=
      Nat.lt_of_le_of_lt Nat.and_le_right (by unfold ACCOUNT_IDX_MASK; omega)
    obtain ⟨v1, v2, v3, v4, v5⟩ := gc_visit_spec hinv hP hidx
    generalize hv : gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v at v1 v2 v3 v4 v5
    obtain ⟨e1, b⟩ := v
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    have hnot : (start + o) &&& ACCOUNT_IDX_MASK M ∉ q := hnq o List.mem_cons_self
    have hold : ∀ j ∈ q, Dust M e1 j := fun j hj =>
      Dust.transport (hd j hj) v3 (v4 j (fun he => hnot (he ▸ hj)))
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih e1 q v1 v2 hq hold hn.2 (fun o' ho' => hnq o' (List.mem_cons_of_mem _ ho'))
    · simp only [↓reduceIte]
      apply ih e1 _ v1 v2
      · rw [List.nodup_append]
        refine ⟨hq, by simp, ?_⟩
        intro a ha b' hb' hab
        simp only [List.mem_singleton] at hb'
        exact hnot (by rw [← hb', ← hab]; exact ha)
      · intro j hj
        rw [List.mem_append, List.mem_singleton] at hj
        rcases hj with hj | hj
        · exact hold j hj
        · subst hj; exact v5 rfl
      · exact hn.2
      · intro o' ho'
        have h1 := hnq o' (List.mem_cons_of_mem _ ho')
        have h2 : (start + o') &&& ACCOUNT_IDX_MASK M ≠ (start + o) &&& ACCOUNT_IDX_MASK M :=
          fun he => hn.1 ⟨o', ho', he⟩
        simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨h1, h2⟩

/-- Freeing a list of distinct dust slots one after the other keeps the slab invariant. -/
theorem free_fold_inv {M : Nat} (hM : M ≤ U16_MAX) : ∀ (q : List Nat) (e : RiskEngine),
    SlabInv M e → q.Nodup → (∀ j ∈ q, Dust M e j) → SlabInv M (q.foldl free_slot e) := by
  intro q
  induction q with
  | nil => intro e hinv _ _; exact hinv
  | cons h t ih =>
    intro e hinv hq hd
    rw [List.nodup_cons] at hq
    obtain ⟨d1, d2, d3, d4⟩ := hd h List.mem_cons_self
    have hsz : h < e.accounts.size := by rw [hinv.2.2.2.1]; exact is_used_lt d1
    apply ih (free_slot e h) (free_slot_inv hinv hM d1 d2 (by rw [d3]; decide) d4) hq.2
    intro j hj
    have hne : j ≠ h := fun he => hq.1 (he ▸ hj)
    have hU : (free_slot e h).used = (clear_used e h).used := rfl
    obtain ⟨j1, j2, j3, j4⟩ := hd j (List.mem_cons_of_mem _ hj)
    have ha := acct_free_slot_other e h j hsz hne
    refine ⟨?_, by rw [ha]; exact j2, by rw [ha]; exact j3, by rw [ha]; exact j4⟩
    rw [is_used_congr hU, is_used_clear_used M e h j (is_used_lt d1) hinv.2.2.2.2.1, j1]
    simp [hne]

theorem add_mod_inj {s a b m : Nat} (ha : a < m) (hb : b < m) (h : (s + a) % m = (s + b) % m) :
    a = b := by
  rcases Nat.lt_trichotomy a b with hab | hab | hab
  · have := Nat.sub_mod_eq_zero_of_mod_eq h.symm
    rw [show s + b - (s + a) = b - a by omega, Nat.mod_eq_of_lt (by omega)] at this
    omega
  · exact hab
  · have := Nat.sub_mod_eq_zero_of_mod_eq h
    rw [show s + a - (s + b) = a - b by omega, Nat.mod_eq_of_lt (by omega)] at this
    omega

theorem nodup_map_of_inj_on {f : Nat → Nat} : ∀ {l : List Nat}, l.Nodup →
    (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: t, hl, hf => by
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_of_inj_on hl.2
      (fun a ha b hb => hf a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hm
    exact hl.1 ((hf x List.mem_cons_self y (List.mem_cons_of_mem _ hy) hxy.symm) ▸ hy)

/-- Dust collection keeps the whole slab invariant: it only charges fees (capital to
    insurance), writes off negative PnL of empty accounts and frees slots holding nothing, each
    at most once. Hypotheses: `MAX_ACCOUNTS` is a power of two (the compile-time assertion,
    `colada.rs:41`), so the masked scan never visits a slot twice; `MAX_ACCOUNTS ≤ u16::MAX`
    (see `free_slot_freelist`); `pnl_pos_tot` fits in `u128` (`RiskEngine.WF`). -/
theorem garbage_collect_dust_inv {M : Nat} {e : RiskEngine} (hinv : SlabInv M e)
    (hpow : ∃ k, M = 2 ^ k) (hM : M ≤ U16_MAX) (hP : e.pnl_pos_tot ≤ U128_MAX) :
    SlabInv M (garbage_collect_dust M e).1 := by
  obtain ⟨k, rfl⟩ := hpow
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hn : ((List.range (min ACCOUNTS_PER_CRANK (2 ^ k))).map
      (fun o => (e.gc_cursor + o) &&& ACCOUNT_IDX_MASK (2 ^ k))).Nodup := by
    refine nodup_map_of_inj_on List.nodup_range ?_
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    unfold ACCOUNT_IDX_MASK at hab
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at hab
    exact add_mod_inj (by omega) (by omega) hab
  obtain ⟨g1, g2, g3⟩ := gc_scan_spec hpos _ e [] hinv hP List.nodup_nil (by simp) hn (by simp)
  unfold garbage_collect_dust
  dsimp only
  generalize gc_scan (2 ^ k) e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK (2 ^ k))) e [] = res
    at g1 g2 g3 ⊢
  obtain ⟨e1, q⟩ := res
  exact free_fold_inv hM q _ g1 g2 g3

/-! ## Initial state -/

theorem initial_next_free_getD {M i : Nat} (hM : M ≤ U16_MAX) (hi : i < M) :
    (initial_next_free M).getD i 0 = if i + 1 < M then i + 1 else U16_MAX := by
  unfold initial_next_free
  simp [Array.getD_eq_getD_getElem?, hi]
  split
  · unfold usize_as_u16 wrapU
    unfold Percolator.U16_MAX at hM
    omega
  · rfl

theorem initial_next_free_size (M : Nat) : (initial_next_free M).size = M := by
  simp [initial_next_free]

theorem initial_chain {M : Nat} (hM : M ≤ U16_MAX) : ∀ n i, i + n = M →
    FreeChain (initial_next_free M) (if n = 0 then U16_MAX else i) (List.range' i n) := by
  intro n
  induction n with
  | zero => intro i _; simp only [ite_true, List.range'_zero]; exact .nil
  | succ n ih =>
    intro i hi
    simp only [Nat.succ_ne_zero, ite_false, List.range'_succ]
    refine .cons (by unfold Percolator.U16_MAX at *; omega) ?_
    rw [initial_next_free_getD hM (by omega)]
    have := ih (i + 1) (by omega)
    by_cases hn : n = 0
    · subst hn; simp only [ite_true] at this; rw [if_neg (by omega)]; exact this
    · rw [if_pos (by omega)]; simp only [hn, ite_false] at this; exact this

/-- An empty slab (no used slot, every aggregate zero, empty vault and insurance, the initial
    free list `0 → 1 → … → MAX_ACCOUNTS−1 → u16::MAX`) satisfies the slab invariant. -/
theorem empty_slab_inv {M : Nat} {e : RiskEngine} (hM0 : 0 < M) (hM : M ≤ U16_MAX)
    (hused : ∀ i, is_used M e i = false) (hnf : e.next_free = initial_next_free M)
    (hfh : e.free_head = 0) (hc : e.c_tot = 0) (hp : e.pnl_pos_tot = 0)
    (ho : e.total_open_interest = 0) (hl : e.net_lp_pos = 0) (hla : e.lp_sum_abs = 0)
    (hn : e.num_used_accounts = 0) (hv : e.vault = 0) (hi : e.insurance_fund.balance = 0)
    (hs : e.accounts.size = M) (hus : e.used.size = BITMAP_WORDS M) : SlabInv M e := by
  have hU : usedSlots M e = [] := by simp [usedSlots, hused]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hs, hus, by rw [hnf]; exact initial_next_free_size M,
    by rw [hv]; decide⟩
  · rw [hc]; simp [sum_capital, slotSum, hU]
  · rw [hp]; simp [sum_pos_pnl, slotSum, hU]
  · rw [ho]; simp [sum_abs_pos, slotSum, hU]
  · rw [hl]; simp [sum_lp_pos, slotSumI, hU]
  · rw [hla]; simp [sum_lp_abs, slotSum, hU]
  · intro i h; rw [hU] at h; cases h
  · rw [hn, hU]; rfl
  · unfold Conservation; omega
  · refine ⟨List.range' 0 M, ?_, List.nodup_range', fun i hm => ?_, by simp [hU]⟩
    · have := initial_chain hM M 0 (by omega)
      rw [if_neg (by omega)] at this
      rw [hnf, hfh]; exact this
    · rw [List.mem_range'] at hm
      exact ⟨by omega, hused i⟩

theorem is_used_replicate_zero (M n i : Nat) (e : RiskEngine) (h : e.used = Array.replicate n 0) :
    is_used M e i = false := by
  unfold is_used
  split
  · rfl
  · rw [h]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> simp

/-- A freshly constructed engine satisfies the slab invariant: no account, no money, every
    slot on the free list. Hypothesis `0 < MAX_ACCOUNTS ≤ u16::MAX` (`colada.rs:41`,
    `MAX_ACCOUNTS` is 4, 64 or 4096). -/
theorem new_inv {M : Nat} {params : RiskParams} {e : RiskEngine} (hM0 : 0 < M) (hM : M ≤ U16_MAX)
    (h : RiskEngine.new M params = some e) : SlabInv M e := by
  unfold RiskEngine.new at h
  cases hp : sanitize_params M params with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact empty_slab_inv hM0 hM (fun i => is_used_replicate_zero M _ i _ rfl) rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl (by simp) (by simp)

theorem is_used_of_words_zero {M : Nat} {e : RiskEngine} (h : ∀ k (hk : k < e.used.size), e.used[k] = 0)
    (i : Nat) : is_used M e i = false := by
  unfold is_used
  split
  · rfl
  · simp only [Array.getD_eq_getD_getElem?]
    by_cases hk : i >>> 6 < e.used.size
    · rw [Array.getElem?_eq_getElem hk, h _ hk]; simp
    · rw [Array.getElem?_eq_none (by omega)]; simp

/-- `init_in_place` on zeroed memory yields the empty slab invariant. Hypotheses: the LP
    aggregates `net_lp_pos` and `lp_sum_abs` are zero — Rust does NOT check them; they are part
    of the documented PREREQUISITE "the memory backing `self` MUST be zeroed"
    (`colada.rs:784`); the array lengths are the Rust ones (`RiskEngine.WF`);
    `0 < MAX_ACCOUNTS ≤ u16::MAX`. -/
theorem init_in_place_inv {M : Nat} {e e' : RiskEngine} {params : RiskParams} (hM0 : 0 < M)
    (hM : M ≤ U16_MAX) (hl : e.net_lp_pos = 0) (hla : e.lp_sum_abs = 0)
    (hs : e.accounts.size = M) (hus : e.used.size = BITMAP_WORDS M)
    (h : init_in_place M e params = .ok e') : SlabInv M e' := by
  unfold init_in_place at h
  split at h
  · cases h
  rename_i hz
  split at h
  · cases h
  split at h
  · cases h
  simp only [Except.ok.injEq] at h
  subst h
  simp only [not_or, ne_eq, Decidable.not_not, Bool.not_eq_true, Array.any_eq_false,
    decide_eq_true_eq] at hz
  obtain ⟨hv, hi, -, -, -, -, -, -, ho, hc, hp, hn, -, hfh, hw, -⟩ := hz
  exact empty_slab_inv hM0 hM (is_used_of_words_zero hw) rfl hfh hc hp ho hl hla hn hv hi hs hus

/-! ## The bitmap walk and `recompute_aggregates` -/

theorem pairwise_flatMap_blocks {G : Nat × Nat → List Nat}
    (hG : ∀ w i, (G (w, i)).Pairwise (· < ·))
    (hB : ∀ w i x, x ∈ G (w, i) → i * 64 ≤ x ∧ x < i * 64 + 64) :
    ∀ (l : List Nat) (k : Nat), ((l.zipIdx k).flatMap G).Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro k; simp
  | cons w l ih =>
    intro k
    rw [List.zipIdx_cons, List.flatMap_cons, List.pairwise_append]
    refine ⟨hG w k, ih (k + 1), fun a ha b hb => ?_⟩
    obtain ⟨⟨w', i⟩, hp, hb'⟩ := List.mem_flatMap.1 hb
    have hk := List.le_snd_of_mem_zipIdx hp
    have h1 := hB w k a ha
    have h2 := hB w' i b hb'
    simp only at hk
    omega

theorem eq_of_sorted_of_mem_iff : ∀ {l1 l2 : List Nat}, l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
    (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 List.mem_cons_self) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 List.mem_cons_self) (by simp)
  | a :: t1, b :: t2, p1, p2, h => by
    rw [List.pairwise_cons] at p1 p2
    have hab : a = b := by
      have ha := (h a).1 List.mem_cons_self
      have hb := (h b).2 List.mem_cons_self
      rw [List.mem_cons] at ha hb
      rcases ha with ha | ha
      · exact ha
      rcases hb with hb | hb
      · exact hb.symm
      have := p1.1 b hb; have := p2.1 a ha; omega
    subst hab
    rw [eq_of_sorted_of_mem_iff p1.2 p2.2 (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)]
    · have := (h x).1 (List.mem_cons_of_mem _ hx)
      rw [List.mem_cons] at this
      rcases this with he | he
      · have := p1.1 x hx; omega
      · exact he
    · have := (h x).2 (List.mem_cons_of_mem _ hx)
      rw [List.mem_cons] at this
      rcases this with he | he
      · have := p2.1 x hx; omega
      · exact he

theorem mem_word_bits {w b : Nat} : b ∈ word_bits w ↔ b < 64 ∧ w.testBit b = true := by
  unfold word_bits
  rw [List.mem_filter, List.mem_range, Nat.testBit_mod_two_pow]
  constructor
  · intro ⟨h1, h2⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact ⟨h1, h2.2⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, by simp [h1, h2]⟩

theorem used_indices_sorted (M : Nat) (used : Array Nat) :
    (used_indices M used).Pairwise (· < ·) := by
  unfold used_indices
  apply pairwise_flatMap_blocks
  · intro w i
    apply List.Pairwise.filterMap _ _ (List.pairwise_lt_range.filter _)
    intro a a' haa b hb b' hb'
    split at hb <;> split at hb'
    · simp only [Option.some.injEq] at hb hb'; omega
    all_goals cases hb <;> cases hb'
  · intro w i x hx
    simp only [List.mem_filterMap] at hx
    obtain ⟨b, hb, hx⟩ := hx
    rw [mem_word_bits] at hb
    split at hx
    · simp only [Option.some.injEq] at hx; omega
    · cases hx

theorem mem_used_indices {M : Nat} {e : RiskEngine} {x : Nat} :
    x ∈ used_indices M e.used ↔ is_used M e x = true := by
  rw [is_used_iff]
  unfold used_indices
  rw [List.mem_flatMap]
  constructor
  · intro ⟨⟨w, i⟩, hp, hx⟩
    simp only [List.mem_filterMap] at hx
    obtain ⟨b, hb, hx⟩ := hx
    rw [mem_word_bits] at hb
    split at hx
    · simp only [Option.some.injEq] at hx
      rw [List.mem_zipIdx_iff_getElem?] at hp
      simp only [Array.getElem?_toList] at hp
      have hi : x / 64 = i := by omega
      have hb' : x % 64 = b := by omega
      refine ⟨by omega, ?_⟩
      rw [hi, hb', Array.getD_eq_getD_getElem?, hp]; exact hb.2
    · cases hx
  · intro ⟨hxM, hbit⟩
    have hsz : x / 64 < e.used.size := by
      by_cases h : x / 64 < e.used.size
      · exact h
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hbit; simp at hbit
    refine ⟨⟨e.used[x / 64], x / 64⟩, ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?]; simp [hsz]
    · simp only [List.mem_filterMap]
      refine ⟨x % 64, ?_, ?_⟩
      · rw [mem_word_bits]
        refine ⟨Nat.mod_lt _ (by decide), ?_⟩
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hsz] at hbit; exact hbit
      · rw [if_pos (by omega)]; congr 1; omega

/-- The bitmap walk of `for_each_used` (`colada.rs:857–889`) visits exactly the used slots, each
    once, in increasing order. -/
theorem used_indices_eq (M : Nat) (e : RiskEngine) : used_indices M e.used = usedSlots M e := by
  apply eq_of_sorted_of_mem_iff (used_indices_sorted M e.used)
  · exact List.pairwise_lt_range.filter _
  · intro x; rw [mem_used_indices, mem_usedSlots]

theorem sat_pair_fold (e : RiskEngine) : ∀ (l : List Nat) (c p : Nat),
    c + (l.map fun i => (acct e i).capital).sum ≤ U128_MAX →
    p + (l.map fun i => clamp_pos_i128 (acct e i).pnl).sum ≤ U128_MAX →
    l.foldl (fun (s : Nat × Nat) i => (u128_sat_add s.1 (e.accounts.getD i default).capital,
        if (e.accounts.getD i default).pnl > 0 then
          u128_sat_add s.2 (e.accounts.getD i default).pnl.toNat else s.2)) (c, p) =
      (c + (l.map fun i => (acct e i).capital).sum,
        p + (l.map fun i => clamp_pos_i128 (acct e i).pnl).sum) := by
  intro l
  induction l with
  | nil => intro c p _ _; simp
  | cons i t ih =>
    intro c p hc hp
    simp only [List.map_cons, List.sum_cons] at hc hp
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hc1 : u128_sat_add c (acct e i).capital = c + (acct e i).capital :=
      u128_sat_add_eq (by omega)
    have hp1 : (if (acct e i).pnl > 0 then u128_sat_add p (acct e i).pnl.toNat else p) =
        p + clamp_pos_i128 (acct e i).pnl := by
      unfold clamp_pos_i128
      split
      · rw [u128_sat_add_eq]; unfold clamp_pos_i128 at hp; rw [if_pos (by assumption)] at hp; omega
      · omega
    have := ih (c + (acct e i).capital) (p + clamp_pos_i128 (acct e i).pnl) (by omega) (by omega)
    unfold acct at hc1 hp1 this ⊢
    rw [hc1, hp1, this]
    simp only [Prod.mk.injEq]
    constructor <;> omega

/-- `recompute_aggregates` (`colada.rs:920`), the from-scratch recount of total capital and
    total positive PnL over the bitmap, gives exactly the account-level sums, provided they fit
    in `u128` (otherwise its saturating additions cap them). -/
theorem recompute_aggregates_sums (M : Nat) (e : RiskEngine) (hc : sum_capital M e ≤ U128_MAX)
    (hp : sum_pos_pnl M e ≤ U128_MAX) :
    (recompute_aggregates M e).c_tot = sum_capital M e ∧
    (recompute_aggregates M e).pnl_pos_tot = sum_pos_pnl M e := by
  unfold sum_capital sum_pos_pnl slotSum at *
  dsimp only at hc hp
  unfold recompute_aggregates for_each_used
  rw [used_indices_eq]
  have := sat_pair_fold e (usedSlots M e) 0 0 (by omega) (by omega)
  simp only [Nat.zero_add] at this
  dsimp only
  rw [this]
  exact ⟨rfl, rfl⟩

/-- The O(1) running totals are what a full recount gives: on a state satisfying the
    aggregate invariant, `recompute_aggregates` changes nothing. Hypotheses: `c_tot` and
    `pnl_pos_tot` fit in `u128` (they are `u128` fields, `RiskEngine.WF`). -/
theorem recompute_aggregates_noop {M : Nat} {e : RiskEngine} (ha : AggregatesExact M e)
    (hc : e.c_tot ≤ U128_MAX) (hp : e.pnl_pos_tot ≤ U128_MAX) : recompute_aggregates M e = e := by
  obtain ⟨h1, h2⟩ := recompute_aggregates_sums M e (ha.1 ▸ hc) (ha.2.1 ▸ hp)
  have : recompute_aggregates M e =
      { e with c_tot := (recompute_aggregates M e).c_tot, pnl_pos_tot := (recompute_aggregates M e).pnl_pos_tot } := by
    unfold recompute_aggregates; rfl
  rw [this, h1, h2, ← ha.1, ← ha.2.1]

theorem foldl_succ_eq (e : RiskEngine) : ∀ (l : List Nat) (n : Nat),
    l.foldl (fun c i => (fun (_ : Nat) (_ : Account) (c : Nat) => c + 1) i (e.accounts.getD i default) c) n =
      n + l.length := by
  intro l
  induction l with
  | nil => intro n; rfl
  | cons i t ih => intro n; simp only [List.foldl_cons, List.length_cons]; rw [ih]; omega

/-- `count_used` (`colada.rs:1018`) counts exactly the used slots, so on a state with exact
    aggregates it equals the O(1) counter `num_used_accounts` (Kani `inv_structural` S1). -/
theorem count_used_eq {M : Nat} {e : RiskEngine} (ha : AggregatesExact M e) :
    count_used M e = e.num_used_accounts := by
  unfold count_used for_each_used
  rw [used_indices_eq, foldl_succ_eq e, ha.2.2.2.2.2.2]
  omega

/-! ## Remaining small operations -/

/-- Test-only credit top-up: it changes only the account's fee credits, so the books
    (capital, profit, positions, vault, insurance) stay consistent. -/
theorem add_fee_credits_inv {M : Nat} {e e' : RiskEngine} {idx amount : Nat}
    (hinv : SlabInv M e) (h : add_fee_credits M e idx amount = .ok e') : SlabInv M e' := by
  unfold add_fee_credits at h
  split at h
  · cases h
  have hu : is_used M e idx = true := by simp_all
  simp only [Except.ok.injEq] at h; rw [← h]
  exact setAcct_inert_inv hinv hu rfl rfl rfl rfl

/-- Changing the admin risk-reduction threshold moves no money and no account. -/
theorem set_risk_reduction_threshold_inv {M : Nat} {e : RiskEngine} {t : Nat} (hinv : SlabInv M e) :
    SlabInv M (set_risk_reduction_threshold e t) := hinv

/-- Advancing the clock moves no money and no account. -/
theorem set_current_slot_monotonic_inv {M : Nat} {e e' : RiskEngine} {now : Nat}
    (hinv : SlabInv M e) (h : set_current_slot_monotonic e now = .ok e') : SlabInv M e' := by
  unfold set_current_slot_monotonic at h
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h; rw [← h]; exact hinv

theorem StResult.bind_inv {M : Nat} {α β : Type} {r : StResult α} {f : RiskEngine → α → StResult β}
    (hr : SlabInv M r.1) (hf : ∀ e a, SlabInv M e → SlabInv M (f e a).1) : SlabInv M (r.bind f).1 := by
  unfold StResult.bind
  split
  · exact hf _ _ hr
  · exact hr

theorem ofResult_best_effort_inv {M : Nat} {e : RiskEngine} {idx now : Nat} (hinv : SlabInv M e) :
    SlabInv M (StResult.ofResult e (settle_maintenance_fee_best_effort_for_crank M e idx now)).1 := by
  unfold StResult.ofResult
  split
  · rename_i hr; exact settle_maintenance_fee_best_effort_inv hinv hr
  · exact hinv

/-- The force-realize touch keeps the books consistent, even when it stops on an error,
    provided the funding and mark-to-market steps (outside this range: `touch_account`,
    `settle_mark_to_oracle`) do; its own fee step is proven here. -/
theorem touch_account_for_force_realize_inv {M : Nat}
    {touch_account : RiskEngine → Nat → StResult Unit}
    {settle_mark_to_oracle : RiskEngine → Nat → Nat → StResult Unit}
    (hT : ∀ e i, SlabInv M e → SlabInv M (touch_account e i).1)
    (hS : ∀ e i p, SlabInv M e → SlabInv M (settle_mark_to_oracle e i p).1)
    {e : RiskEngine} {idx now oracle : Nat} (hinv : SlabInv M e) :
    SlabInv M (touch_account_for_force_realize M touch_account settle_mark_to_oracle e idx now oracle).1 := by
  unfold touch_account_for_force_realize
  refine StResult.bind_inv (hT e idx hinv) fun e1 _ h1 => ?_
  refine StResult.bind_inv (hS e1 idx oracle h1) fun e2 _ h2 => ?_
  exact StResult.bind_inv (ofResult_best_effort_inv h2) fun _ _ h3 => h3

/-- The liquidation touch keeps the books consistent, even when it stops on an error,
    provided the funding, mark-to-market and warmup-slope steps (outside this range) do. -/
theorem touch_account_for_liquidation_inv {M : Nat}
    {touch_account : RiskEngine → Nat → StResult Unit}
    {settle_mark : RiskEngine → Nat → Nat → StResult Unit}
    {update_warmup_slope : RiskEngine → Nat → StResult Unit}
    (hT : ∀ e i, SlabInv M e → SlabInv M (touch_account e i).1)
    (hS : ∀ e i p, SlabInv M e → SlabInv M (settle_mark e i p).1)
    (hW : ∀ e i, SlabInv M e → SlabInv M (update_warmup_slope e i).1)
    {e : RiskEngine} {idx now oracle : Nat} (hinv : SlabInv M e) :
    SlabInv M (touch_account_for_liquidation M touch_account settle_mark update_warmup_slope
      e idx now oracle).1 := by
  unfold touch_account_for_liquidation
  refine StResult.bind_inv (hT e idx hinv) fun e1 _ h1 => ?_
  refine StResult.bind_inv (hS e1 idx oracle h1) fun e2 _ h2 => ?_
  refine StResult.bind_inv ?_ fun e3 _ h3 => ?_
  · split
    · exact hW e2 idx h2
    · exact h2
  · exact StResult.bind_inv (ofResult_best_effort_inv h3) fun _ _ h4 => h4

/-- The crank's warmup wrapper keeps the books consistent whenever the warmup settlement
    (outside this range) does, including the state it leaves on a swallowed error. -/
theorem settle_warmup_to_capital_for_crank_inv {M : Nat}
    {settle_warmup_to_capital : RiskEngine → Nat → StResult Unit}
    (hW : ∀ e i, SlabInv M e → SlabInv M (settle_warmup_to_capital e i).1)
    {e : RiskEngine} {idx : Nat} (hinv : SlabInv M e) :
    SlabInv M (settle_warmup_to_capital_for_crank settle_warmup_to_capital e idx) :=
  hW e idx hinv

/-! ## Width invariant (`RiskEngine.WF`) -/

theorem WF_set_vault {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 128 v) :
    RiskEngine.WF M { e with vault := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨hv, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_insurance_fund {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InsuranceFund.WF v) :
    RiskEngine.WF M { e with insurance_fund := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, hv, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_params {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : RiskParams.WF v) :
    RiskEngine.WF M { e with params := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, hv, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_current_slot {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 64 v) :
    RiskEngine.WF M { e with current_slot := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, hv, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_funding_index_qpb_e6 {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InI 128 v) :
    RiskEngine.WF M { e with funding_index_qpb_e6 := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, hv, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_last_funding_slot {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 64 v) :
    RiskEngine.WF M { e with last_funding_slot := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, hv, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_funding_rate_bps_per_slot_last {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InI 64 v) :
    RiskEngine.WF M { e with funding_rate_bps_per_slot_last := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, hv, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_last_crank_slot {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 64 v) :
    RiskEngine.WF M { e with last_crank_slot := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hv, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_max_crank_staleness_slots {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 64 v) :
    RiskEngine.WF M { e with max_crank_staleness_slots := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hv, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_total_open_interest {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 128 v) :
    RiskEngine.WF M { e with total_open_interest := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hv, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_c_tot {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 128 v) :
    RiskEngine.WF M { e with c_tot := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hv, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_pnl_pos_tot {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 128 v) :
    RiskEngine.WF M { e with pnl_pos_tot := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hv, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_liq_cursor {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 16 v) :
    RiskEngine.WF M { e with liq_cursor := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hv, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_gc_cursor {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 16 v) :
    RiskEngine.WF M { e with gc_cursor := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hv, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_last_full_sweep_start_slot {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 64 v) :
    RiskEngine.WF M { e with last_full_sweep_start_slot := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hv, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_last_full_sweep_completed_slot {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 64 v) :
    RiskEngine.WF M { e with last_full_sweep_completed_slot := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hv, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_crank_cursor {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 16 v) :
    RiskEngine.WF M { e with crank_cursor := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, hv, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_sweep_start_idx {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 16 v) :
    RiskEngine.WF M { e with sweep_start_idx := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hv, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_lifetime_liquidations {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 64 v) :
    RiskEngine.WF M { e with lifetime_liquidations := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hv, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_lifetime_force_realize_closes {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 64 v) :
    RiskEngine.WF M { e with lifetime_force_realize_closes := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, hv, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_net_lp_pos {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InI 128 v) :
    RiskEngine.WF M { e with net_lp_pos := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hv, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_lp_sum_abs {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 128 v) :
    RiskEngine.WF M { e with lp_sum_abs := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, hv, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_lp_max_abs {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 128 v) :
    RiskEngine.WF M { e with lp_max_abs := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, hv, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_lp_max_abs_sweep {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 128 v) :
    RiskEngine.WF M { e with lp_max_abs_sweep := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, hv, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_num_used_accounts {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 16 v) :
    RiskEngine.WF M { e with num_used_accounts := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, hv, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_next_account_id {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 64 v) :
    RiskEngine.WF M { e with next_account_id := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, hv, h29, h30, h31, h32, h33⟩

theorem WF_set_free_head {M : Nat} {e : RiskEngine} {v : _} (h : RiskEngine.WF M e) (hv : InU 16 v) :
    RiskEngine.WF M { e with free_head := v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, hv, h30, h31, h32, h33⟩

theorem Account.WF_set_account_id {a : Account} {v : _} (h : a.WF) (hv : InU 64 v) :
    ({ a with account_id := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨hv, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem Account.WF_set_capital {a : Account} {v : _} (h : a.WF) (hv : InU 128 v) :
    ({ a with capital := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, hv, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem Account.WF_set_kind {a : Account} {v : _} (h : a.WF) (hv : InU 8 v) :
    ({ a with kind := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, hv, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem Account.WF_set_pnl {a : Account} {v : _} (h : a.WF) (hv : InI 128 v) :
    ({ a with pnl := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, hv, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem Account.WF_set_reserved_pnl {a : Account} {v : _} (h : a.WF) (hv : InU 64 v) :
    ({ a with reserved_pnl := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, hv, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem Account.WF_set_warmup_started_at_slot {a : Account} {v : _} (h : a.WF) (hv : InU 64 v) :
    ({ a with warmup_started_at_slot := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, hv, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem Account.WF_set_warmup_slope_per_step {a : Account} {v : _} (h : a.WF) (hv : InU 128 v) :
    ({ a with warmup_slope_per_step := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, hv, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem Account.WF_set_position_size {a : Account} {v : _} (h : a.WF) (hv : InI 128 v) :
    ({ a with position_size := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hv, h9, h10, h11, h12, h13, h14, h15⟩

theorem Account.WF_set_entry_price {a : Account} {v : _} (h : a.WF) (hv : InU 64 v) :
    ({ a with entry_price := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hv, h10, h11, h12, h13, h14, h15⟩

theorem Account.WF_set_funding_index {a : Account} {v : _} (h : a.WF) (hv : InI 128 v) :
    ({ a with funding_index := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hv, h11, h12, h13, h14, h15⟩

theorem Account.WF_set_matcher_program {a : Account} {v : _} (h : a.WF) (hv : Bytes32.WF v) :
    ({ a with matcher_program := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hv, h12, h13, h14, h15⟩

theorem Account.WF_set_matcher_context {a : Account} {v : _} (h : a.WF) (hv : Bytes32.WF v) :
    ({ a with matcher_context := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hv, h13, h14, h15⟩

theorem Account.WF_set_owner {a : Account} {v : _} (h : a.WF) (hv : Bytes32.WF v) :
    ({ a with owner := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hv, h14, h15⟩

theorem Account.WF_set_fee_credits {a : Account} {v : _} (h : a.WF) (hv : InI 128 v) :
    ({ a with fee_credits := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hv, h15⟩

theorem Account.WF_set_last_fee_slot {a : Account} {v : _} (h : a.WF) (hv : InU 64 v) :
    ({ a with last_fee_slot := v } : Account).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hv⟩

theorem empty_account_WF : empty_account.WF := by
  unfold empty_account Account.WF Bytes32.WF ZERO32 InU InI
  simp [AccountKind.as_u8]

theorem acct_WF {M : Nat} {e : RiskEngine} (h : RiskEngine.WF M e) (idx : Nat) : (acct e idx).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  unfold acct
  rw [Array.getD_eq_getD_getElem?]
  by_cases hi : idx < e.accounts.size
  · rw [Array.getElem?_eq_getElem hi]; exact h33 _ (Array.getElem_mem hi)
  · rw [Array.getElem?_eq_none (by omega)]; exact empty_account_WF

theorem WF_setAcct {M : Nat} {e : RiskEngine} {idx : Nat} {a : Account} (h : RiskEngine.WF M e)
    (ha : a.WF) : RiskEngine.WF M (setAcct e idx a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, by show (e.accounts.setIfInBounds idx a).size = M; rw [Array.size_setIfInBounds]; exact h32, fun x hx => (Array.mem_or_eq_of_mem_setIfInBounds hx).elim (h33 x) (fun he => he ▸ ha)⟩

theorem word_or_bit_lt {w b : Nat} (hw : w < 2 ^ 64) : w ||| u64_bit b < 2 ^ 64 :=
  Nat.or_lt_two_pow hw (Nat.mod_lt _ (Nat.two_pow_pos 64))

theorem used_word_lt {e : RiskEngine} (h26 : ∀ w ∈ e.used, InU 64 w) (k : Nat) :
    e.used.getD k 0 < 2 ^ 64 := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hk : k < e.used.size
  · rw [Array.getElem?_eq_getElem hk]; exact h26 _ (Array.getElem_mem hk)
  · rw [Array.getElem?_eq_none (by omega)]; decide

theorem WF_set_used {M : Nat} {e : RiskEngine} {idx : Nat} (h : RiskEngine.WF M e) :
    RiskEngine.WF M (set_used e idx) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, by show (e.used.setIfInBounds _ _).size = _; rw [Array.size_setIfInBounds]; exact h25, fun x hx => (Array.mem_or_eq_of_mem_setIfInBounds hx).elim (h26 x) (fun he => he ▸ word_or_bit_lt (used_word_lt h26 _)), h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_clear_used {M : Nat} {e : RiskEngine} {idx : Nat} (h : RiskEngine.WF M e) :
    RiskEngine.WF M (clear_used e idx) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, by show (e.used.setIfInBounds _ _).size = _; rw [Array.size_setIfInBounds]; exact h25, fun x hx => (Array.mem_or_eq_of_mem_setIfInBounds hx).elim (h26 x) (fun he => he ▸ Nat.lt_of_le_of_lt Nat.and_le_left (used_word_lt h26 _)), h27, h28, h29, h30, h31, h32, h33⟩

theorem WF_set_next_free {M : Nat} {e : RiskEngine} {idx v : Nat} (h : RiskEngine.WF M e) (hv : InU 16 v) :
    RiskEngine.WF M { e with next_free := e.next_free.setIfInBounds idx v } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, by show (e.next_free.setIfInBounds idx v).size = M; rw [Array.size_setIfInBounds]; exact h30, fun x hx => (Array.mem_or_eq_of_mem_setIfInBounds hx).elim (h31 x) (fun he => he ▸ hv), h32, h33⟩

theorem InU128_sat_add (a b : Nat) : InU 128 (u128_sat_add a b) := by
  unfold InU u128_sat_add satU; split <;> (try split) <;> omega
theorem InU128_sat_sub (a b : Nat) : InU 128 (u128_sat_sub a b) := by
  unfold InU u128_sat_sub satU; split <;> (try split) <;> omega
theorem InU64_sat_add (a b : Nat) : InU 64 (u64_sat_add a b) := by
  unfold InU u64_sat_add satU; split <;> (try split) <;> omega
theorem InU16_sat_add (a b : Nat) : InU 16 (u16_sat_add a b) := by
  unfold InU u16_sat_add satU; split <;> (try split) <;> omega
theorem InU16_sat_sub (a b : Nat) : InU 16 (u16_sat_sub a b) := by
  unfold InU u16_sat_sub satU; split <;> (try split) <;> omega
theorem InI128_satI (x : Int) : InI 128 (satI 128 x) := by
  unfold InI satI; split <;> (try split) <;> omega
theorem InU16_usize_as_u16 (x : Nat) : InU 16 (usize_as_u16 x) := by
  unfold InU usize_as_u16 wrapU; omega

theorem WF_setAcct_self {M : Nat} {e : RiskEngine} {idx : Nat} (h : RiskEngine.WF M e)
    (f : Account → Account) (hf : ∀ a : Account, a.WF → (f a).WF) :
    RiskEngine.WF M (setAcct e idx (f (acct e idx))) :=
  WF_setAcct h (hf _ (acct_WF h idx))

/-- Writing an account's PnL keeps every field within its Rust width. Hypothesis: the new
    PnL is an `i128` (the argument type, `colada.rs:894`). -/
theorem set_pnl_WF {M : Nat} {e : RiskEngine} {idx : Nat} {new : Int} (h : RiskEngine.WF M e)
    (hn : InI 128 new) : RiskEngine.WF M (set_pnl e idx new) := by
  unfold set_pnl
  exact WF_setAcct_self (WF_set_pnl_pos_tot h (InU128_sat_sub _ _)) (fun a => { a with pnl := new })
    (fun _ ha => Account.WF_set_pnl ha hn)

/-- Writing an account's capital keeps every field within its Rust width. Hypothesis: the new
    capital is a `u128` (the argument type, `colada.rs:909`). -/
theorem set_capital_WF {M : Nat} {e : RiskEngine} {idx new : Nat} (h : RiskEngine.WF M e)
    (hn : InU 128 new) : RiskEngine.WF M (set_capital e idx new) := by
  unfold set_capital
  dsimp only
  refine WF_setAcct_self (WF_set_c_tot h ?_) (fun a => { a with capital := new })
    (fun _ ha => Account.WF_set_capital ha hn)
  split
  · exact InU128_sat_add _ _
  · exact InU128_sat_sub _ _

/-- Charging the maintenance fee keeps every field within its Rust width. Hypothesis: `now` is
    a `u64` (the slot argument). -/
theorem charge_maintenance_fee_WF {M : Nat} {e : RiskEngine} {idx now dt : Nat}
    (h : RiskEngine.WF M e) (hnow : InU 64 now) :
    RiskEngine.WF M (charge_maintenance_fee e idx now dt).1 := by
  have W1 := WF_setAcct_self (idx := idx) h (fun a => { a with last_fee_slot := now })
    (fun _ ha => Account.WF_set_last_fee_slot ha hnow)
  have W2 := WF_setAcct_self (idx := idx) W1
    (fun a => { a with fee_credits := i128_sat_sub a.fee_credits (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) })
    (fun _ ha => Account.WF_set_fee_credits ha (InI128_satI _))
  unfold charge_maintenance_fee
  dsimp only
  split
  · refine WF_setAcct_self (WF_set_insurance_fund (set_capital_WF W2 (InU128_sat_sub _ _))
      ⟨InU128_sat_add _ _, InU128_sat_add _ _⟩) (fun a => { a with fee_credits := _ })
      (fun _ ha => Account.WF_set_fee_credits ha (InI128_satI _))
  · exact W2

/-- The crank's best-effort fee charge keeps every field within its Rust width. Hypothesis:
    `now` is a `u64` (the slot argument). -/
theorem settle_best_effort_WF {M : Nat} {e e' : RiskEngine} {idx now paid : Nat}
    (h : RiskEngine.WF M e) (hnow : InU 64 now)
    (hr : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', paid)) :
    RiskEngine.WF M e' := by
  unfold settle_maintenance_fee_best_effort_for_crank at hr
  split at hr
  · cases hr
  dsimp only at hr
  split at hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; rw [← hr.1]; exact h
  · simp only [Except.ok.injEq] at hr
    have he : e' = (charge_maintenance_fee e idx now (u64_sat_sub now (acct e idx).last_fee_slot)).1 := by
      rw [hr]
    rw [he]; exact charge_maintenance_fee_WF h hnow

/-- `settle_maintenance_fee` keeps every field within its Rust width whenever it succeeds.
    Hypothesis: `now` is a `u64` (the slot argument). -/
theorem settle_maintenance_fee_WF {M : Nat} {is_above_mm : RiskEngine → Account → Nat → Bool}
    {e e' : RiskEngine} {idx now oracle paid : Nat} (h : RiskEngine.WF M e) (hnow : InU 64 now)
    (hr : settle_maintenance_fee M is_above_mm e idx now oracle = .ok (e', paid)) :
    RiskEngine.WF M e' := by
  unfold settle_maintenance_fee at hr
  split at hr
  · cases hr
  dsimp only at hr
  split at hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; rw [← hr.1]; exact h
  · split at hr
    · cases hr
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; rw [← hr.1]
      exact charge_maintenance_fee_WF h hnow

/-- Paying fee debt from capital keeps every field within its Rust width. -/
theorem pay_fee_debt_from_capital_WF {M : Nat} {e : RiskEngine} {idx : Nat} (h : RiskEngine.WF M e) :
    RiskEngine.WF M (pay_fee_debt_from_capital e idx) := by
  unfold pay_fee_debt_from_capital
  split
  · dsimp only
    split
    · exact WF_setAcct_self (WF_set_insurance_fund (set_capital_WF h (InU128_sat_sub _ _))
        ⟨InU128_sat_add _ _, InU128_sat_add _ _⟩) (fun a => { a with fee_credits := _ })
        (fun _ ha => Account.WF_set_fee_credits ha (InI128_satI _))
    · exact h
  · exact h

/-- Installing an owner keeps every field within its Rust width. Hypothesis: `owner` is a
    32-byte key (the `[u8; 32]` argument). -/
theorem set_owner_WF {M : Nat} {e e' : RiskEngine} {idx : Nat} {caller owner : Bytes32}
    (h : RiskEngine.WF M e) (hown : owner.WF) (hr : set_owner M e idx caller owner = .ok e') :
    RiskEngine.WF M e' := by
  unfold set_owner at hr
  split at hr; · cases hr
  split at hr; · cases hr
  dsimp only at hr
  by_cases hauth : (if (acct e idx).owner = ZERO32 then caller = owner else caller = (acct e idx).owner)
  · rw [if_neg (fun hn => hn hauth)] at hr
    simp only [Except.ok.injEq] at hr; rw [← hr]
    exact WF_setAcct_self h (fun a => { a with owner := owner }) (fun _ ha => Account.WF_set_owner ha hown)
  · rw [if_pos hauth] at hr; cases hr

/-- Reserving PnL keeps every field within its Rust width. Hypothesis: the reserve is a `u64`
    (the argument type, `colada.rs:1407`). -/
theorem set_reserved_pnl_WF {M : Nat} {e e' : RiskEngine} {idx r : Nat} (h : RiskEngine.WF M e)
    (hrv : InU 64 r) (hr : set_reserved_pnl M e idx r = .ok e') : RiskEngine.WF M e' := by
  unfold set_reserved_pnl at hr
  split at hr; · cases hr
  split at hr; · cases hr
  simp only [Except.ok.injEq] at hr; rw [← hr]
  exact WF_setAcct_self h (fun a => { a with reserved_pnl := r })
    (fun _ ha => Account.WF_set_reserved_pnl ha hrv)

/-- Test-only credit top-up keeps every field within its Rust width. -/
theorem add_fee_credits_WF {M : Nat} {e e' : RiskEngine} {idx amount : Nat} (h : RiskEngine.WF M e)
    (hr : add_fee_credits M e idx amount = .ok e') : RiskEngine.WF M e' := by
  unfold add_fee_credits at hr
  split at hr; · cases hr
  simp only [Except.ok.injEq] at hr; rw [← hr]
  exact WF_setAcct_self h (fun a => { a with fee_credits := _ })
    (fun _ ha => Account.WF_set_fee_credits ha (InI128_satI _))

/-- Advancing the clock keeps every field within its Rust width. Hypothesis: `now` is a `u64`. -/
theorem set_current_slot_monotonic_WF {M : Nat} {e e' : RiskEngine} {now : Nat}
    (h : RiskEngine.WF M e) (hnow : InU 64 now) (hr : set_current_slot_monotonic e now = .ok e') :
    RiskEngine.WF M e' := by
  unfold set_current_slot_monotonic at hr
  split at hr
  · cases hr
  · simp only [Except.ok.injEq] at hr; rw [← hr]; exact WF_set_current_slot h hnow

theorem chk_some_InI {a : Nat} {b x : Int}
    (h : (i128_try_from_u128 a).bind (i128_checked_add b) = some x) : InI 128 x := by
  unfold i128_try_from_u128 at h
  split at h
  · simp only [Option.bind_some, i128_checked_add, chkI] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; unfold InI; assumption
    · cases h
  · cases h

/-- A fee-credit deposit keeps every field within its Rust width. Hypothesis: `now` is a `u64`. -/
theorem deposit_fee_credits_WF {M : Nat} {e e' : RiskEngine} {idx amount now : Nat}
    (h : RiskEngine.WF M e) (hnow : InU 64 now) (hr : deposit_fee_credits M e idx amount now = .ok e') :
    RiskEngine.WF M e' := by
  unfold deposit_fee_credits at hr
  by_cases hc0 : idx ≥ M ∨ !is_used M e idx
  · rw [if_pos hc0] at hr; exact absurd hr (by simp)
  rw [if_neg hc0] at hr
  cases hopt : (i128_try_from_u128 amount).bind (i128_checked_add (acct e idx).fee_credits) with
  | none => rw [hopt] at hr; exact absurd hr (by simp)
  | some nc =>
    rw [hopt] at hr
    have hnc := chk_some_InI hopt
    cases hci : check_inflow e amount amount 0 0 with
    | error err => rw [hci] at hr; exact absurd hr (by simp)
    | ok u =>
      rw [hci] at hr
      cases hslot : set_current_slot_monotonic e now with
      | error err => rw [hslot] at hr; exact absurd hr (by simp)
      | ok e1 =>
        rw [hslot] at hr
        have W1 := set_current_slot_monotonic_WF h hnow hslot
        have he1 : e1 = { e with current_slot := now } := by
          unfold set_current_slot_monotonic at hslot
          by_cases hn : now < e.current_slot
          · rw [if_pos hn] at hslot; exact absurd hslot (by simp)
          · rw [if_neg hn] at hslot; simp only [Except.ok.injEq] at hslot; exact hslot.symm
        subst he1
        simp only [Except.ok.injEq] at hr; rw [← hr]
        exact WF_setAcct_self (WF_set_insurance_fund (WF_set_vault W1 (InU128_sat_add _ _))
          ⟨InU128_sat_add _ _, InU128_sat_add _ _⟩) (fun a => { a with fee_credits := nc })
          (fun _ ha => Account.WF_set_fee_credits ha hnc)

theorem WF_free_head {M : Nat} {e : RiskEngine} (h : RiskEngine.WF M e) : InU 16 e.free_head := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h29, -, -, -, -⟩ := h; exact h29

/-- Freeing a slot keeps every field within its Rust width. Hypothesis: the slot index is a
    `u16` (the argument type, `colada.rs:1546`). -/
theorem free_slot_WF {M : Nat} {e : RiskEngine} {idx : Nat} (h : RiskEngine.WF M e) (hidx : InU 16 idx) :
    RiskEngine.WF M (free_slot e idx) := by
  simp only [free_slot]
  generalize hE1 : clear_used (setAcct e idx empty_account) idx = E1
  have W1 : RiskEngine.WF M E1 := hE1 ▸ WF_clear_used (WF_setAcct h empty_account_WF)
  have hfh : InU 16 E1.free_head := by rw [← hE1]; have := WF_free_head h; exact this
  exact WF_set_num_used_accounts (WF_set_free_head (WF_set_next_free W1 hfh) hidx) (InU16_sat_sub _ _)

theorem WF_current_slot {M : Nat} {e : RiskEngine} (h : RiskEngine.WF M e) : InU 64 e.current_slot := by
  obtain ⟨-, -, -, h4, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := h; exact h4
theorem WF_funding_index {M : Nat} {e : RiskEngine} (h : RiskEngine.WF M e) :
    InI 128 e.funding_index_qpb_e6 := by
  obtain ⟨-, -, -, -, h5, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := h; exact h5
theorem WF_next_account_id {M : Nat} {e : RiskEngine} (h : RiskEngine.WF M e) :
    InU 64 e.next_account_id := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h28, -, -, -, -, -⟩ := h; exact h28
theorem WF_next_free_getD {M : Nat} {e : RiskEngine} (h : RiskEngine.WF M e) (k : Nat) :
    InU 16 (e.next_free.getD k 0) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h31, -, -⟩ := h
  rw [Array.getD_eq_getD_getElem?]
  by_cases hk : k < e.next_free.size
  · rw [Array.getElem?_eq_getElem hk]; exact h31 _ (Array.getElem_mem hk)
  · rw [Array.getElem?_eq_none (by omega)]; unfold InU; decide

/-- Allocating a slot keeps every field within its Rust width. -/
theorem alloc_slot_WF {M : Nat} {e e' : RiskEngine} {idx : Nat} (h : RiskEngine.WF M e)
    (hr : alloc_slot e = .ok (e', idx)) : RiskEngine.WF M e' := by
  unfold alloc_slot at hr
  split at hr
  · cases hr
  simp only [Except.ok.injEq, Prod.mk.injEq] at hr
  rw [← hr.1]
  exact WF_set_num_used_accounts (WF_set_used (WF_set_free_head h (WF_next_free_getD h _)))
    (InU16_sat_add _ _)

theorem InI128_zero : InI 128 0 := by unfold InI; decide
theorem InI64_zero : InI 64 0 := by unfold InI; decide
theorem InU16_zero : InU 16 0 := by unfold InU; decide
theorem InU64_zero : InU 64 0 := by unfold InU; decide
theorem InU128_zero : InU 128 0 := by unfold InU; decide

theorem as_u8_InU (k : AccountKind) : InU 8 k.as_u8 := by
  cases k <;> (unfold InU AccountKind.as_u8; decide)

theorem ZERO32_WF : ZERO32.WF := by
  unfold Bytes32.WF ZERO32; simp

/-- Opening an account keeps every field within its Rust width. Hypotheses: the matcher keys
    are 32-byte keys (the `[u8; 32]` arguments of `add_lp`; `add_user` passes zeros). -/
theorem add_account_WF {M : Nat} {e e' : RiskEngine} {kind : AccountKind} {prog ctx : Bytes32}
    {fee idx : Nat} (h : RiskEngine.WF M e) (hp : prog.WF) (hc : ctx.WF)
    (hr : add_account e kind prog ctx fee = .ok (e', idx)) : RiskEngine.WF M e' := by
  simp only [add_account] at hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  rename_i e2 i2 halloc
  have W1 := WF_set_insurance_fund
    (v := ({ balance := u128_sat_add e.insurance_fund.balance e.params.new_account_fee, fee_revenue := u128_sat_add e.insurance_fund.fee_revenue e.params.new_account_fee } : InsuranceFund))
    (WF_set_vault h (InU128_sat_add e.vault fee)) ⟨InU128_sat_add _ _, InU128_sat_add _ _⟩
  have W2 := alloc_slot_WF W1 halloc
  have W3 := WF_set_next_account_id W2 (InU64_sat_add e2.next_account_id 1)
  have ha : Account.WF
      { kind := kind.as_u8, account_id := e2.next_account_id, capital := u128_sat_sub fee e.params.new_account_fee,
        pnl := 0, reserved_pnl := 0, warmup_started_at_slot := e2.current_slot, warmup_slope_per_step := 0,
        position_size := 0, entry_price := 0, funding_index := e2.funding_index_qpb_e6,
        matcher_program := prog, matcher_context := ctx, owner := ZERO32, fee_credits := 0,
        last_fee_slot := e2.current_slot } :=
    ⟨WF_next_account_id W2, InU128_sat_sub _ _, as_u8_InU kind, InI128_zero,
     InU64_zero, WF_current_slot W2, InU128_zero, InI128_zero,
     InU64_zero, WF_funding_index W2, hp, hc, ZERO32_WF, InI128_zero,
     WF_current_slot W2⟩
  have W4 := WF_setAcct (idx := i2) W3 ha
  simp only [Except.ok.injEq, Prod.mk.injEq] at hr
  rw [← hr.1]
  split
  · exact WF_set_c_tot W4 (InU128_sat_add _ _)
  · exact W4

theorem gc_snap_WF {M : Nat} {e : RiskEngine} {idx : Nat} (h : RiskEngine.WF M e) :
    RiskEngine.WF M (gc_snap_and_writeoff e idx) := by
  unfold gc_snap_and_writeoff
  dsimp only
  obtain ⟨e2, he2, W2⟩ : ∃ e2,
      (if (acct e idx).funding_index ≠ e.funding_index_qpb_e6 then
        setAcct e idx { acct e idx with funding_index := e.funding_index_qpb_e6 } else e) = e2 ∧
      RiskEngine.WF M e2 := by
    split
    · exact ⟨_, rfl, WF_setAcct_self h (fun a => { a with funding_index := e.funding_index_qpb_e6 })
        (fun _ ha => Account.WF_set_funding_index ha (WF_funding_index h))⟩
    · exact ⟨_, rfl, h⟩
  rw [he2]
  split
  · exact set_pnl_WF W2 InI128_zero
  · exact W2

theorem gc_visit_WF {M : Nat} {e : RiskEngine} {idx : Nat} (h : RiskEngine.WF M e) :
    RiskEngine.WF M (gc_visit M e idx).1 := by
  unfold gc_visit
  dsimp only
  split
  · exact h
  split
  · exact h
  generalize hE1 : swallowState (settle_maintenance_fee_best_effort_for_crank M e idx e.current_slot) e = e1
  have W1 : RiskEngine.WF M e1 := by
    rw [← hE1]; unfold swallowState
    split
    · rename_i hr; exact settle_best_effort_WF h (WF_current_slot h) hr
    · exact h
  split
  · exact W1
  · exact gc_snap_WF W1

theorem gc_scan_WF {M start : Nat} (hM : 0 < M) : ∀ (offs : List Nat) (e : RiskEngine) (q : List Nat),
    RiskEngine.WF M e → (∀ j ∈ q, j < M) →
    RiskEngine.WF M (gc_scan M start offs e q).1 ∧ ∀ j ∈ (gc_scan M start offs e q).2, j < M := by
  intro offs
  induction offs with
  | nil => intro e q h hq; exact ⟨h, hq⟩
  | cons o rest ih =>
    intro e q h hq
    simp only [gc_scan]
    split
    · exact ⟨h, hq⟩
    have hidx : (start + o) &&& ACCOUNT_IDX_MASK M < M :=
      Nat.lt_of_le_of_lt Nat.and_le_right (by unfold ACCOUNT_IDX_MASK; omega)
    have W1 := gc_visit_WF (idx := (start + o) &&& ACCOUNT_IDX_MASK M) h
    generalize gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v at W1
    obtain ⟨e1, b⟩ := v
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih e1 q W1 hq
    · simp only [↓reduceIte]
      refine ih e1 _ W1 fun j hj => ?_
      rw [List.mem_append, List.mem_singleton] at hj
      rcases hj with hj | hj
      · exact hq j hj
      · rw [hj]; exact hidx

theorem free_fold_WF {M : Nat} : ∀ (q : List Nat) (e : RiskEngine), RiskEngine.WF M e →
    (∀ j ∈ q, InU 16 j) → RiskEngine.WF M (q.foldl free_slot e) := by
  intro q
  induction q with
  | nil => intro e h _; exact h
  | cons i t ih =>
    intro e h hq
    exact ih _ (free_slot_WF h (hq i List.mem_cons_self)) (fun j hj => hq j (List.mem_cons_of_mem _ hj))

/-- Dust collection keeps every field within its Rust width. Hypothesis:
    `0 < MAX_ACCOUNTS ≤ u16::MAX` (`colada.rs:28–41`). -/
theorem garbage_collect_dust_WF {M : Nat} {e : RiskEngine} (h : RiskEngine.WF M e) (hM0 : 0 < M)
    (hM : M ≤ U16_MAX) : RiskEngine.WF M (garbage_collect_dust M e).1 := by
  obtain ⟨g1, g2⟩ := gc_scan_WF (start := e.gc_cursor) hM0 (List.range (min ACCOUNTS_PER_CRANK M)) e [] h
    (by simp)
  unfold garbage_collect_dust
  dsimp only
  generalize gc_scan M e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK M)) e [] = res at g1 g2 ⊢
  obtain ⟨e1, q⟩ := res
  exact free_fold_WF q _ (WF_set_gc_cursor g1 (InU16_usize_as_u16 _))
    (fun j hj => by have := g2 j hj; unfold InU; unfold Percolator.U16_MAX at hM; omega)

/-- Closing an account keeps every field within its Rust width, provided the full touch
    (outside this range) does. Hypotheses: `now` is a `u64`; `MAX_ACCOUNTS ≤ u16::MAX`. -/
theorem close_account_WF {M : Nat}
    {touch_full : RiskEngine → Nat → Nat → Nat → Result RiskEngine}
    (htouch : ∀ e0 e1 : RiskEngine, ∀ i n o : Nat, RiskEngine.WF M e0 →
      touch_full e0 i n o = .ok e1 → RiskEngine.WF M e1)
    (hM : M ≤ U16_MAX) {e e' : RiskEngine} {idx now oracle c : Nat} (h : RiskEngine.WF M e)
    (hnow : InU 64 now) (hr : close_account M touch_full e idx now oracle = .ok (e', c)) :
    RiskEngine.WF M e' := by
  unfold close_account at hr
  split at hr
  · cases hr
  rename_i e0 hslot
  have W0 := set_current_slot_monotonic_WF h hnow hslot
  split at hr
  · cases hr
  rename_i hcond
  have hidx : InU 16 idx := by
    have : idx < M := by
      cases hc : decide (idx < M)
      · simp_all
      · simpa using hc
    unfold InU; unfold Percolator.U16_MAX at hM; omega
  split at hr
  · cases hr
  rename_i e1 htf
  have W1 := htouch _ _ _ _ _ W0 htf
  split at hr
  · cases hr
  dsimp only at hr
  generalize he2 : (if (acct e1 idx).fee_credits < 0 then
      setAcct e1 idx { acct e1 idx with fee_credits := 0 } else e1) = e2 at hr
  have W2 : RiskEngine.WF M e2 := by
    rw [← he2]; split
    · exact WF_setAcct_self W1 (fun a => { a with fee_credits := 0 })
        (fun _ ha => Account.WF_set_fee_credits ha InI128_zero)
    · exact W1
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  simp only [Except.ok.injEq, Prod.mk.injEq] at hr
  rw [← hr.1]
  exact free_slot_WF (set_capital_WF (WF_set_vault W2 (InU128_sat_sub _ _)) InU128_zero) hidx

theorem RiskParams.WF_set_warmup_period_slots {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 64 v) :
    ({ p with warmup_period_slots := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨hv, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem RiskParams.WF_set_maintenance_margin_bps {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 64 v) :
    ({ p with maintenance_margin_bps := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, hv, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem RiskParams.WF_set_initial_margin_bps {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 64 v) :
    ({ p with initial_margin_bps := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, hv, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem RiskParams.WF_set_trading_fee_bps {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 64 v) :
    ({ p with trading_fee_bps := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, hv, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem RiskParams.WF_set_max_accounts {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 64 v) :
    ({ p with max_accounts := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, hv, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem RiskParams.WF_set_max_exec_deviation_bps {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 64 v) :
    ({ p with max_exec_deviation_bps := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, hv, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem RiskParams.WF_set_new_account_fee {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 128 v) :
    ({ p with new_account_fee := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, hv, h8, h9, h10, h11, h12, h13, h14, h15⟩

theorem RiskParams.WF_set_risk_reduction_threshold {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 128 v) :
    ({ p with risk_reduction_threshold := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hv, h9, h10, h11, h12, h13, h14, h15⟩

theorem RiskParams.WF_set_maintenance_fee_per_slot {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 128 v) :
    ({ p with maintenance_fee_per_slot := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hv, h10, h11, h12, h13, h14, h15⟩

theorem RiskParams.WF_set_max_crank_staleness_slots {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 64 v) :
    ({ p with max_crank_staleness_slots := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hv, h11, h12, h13, h14, h15⟩

theorem RiskParams.WF_set_max_funding_rate_bps_per_slot {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 64 v) :
    ({ p with max_funding_rate_bps_per_slot := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hv, h12, h13, h14, h15⟩

theorem RiskParams.WF_set_liquidation_fee_bps {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 64 v) :
    ({ p with liquidation_fee_bps := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hv, h13, h14, h15⟩

theorem RiskParams.WF_set_liquidation_fee_cap {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 128 v) :
    ({ p with liquidation_fee_cap := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hv, h14, h15⟩

theorem RiskParams.WF_set_liquidation_buffer_bps {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 64 v) :
    ({ p with liquidation_buffer_bps := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hv, h15⟩

theorem RiskParams.WF_set_min_liquidation_abs {p : RiskParams} {v : Nat} (h : p.WF) (hv : InU 128 v) :
    ({ p with min_liquidation_abs := v } : RiskParams).WF := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hv⟩

theorem InU_of_le {w a b : Nat} (h : InU w b) (hab : a ≤ b) : InU w a := by
  unfold InU at *; omega

theorem RiskParams.WF_max_crank {p : RiskParams} (h : p.WF) : InU 64 p.max_crank_staleness_slots := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h; exact h10

/-- `sanitize_params` keeps every parameter within its Rust width: it only clamps values down
    or raises a zero warmup period to one slot. -/
theorem sanitize_params_WF {M : Nat} {p p' : RiskParams} (h : p.WF) (hs : sanitize_params M p = some p') :
    p'.WF := by
  unfold sanitize_params at hs
  split at hs
  · cases hs
  split at hs
  · cases hs
  simp only [Option.some.injEq] at hs
  rw [← hs]
  have W1 : (if p.warmup_period_slots = 0 then { p with warmup_period_slots := 1 } else p).WF := by
    split
    · exact RiskParams.WF_set_warmup_period_slots h (by unfold InU; decide)
    · exact h
  generalize (if p.warmup_period_slots = 0 then { p with warmup_period_slots := 1 } else p) = q at W1
  have W2 := RiskParams.WF_set_max_funding_rate_bps_per_slot W1
    (InU_of_le W1.2.2.2.2.2.2.2.2.2.2.1 (Nat.min_le_left _ ABSOLUTE_MAX_FUNDING_RATE_BPS_PER_SLOT))
  have W3 := RiskParams.WF_set_max_crank_staleness_slots W2
    (InU_of_le (RiskParams.WF_max_crank W2) (Nat.min_le_left _ (u64_sat_sub q.warmup_period_slots 1)))
  have W4 := RiskParams.WF_set_max_accounts W3
    (InU_of_le W3.2.2.2.2.1 (Nat.min_le_left _ (as_u64 M)))
  exact RiskParams.WF_set_max_exec_deviation_bps W4
    (InU_of_le W4.2.2.2.2.2.1 (Nat.min_le_left _ 10000))

theorem initial_next_free_InU (M : Nat) : ∀ n ∈ initial_next_free M, InU 16 n := by
  intro n hn
  unfold initial_next_free at hn
  simp only [Array.mem_map, Array.mem_range] at hn
  obtain ⟨i, -, rfl⟩ := hn
  split
  · exact InU16_usize_as_u16 _
  · unfold InU Percolator.U16_MAX; decide

/-- A freshly constructed engine has every field within its Rust width. Hypothesis: the
    parameters are within their widths (the Rust argument types). -/
theorem new_WF {M : Nat} {params : RiskParams} {e : RiskEngine} (hp : params.WF)
    (h : RiskEngine.new M params = some e) : RiskEngine.WF M e := by
  unfold RiskEngine.new at h
  cases hs : sanitize_params M params with
  | none => rw [hs] at h; cases h
  | some p =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have W := sanitize_params_WF hp hs
    refine ⟨InU128_zero, ⟨InU128_zero, InU128_zero⟩, W, InU64_zero, InI128_zero, InU64_zero,
      InI64_zero, InU64_zero, RiskParams.WF_max_crank W, InU128_zero, InU128_zero,
      InU128_zero, InU16_zero, InU16_zero, InU64_zero, InU64_zero,
      InU16_zero, InU16_zero, InU64_zero, InU64_zero, InI128_zero,
      InU128_zero, InU128_zero, InU128_zero, by simp, ?_, InU16_zero, InU64_zero,
      InU16_zero, initial_next_free_size M, initial_next_free_InU M, by simp, ?_⟩
    · intro w hw; simp only [Array.mem_replicate] at hw; rw [hw.2]; exact InU64_zero
    · intro a ha; simp only [Array.mem_replicate] at ha; rw [ha.2]; exact empty_account_WF

theorem WF_init_fields {M : Nat} {e : RiskEngine} {p : RiskParams} (h : RiskEngine.WF M e) (hp : p.WF) :
    RiskEngine.WF M { e with params := p, max_crank_staleness_slots := p.max_crank_staleness_slots, next_free := initial_next_free M } := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h
  exact ⟨h1, h2, hp, h4, h5, h6, h7, h8, RiskParams.WF_max_crank hp, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, initial_next_free_size M, initial_next_free_InU M, h32, h33⟩

/-- `init_in_place` keeps every field within its Rust width. Hypothesis: the parameters are
    within their widths (the Rust argument types). -/
theorem init_in_place_WF {M : Nat} {e e' : RiskEngine} {params : RiskParams} (h : RiskEngine.WF M e)
    (hp : params.WF) (hr : init_in_place M e params = .ok e') : RiskEngine.WF M e' := by
  unfold init_in_place at hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  rename_i p hs
  simp only [Except.ok.injEq] at hr
  rw [← hr]
  exact WF_init_fields h (sanitize_params_WF hp hs)

/-- Changing the admin risk-reduction threshold keeps every field within its Rust width.
    Hypothesis: the new threshold is a `u128` (the argument type, `colada.rs:1468`). -/
theorem set_risk_reduction_threshold_WF {M : Nat} {e : RiskEngine} {t : Nat} (h : RiskEngine.WF M e)
    (ht : InU 128 t) : RiskEngine.WF M (set_risk_reduction_threshold e t) := by
  have hp : e.params.WF := by obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32, h33⟩ := h; exact h3
  exact WF_set_params h (RiskParams.WF_set_risk_reduction_threshold hp ht)

/-- `add_user` keeps every field within its Rust width. -/
theorem add_user_WF {M : Nat} {e e' : RiskEngine} {fee idx : Nat} (h : RiskEngine.WF M e)
    (hr : add_user e fee = .ok (e', idx)) : RiskEngine.WF M e' :=
  add_account_WF h ZERO32_WF ZERO32_WF hr

/-- `add_lp` keeps every field within its Rust width. Hypotheses: the matcher keys are 32-byte
    keys (the `[u8; 32]` arguments). -/
theorem add_lp_WF {M : Nat} {e e' : RiskEngine} {prog ctx : Bytes32} {fee idx : Nat}
    (h : RiskEngine.WF M e) (hp : prog.WF) (hc : ctx.WF) (hr : add_lp e prog ctx fee = .ok (e', idx)) :
    RiskEngine.WF M e' :=
  add_account_WF h hp hc hr

theorem StResult.bind_WF {M : Nat} {α β : Type} {r : StResult α} {f : RiskEngine → α → StResult β}
    (hr : RiskEngine.WF M r.1) (hf : ∀ e a, RiskEngine.WF M e → RiskEngine.WF M (f e a).1) :
    RiskEngine.WF M (r.bind f).1 := by
  unfold StResult.bind
  split
  · exact hf _ _ hr
  · exact hr

theorem ofResult_best_effort_WF {M : Nat} {e : RiskEngine} {idx now : Nat} (h : RiskEngine.WF M e)
    (hnow : InU 64 now) :
    RiskEngine.WF M (StResult.ofResult e (settle_maintenance_fee_best_effort_for_crank M e idx now)).1 := by
  unfold StResult.ofResult
  split
  · rename_i hr; exact settle_best_effort_WF h hnow hr
  · exact h

/-- The force-realize touch keeps every field within its Rust width, even when it stops on an
    error, provided the out-of-range steps do. Hypothesis: `now` is a `u64`. -/
theorem touch_account_for_force_realize_WF {M : Nat}
    {touch_account : RiskEngine → Nat → StResult Unit}
    {settle_mark_to_oracle : RiskEngine → Nat → Nat → StResult Unit}
    (hT : ∀ e i, RiskEngine.WF M e → RiskEngine.WF M (touch_account e i).1)
    (hS : ∀ e i p, RiskEngine.WF M e → RiskEngine.WF M (settle_mark_to_oracle e i p).1)
    {e : RiskEngine} {idx now oracle : Nat} (h : RiskEngine.WF M e) (hnow : InU 64 now) :
    RiskEngine.WF M (touch_account_for_force_realize M touch_account settle_mark_to_oracle e idx now oracle).1 := by
  unfold touch_account_for_force_realize
  refine StResult.bind_WF (hT e idx h) fun e1 _ h1 => ?_
  refine StResult.bind_WF (hS e1 idx oracle h1) fun e2 _ h2 => ?_
  exact StResult.bind_WF (ofResult_best_effort_WF h2 hnow) fun _ _ h3 => h3

/-- The liquidation touch keeps every field within its Rust width, even when it stops on an
    error, provided the out-of-range steps do. Hypothesis: `now` is a `u64`. -/
theorem touch_account_for_liquidation_WF {M : Nat}
    {touch_account : RiskEngine → Nat → StResult Unit}
    {settle_mark : RiskEngine → Nat → Nat → StResult Unit}
    {update_warmup_slope : RiskEngine → Nat → StResult Unit}
    (hT : ∀ e i, RiskEngine.WF M e → RiskEngine.WF M (touch_account e i).1)
    (hS : ∀ e i p, RiskEngine.WF M e → RiskEngine.WF M (settle_mark e i p).1)
    (hW : ∀ e i, RiskEngine.WF M e → RiskEngine.WF M (update_warmup_slope e i).1)
    {e : RiskEngine} {idx now oracle : Nat} (h : RiskEngine.WF M e) (hnow : InU 64 now) :
    RiskEngine.WF M (touch_account_for_liquidation M touch_account settle_mark update_warmup_slope
      e idx now oracle).1 := by
  unfold touch_account_for_liquidation
  refine StResult.bind_WF (hT e idx h) fun e1 _ h1 => ?_
  refine StResult.bind_WF (hS e1 idx oracle h1) fun e2 _ h2 => ?_
  refine StResult.bind_WF ?_ fun e3 _ h3 => ?_
  · split
    · exact hW e2 idx h2
    · exact h2
  · exact StResult.bind_WF (ofResult_best_effort_WF h3 hnow) fun _ _ h4 => h4

/-- When the vault covers all capital plus insurance, `signed_residual` (`colada.rs:959`)
    reports the market solvent with exactly the surplus `V − (C_tot + I)`: Kani's accounting
    check `inv_accounting` follows from conservation. Hypothesis: the vault is a `u128`
    (`RiskEngine.WF`). -/
theorem signed_residual_of_conservation {e : RiskEngine} (h : Conservation e)
    (hv : e.vault ≤ U128_MAX) :
    signed_residual e.vault e.c_tot e.insurance_fund.balance =
      (true, e.vault - (e.c_tot + e.insurance_fund.balance)) := by
  unfold Conservation at h
  unfold signed_residual
  rw [u128_sat_add_eq (by omega)]
  simp [h]

/-! ## Per-account invariant (Kani `inv_per_account`) -/

/-- Kani `inv_per_account` (`tests/kani.rs:373–418`) for one account: PA1 the reserved PnL is
    at most the positive PnL; PA2 neither PnL nor position is `i128::MIN`; PA4 the warmup
    slope is not `u128::MAX`. -/
def PerAcct (a : Account) : Prop :=
  a.reserved_pnl ≤ clamp_pos_i128 a.pnl ∧ a.pnl ≠ I128_MIN ∧ a.position_size ≠ I128_MIN ∧
  a.warmup_slope_per_step ≠ U128_MAX

/-- Every used account satisfies `PerAcct`. -/
def PerAccountInv (M : Nat) (e : RiskEngine) : Prop :=
  ∀ i, is_used M e i = true → PerAcct (acct e i)

theorem acct_setAcct_of_ne_or (e : RiskEngine) (idx i : Nat) (a : Account) :
    acct (setAcct e idx a) i = acct e i ∨ (i = idx ∧ acct (setAcct e idx a) i = a) := by
  by_cases hi : i = idx
  · subst hi
    by_cases hsz : i < e.accounts.size
    · exact Or.inr ⟨rfl, acct_setAcct_self e i a hsz⟩
    · left; unfold acct setAcct
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      simp [hsz]
  · exact Or.inl (acct_setAcct_ne e idx i a hi)

theorem PAI_setAcct {M : Nat} {e : RiskEngine} {idx : Nat} {a : Account} (h : PerAccountInv M e)
    (ha : is_used M e idx = true → PerAcct a) : PerAccountInv M (setAcct e idx a) := by
  intro i hi
  have hi' : is_used M e i = true := hi
  rcases acct_setAcct_of_ne_or e idx i a with he | ⟨rfl, he⟩
  · rw [he]; exact h i hi'
  · rw [he]; exact ha hi'

theorem PAI_upd {M : Nat} {e : RiskEngine} {idx : Nat} (h : PerAccountInv M e)
    (f : Account → Account) (hf : ∀ a, PerAcct a → PerAcct (f a)) :
    PerAccountInv M (setAcct e idx (f (acct e idx))) :=
  PAI_setAcct h fun hu => hf _ (h idx hu)

theorem PAI_set_ins {M : Nat} {e : RiskEngine} {v : InsuranceFund} (h : PerAccountInv M e) :
    PerAccountInv M { e with insurance_fund := v } := h

/-- Writing capital never breaks the per-account invariant. -/
theorem set_capital_PAI {M : Nat} {e : RiskEngine} {idx new : Nat} (h : PerAccountInv M e) :
    PerAccountInv M (set_capital e idx new) := by
  unfold set_capital
  exact PAI_upd (e := { e with c_tot := _ }) h (fun a => { a with capital := new }) (fun _ ha => ha)

/-- Writing PnL keeps the per-account invariant when the reserve stays covered and the new PnL
    is not `i128::MIN` (the caller's obligation; `set_pnl` itself checks nothing). -/
theorem set_pnl_PAI {M : Nat} {e : RiskEngine} {idx : Nat} {new : Int} (h : PerAccountInv M e)
    (hres : (acct e idx).reserved_pnl ≤ clamp_pos_i128 new) (hmin : new ≠ I128_MIN) :
    PerAccountInv M (set_pnl e idx new) := by
  unfold set_pnl
  exact PAI_setAcct (e := { e with pnl_pos_tot := _ }) h
    (fun hu => ⟨hres, hmin, (h idx hu).2.2.1, (h idx hu).2.2.2⟩)

/-- The maintenance-fee charge never breaks the per-account invariant (it moves only capital,
    fee credits and the fee slot). -/
theorem charge_maintenance_fee_PAI {M : Nat} {e : RiskEngine} {idx now dt : Nat}
    (h : PerAccountInv M e) : PerAccountInv M (charge_maintenance_fee e idx now dt).1 := by
  have W1 := PAI_upd (idx := idx) h (fun a => { a with last_fee_slot := now }) (fun _ ha => ha)
  have W2 := PAI_upd (idx := idx) W1
    (fun a => { a with fee_credits := i128_sat_sub a.fee_credits (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) })
    (fun _ ha => ha)
  unfold charge_maintenance_fee
  dsimp only
  split
  · exact PAI_upd (PAI_set_ins (set_capital_PAI W2)) (fun a => { a with fee_credits := _ }) (fun _ ha => ha)
  · exact W2

theorem settle_best_effort_PAI {M : Nat} {e e' : RiskEngine} {idx now paid : Nat}
    (h : PerAccountInv M e)
    (hr : settle_maintenance_fee_best_effort_for_crank M e idx now = .ok (e', paid)) :
    PerAccountInv M e' := by
  unfold settle_maintenance_fee_best_effort_for_crank at hr
  split at hr
  · cases hr
  dsimp only at hr
  split at hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; rw [← hr.1]; exact h
  · simp only [Except.ok.injEq] at hr
    have he : e' = (charge_maintenance_fee e idx now (u64_sat_sub now (acct e idx).last_fee_slot)).1 := by
      rw [hr]
    rw [he]; exact charge_maintenance_fee_PAI h

theorem settle_maintenance_fee_PAI {M : Nat} {is_above_mm : RiskEngine → Account → Nat → Bool}
    {e e' : RiskEngine} {idx now oracle paid : Nat} (h : PerAccountInv M e)
    (hr : settle_maintenance_fee M is_above_mm e idx now oracle = .ok (e', paid)) :
    PerAccountInv M e' := by
  unfold settle_maintenance_fee at hr
  split at hr
  · cases hr
  dsimp only at hr
  split at hr
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; rw [← hr.1]; exact h
  · split at hr
    · cases hr
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hr; rw [← hr.1]
      exact charge_maintenance_fee_PAI h

theorem pay_fee_debt_from_capital_PAI {M : Nat} {e : RiskEngine} {idx : Nat} (h : PerAccountInv M e) :
    PerAccountInv M (pay_fee_debt_from_capital e idx) := by
  unfold pay_fee_debt_from_capital
  split
  · dsimp only
    split
    · exact PAI_upd (PAI_set_ins (set_capital_PAI h)) (fun a => { a with fee_credits := _ }) (fun _ ha => ha)
    · exact h
  · exact h

theorem set_owner_PAI {M : Nat} {e e' : RiskEngine} {idx : Nat} {caller owner : Bytes32}
    (h : PerAccountInv M e) (hr : set_owner M e idx caller owner = .ok e') : PerAccountInv M e' := by
  unfold set_owner at hr
  split at hr; · cases hr
  split at hr; · cases hr
  dsimp only at hr
  by_cases hauth : (if (acct e idx).owner = ZERO32 then caller = owner else caller = (acct e idx).owner)
  · rw [if_neg (fun hn => hn hauth)] at hr
    simp only [Except.ok.injEq] at hr; rw [← hr]
    exact PAI_upd h (fun a => { a with owner := owner }) (fun _ ha => ha)
  · rw [if_pos hauth] at hr; cases hr

/-- Reserving PnL keeps the per-account invariant: the reserve is checked against the positive
    PnL (`colada.rs:1413`). -/
theorem set_reserved_pnl_PAI {M : Nat} {e e' : RiskEngine} {idx r : Nat} (h : PerAccountInv M e)
    (hr : set_reserved_pnl M e idx r = .ok e') : PerAccountInv M e' := by
  unfold set_reserved_pnl at hr
  split at hr; · cases hr
  split at hr; · cases hr
  rename_i hle
  simp only [Except.ok.injEq] at hr; rw [← hr]
  exact PAI_setAcct h (fun hu => ⟨by simp only [] at hle ⊢; omega, (h idx hu).2⟩)

theorem add_fee_credits_PAI {M : Nat} {e e' : RiskEngine} {idx amount : Nat} (h : PerAccountInv M e)
    (hr : add_fee_credits M e idx amount = .ok e') : PerAccountInv M e' := by
  unfold add_fee_credits at hr
  split at hr; · cases hr
  simp only [Except.ok.injEq] at hr; rw [← hr]
  exact PAI_upd h (fun a => { a with fee_credits := _ }) (fun _ ha => ha)

theorem deposit_fee_credits_PAI {M : Nat} {e e' : RiskEngine} {idx amount now : Nat}
    (h : PerAccountInv M e) (hr : deposit_fee_credits M e idx amount now = .ok e') :
    PerAccountInv M e' := by
  unfold deposit_fee_credits at hr
  by_cases hc0 : idx ≥ M ∨ !is_used M e idx
  · rw [if_pos hc0] at hr; exact absurd hr (by simp)
  rw [if_neg hc0] at hr
  cases hopt : (i128_try_from_u128 amount).bind (i128_checked_add (acct e idx).fee_credits) with
  | none => rw [hopt] at hr; exact absurd hr (by simp)
  | some nc =>
    rw [hopt] at hr
    cases hci : check_inflow e amount amount 0 0 with
    | error err => rw [hci] at hr; exact absurd hr (by simp)
    | ok u =>
      rw [hci] at hr
      cases hslot : set_current_slot_monotonic e now with
      | error err => rw [hslot] at hr; exact absurd hr (by simp)
      | ok e1 =>
        rw [hslot] at hr
        have he1 : e1 = { e with current_slot := now } := by
          unfold set_current_slot_monotonic at hslot
          by_cases hn : now < e.current_slot
          · rw [if_pos hn] at hslot; exact absurd hslot (by simp)
          · rw [if_neg hn] at hslot; simp only [Except.ok.injEq] at hslot; exact hslot.symm
        subst he1
        simp only [Except.ok.injEq] at hr; rw [← hr]
        exact PAI_upd (e := { e with current_slot := now, vault := _, insurance_fund := _ }) h
          (fun a => { a with fee_credits := nc }) (fun _ ha => ha)

theorem set_risk_reduction_threshold_PAI {M : Nat} {e : RiskEngine} {t : Nat} (h : PerAccountInv M e) :
    PerAccountInv M (set_risk_reduction_threshold e t) := h

theorem set_current_slot_monotonic_PAI {M : Nat} {e e' : RiskEngine} {now : Nat}
    (h : PerAccountInv M e) (hr : set_current_slot_monotonic e now = .ok e') : PerAccountInv M e' := by
  unfold set_current_slot_monotonic at hr
  split at hr
  · cases hr
  · simp only [Except.ok.injEq] at hr; rw [← hr]; exact h

/-- Freeing a slot never breaks the per-account invariant (the slot leaves the used set).
    Hypotheses: the bitmap has its Rust length and `idx` is a slab index. -/
theorem free_slot_PAI {M : Nat} {e : RiskEngine} {idx : Nat} (h : PerAccountInv M e)
    (hus : e.used.size = BITMAP_WORDS M) (hidx : idx < M) : PerAccountInv M (free_slot e idx) := by
  intro i hi
  have hU : (free_slot e idx).used = (clear_used e idx).used := rfl
  rw [is_used_congr hU, is_used_clear_used M e idx i hidx hus] at hi
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hi
  have ha : acct (free_slot e idx) i = acct (setAcct e idx empty_account) i := rfl
  rw [ha, acct_setAcct_ne _ _ _ _ hi.2]
  exact h i hi.1

/-- Opening an account keeps the per-account invariant: the new account has no PnL, no
    reserve, no position and a zero slope. Hypothesis: the slab invariant (the new slot was
    free). -/
theorem add_account_PAI {M : Nat} {e e' : RiskEngine} {kind : AccountKind} {prog ctx : Bytes32}
    {fee idx : Nat} (hinv : SlabInv M e) (h : PerAccountInv M e)
    (hr : add_account e kind prog ctx fee = .ok (e', idx)) : PerAccountInv M e' := by
  obtain ⟨-, -, hf, hs, hus, -, -⟩ := hinv
  simp only [add_account] at hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  rename_i e2 i2 halloc
  obtain ⟨hlt, -, -, -, -⟩ := alloc_slot_fresh (M := M) (by exact hf) (by exact hus) halloc
  unfold alloc_slot at halloc
  split at halloc
  · cases halloc
  simp only [Except.ok.injEq, Prod.mk.injEq] at halloc
  obtain ⟨rfl, rfl⟩ := halloc
  simp only [Except.ok.injEq, Prod.mk.injEq] at hr
  obtain ⟨he', rfl⟩ := hr
  have hsz : e.free_head < e.accounts.size := hs ▸ hlt
  have hU' : e'.used = (set_used e e.free_head).used := by rw [← he']; split <;> rfl
  obtain ⟨a, hAcc, ha⟩ : ∃ a : Account,
      e'.accounts = (setAcct e e.free_head a).accounts ∧ PerAcct a := by
    rw [← he']
    split <;> exact ⟨_, rfl, by simp only [PerAcct, clamp_pos_i128]; unfold I128_MIN Percolator.U128_MAX; omega⟩
  intro i hi
  rw [is_used_congr hU', is_used_set_used M e e.free_head i hlt hus] at hi
  have hA : acct e' i = acct (setAcct e e.free_head a) i := by unfold acct; rw [hAcc]
  rw [hA, acct_setAcct e e.free_head i a hsz]
  split
  · exact ha
  · rename_i hne; simp [hne] at hi; exact h i hi

theorem gc_snap_PAI {M : Nat} {e : RiskEngine} {idx : Nat} (h : PerAccountInv M e)
    (hres : (acct e idx).reserved_pnl = 0) : PerAccountInv M (gc_snap_and_writeoff e idx) := by
  unfold gc_snap_and_writeoff
  dsimp only
  obtain ⟨e2, he2, W2, hr2⟩ : ∃ e2,
      (if (acct e idx).funding_index ≠ e.funding_index_qpb_e6 then
        setAcct e idx { acct e idx with funding_index := e.funding_index_qpb_e6 } else e) = e2 ∧
      PerAccountInv M e2 ∧ (acct e2 idx).reserved_pnl = 0 := by
    split
    · refine ⟨_, rfl, PAI_upd h (fun a => { a with funding_index := e.funding_index_qpb_e6 }) (fun _ ha => ha), ?_⟩
      rcases acct_setAcct_of_ne_or e idx idx { acct e idx with funding_index := e.funding_index_qpb_e6 }
        with he | ⟨-, he⟩ <;> rw [he] <;> exact hres
    · exact ⟨_, rfl, h, hres⟩
  rw [he2]
  split
  · exact set_pnl_PAI W2 (by rw [hr2]; exact Nat.zero_le _) (by unfold I128_MIN; omega)
  · exact W2

theorem gc_visit_PAI {M : Nat} {e : RiskEngine} {idx : Nat} (h : PerAccountInv M e) :
    PerAccountInv M (gc_visit M e idx).1 := by
  unfold gc_visit
  dsimp only
  split
  · exact h
  split
  · exact h
  generalize hE1 : swallowState (settle_maintenance_fee_best_effort_for_crank M e idx e.current_slot) e = e1
  have W1 : PerAccountInv M e1 := by
    rw [← hE1]; unfold swallowState
    split
    · rename_i hr; exact settle_best_effort_PAI h hr
    · exact h
  split
  · exact W1
  · rename_i hd; exact gc_snap_PAI W1 (by omega)

theorem gc_scan_PAI {M start : Nat} : ∀ (offs : List Nat) (e : RiskEngine) (q : List Nat),
    PerAccountInv M e → PerAccountInv M (gc_scan M start offs e q).1 := by
  intro offs
  induction offs with
  | nil => intro e q h; exact h
  | cons o rest ih =>
    intro e q h
    simp only [gc_scan]
    split
    · exact h
    have W1 := gc_visit_PAI (idx := (start + o) &&& ACCOUNT_IDX_MASK M) h
    generalize gc_visit M e ((start + o) &&& ACCOUNT_IDX_MASK M) = v at W1
    obtain ⟨e1, b⟩ := v
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih e1 q W1
    · simp only [↓reduceIte]; exact ih e1 _ W1

theorem free_fold_PAI {M : Nat} : ∀ (q : List Nat) (e : RiskEngine), PerAccountInv M e →
    e.used.size = BITMAP_WORDS M → (∀ j ∈ q, j < M) → PerAccountInv M (q.foldl free_slot e) := by
  intro q
  induction q with
  | nil => intro e h _ _; exact h
  | cons i t ih =>
    intro e h hus hq
    have hus' : (free_slot e i).used.size = BITMAP_WORDS M := by
      show (clear_used (setAcct e i empty_account) i).used.size = _
      simp only [clear_used, Array.size_setIfInBounds]; exact hus
    exact ih _ (free_slot_PAI h hus (hq i List.mem_cons_self)) hus'
      (fun j hj => hq j (List.mem_cons_of_mem _ hj))

/-- Dust collection keeps Kani's per-account invariant. Hypotheses: as
    `garbage_collect_dust_inv`. -/
theorem garbage_collect_dust_PAI {M : Nat} {e : RiskEngine} (hinv : SlabInv M e) (h : PerAccountInv M e)
    (hpow : ∃ k, M = 2 ^ k) (hP : e.pnl_pos_tot ≤ U128_MAX) :
    PerAccountInv M (garbage_collect_dust M e).1 := by
  obtain ⟨k, rfl⟩ := hpow
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hn : ((List.range (min ACCOUNTS_PER_CRANK (2 ^ k))).map
      (fun o => (e.gc_cursor + o) &&& ACCOUNT_IDX_MASK (2 ^ k))).Nodup := by
    refine nodup_map_of_inj_on List.nodup_range ?_
    intro a ha b hb hab
    simp only [List.mem_range] at ha hb
    unfold ACCOUNT_IDX_MASK at hab
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod] at hab
    exact add_mod_inj (by omega) (by omega) hab
  obtain ⟨g1, -, g3⟩ := gc_scan_spec hpos _ e [] hinv hP List.nodup_nil (by simp) hn (by simp)
  have gP := gc_scan_PAI (start := e.gc_cursor) (List.range (min ACCOUNTS_PER_CRANK (2 ^ k))) e [] h
  unfold garbage_collect_dust
  dsimp only
  generalize gc_scan (2 ^ k) e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK (2 ^ k))) e [] = res
    at g1 g3 gP ⊢
  obtain ⟨e1, q⟩ := res
  exact free_fold_PAI q _ gP g1.2.2.2.2.1 (fun j hj => is_used_lt (g3 j hj).1)

/-- Closing an account keeps the per-account invariant, provided the full touch (outside this
    range) keeps it and the slab invariant. -/
theorem close_account_PAI {M : Nat}
    {touch_full : RiskEngine → Nat → Nat → Nat → Result RiskEngine}
    (htouch : ∀ e0 e1 : RiskEngine, ∀ i n o : Nat, SlabInv M e0 → is_used M e0 i = true →
      touch_full e0 i n o = .ok e1 → SlabInv M e1 ∧ is_used M e1 i = true)
    (htouchP : ∀ e0 e1 : RiskEngine, ∀ i n o : Nat, PerAccountInv M e0 →
      touch_full e0 i n o = .ok e1 → PerAccountInv M e1)
    {e e' : RiskEngine} {idx now oracle c : Nat} (hinv : SlabInv M e) (h : PerAccountInv M e)
    (hr : close_account M touch_full e idx now oracle = .ok (e', c)) : PerAccountInv M e' := by
  unfold close_account at hr
  split at hr
  · cases hr
  rename_i e0 hslot
  have hinv0 : SlabInv M e0 := set_current_slot_monotonic_inv hinv hslot
  have h0 := set_current_slot_monotonic_PAI h hslot
  split at hr
  · cases hr
  have hu0 : is_used M e0 idx = true := by simp_all
  split at hr
  · cases hr
  rename_i e1 htf
  have ⟨hinv1, hu1⟩ := htouch e0 e1 idx now oracle hinv0 hu0 htf
  have h1 := htouchP _ _ _ _ _ h0 htf
  split at hr
  · cases hr
  dsimp only at hr
  generalize he2 : (if (acct e1 idx).fee_credits < 0 then
      setAcct e1 idx { acct e1 idx with fee_credits := 0 } else e1) = e2 at hr
  have h2 : PerAccountInv M e2 ∧ e2.used = e1.used := by
    rw [← he2]; split
    · exact ⟨PAI_upd h1 (fun a => { a with fee_credits := 0 }) (fun _ ha => ha), rfl⟩
    · exact ⟨h1, rfl⟩
  split at hr
  · cases hr
  split at hr
  · cases hr
  split at hr
  · cases hr
  simp only [Except.ok.injEq, Prod.mk.injEq] at hr
  rw [← hr.1]
  have hus2 : (set_capital { e2 with vault := u128_sat_sub e2.vault (acct e2 idx).capital } idx 0).used.size =
      BITMAP_WORDS M := by
    show e2.used.size = _; rw [h2.2]; exact hinv1.2.2.2.2.1
  exact free_slot_PAI (set_capital_PAI h2.1) hus2 (is_used_lt hu1)

/-- A fresh engine has no used account, so the per-account invariant holds vacuously. -/
theorem new_PAI {M : Nat} {params : RiskParams} {e : RiskEngine}
    (h : RiskEngine.new M params = some e) : PerAccountInv M e := by
  unfold RiskEngine.new at h
  cases hs : sanitize_params M params with
  | none => rw [hs] at h; cases h
  | some p =>
    rw [hs] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    intro i hi
    rw [is_used_replicate_zero M _ i _ rfl] at hi
    cases hi

/-- After `init_in_place` no slot is used (the guard checks the bitmap is zero), so the
    per-account invariant holds vacuously. -/
theorem init_in_place_PAI {M : Nat} {e e' : RiskEngine} {params : RiskParams}
    (hr : init_in_place M e params = .ok e') : PerAccountInv M e' := by
  unfold init_in_place at hr
  split at hr
  · cases hr
  rename_i hz
  split at hr
  · cases hr
  split at hr
  · cases hr
  simp only [Except.ok.injEq] at hr
  subst hr
  simp only [not_or, ne_eq, Decidable.not_not, Bool.not_eq_true, Array.any_eq_false,
    decide_eq_true_eq] at hz
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, -⟩ := hz
  intro i hi
  have hi' : is_used M e i = true := hi
  rw [is_used_of_words_zero hw i] at hi'
  cases hi'

theorem StResult.bind_PAI {M : Nat} {α β : Type} {r : StResult α} {f : RiskEngine → α → StResult β}
    (hr : PerAccountInv M r.1) (hf : ∀ e a, PerAccountInv M e → PerAccountInv M (f e a).1) :
    PerAccountInv M (r.bind f).1 := by
  unfold StResult.bind
  split
  · exact hf _ _ hr
  · exact hr

theorem ofResult_best_effort_PAI {M : Nat} {e : RiskEngine} {idx now : Nat} (h : PerAccountInv M e) :
    PerAccountInv M (StResult.ofResult e (settle_maintenance_fee_best_effort_for_crank M e idx now)).1 := by
  unfold StResult.ofResult
  split
  · rename_i hr; exact settle_best_effort_PAI h hr
  · exact h

/-- The force-realize touch keeps the per-account invariant, even when it stops on an error,
    provided the out-of-range steps do. -/
theorem touch_account_for_force_realize_PAI {M : Nat}
    {touch_account : RiskEngine → Nat → StResult Unit}
    {settle_mark_to_oracle : RiskEngine → Nat → Nat → StResult Unit}
    (hT : ∀ e i, PerAccountInv M e → PerAccountInv M (touch_account e i).1)
    (hS : ∀ e i p, PerAccountInv M e → PerAccountInv M (settle_mark_to_oracle e i p).1)
    {e : RiskEngine} {idx now oracle : Nat} (h : PerAccountInv M e) :
    PerAccountInv M (touch_account_for_force_realize M touch_account settle_mark_to_oracle e idx now oracle).1 := by
  unfold touch_account_for_force_realize
  refine StResult.bind_PAI (hT e idx h) fun e1 _ h1 => ?_
  refine StResult.bind_PAI (hS e1 idx oracle h1) fun e2 _ h2 => ?_
  exact StResult.bind_PAI (ofResult_best_effort_PAI h2) fun _ _ h3 => h3

/-- The liquidation touch keeps the per-account invariant, even when it stops on an error,
    provided the out-of-range steps do. -/
theorem touch_account_for_liquidation_PAI {M : Nat}
    {touch_account : RiskEngine → Nat → StResult Unit}
    {settle_mark : RiskEngine → Nat → Nat → StResult Unit}
    {update_warmup_slope : RiskEngine → Nat → StResult Unit}
    (hT : ∀ e i, PerAccountInv M e → PerAccountInv M (touch_account e i).1)
    (hS : ∀ e i p, PerAccountInv M e → PerAccountInv M (settle_mark e i p).1)
    (hW : ∀ e i, PerAccountInv M e → PerAccountInv M (update_warmup_slope e i).1)
    {e : RiskEngine} {idx now oracle : Nat} (h : PerAccountInv M e) :
    PerAccountInv M (touch_account_for_liquidation M touch_account settle_mark update_warmup_slope
      e idx now oracle).1 := by
  unfold touch_account_for_liquidation
  refine StResult.bind_PAI (hT e idx h) fun e1 _ h1 => ?_
  refine StResult.bind_PAI (hS e1 idx oracle h1) fun e2 _ h2 => ?_
  refine StResult.bind_PAI ?_ fun e3 _ h3 => ?_
  · split
    · exact hW e2 idx h2
    · exact h2
  · exact StResult.bind_PAI (ofResult_best_effort_PAI h3) fun _ _ h4 => h4

theorem foldl_free_slot_gc_cursor : ∀ (q : List Nat) (e : RiskEngine),
    (q.foldl free_slot e).gc_cursor = e.gc_cursor := by
  intro q
  induction q with
  | nil => intro e; rfl
  | cons i t ih => intro e; rw [List.foldl_cons, ih]; rfl

/-- After dust collection the GC cursor points at a slot (Kani `inv_structural` S4).
    Hypotheses: `MAX_ACCOUNTS` is a power of two (`colada.rs:41`) and at most `2^16`. -/
theorem garbage_collect_dust_cursor {M : Nat} {e : RiskEngine} (hpow : ∃ k, M = 2 ^ k)
    (hM : M ≤ 2 ^ 16) : (garbage_collect_dust M e).1.gc_cursor < M := by
  obtain ⟨k, rfl⟩ := hpow
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  unfold garbage_collect_dust
  dsimp only
  generalize gc_scan (2 ^ k) e.gc_cursor (List.range (min ACCOUNTS_PER_CRANK (2 ^ k))) e [] = res
  obtain ⟨e1, q⟩ := res
  dsimp only
  rw [foldl_free_slot_gc_cursor]
  show usize_as_u16 ((e.gc_cursor + min ACCOUNTS_PER_CRANK (2 ^ k)) &&& ACCOUNT_IDX_MASK (2 ^ k)) < 2 ^ k
  have hlt : (e.gc_cursor + min ACCOUNTS_PER_CRANK (2 ^ k)) &&& ACCOUNT_IDX_MASK (2 ^ k) < 2 ^ k :=
    Nat.lt_of_le_of_lt Nat.and_le_right (by unfold ACCOUNT_IDX_MASK; omega)
  generalize (e.gc_cursor + min ACCOUNTS_PER_CRANK (2 ^ k)) &&& ACCOUNT_IDX_MASK (2 ^ k) = x at hlt ⊢
  unfold usize_as_u16 wrapU
  omega

theorem FreeChain.head_cases {nf : Array Nat} {h : Nat} {l : List Nat} (c : FreeChain nf h l) :
    (h = U16_MAX ∧ l = []) ∨ ∃ t, l = h :: t := by
  cases c with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons _ _ => exact Or.inr ⟨_, rfl⟩

/-- Kani `inv_structural` S1–S3 follow from the slab invariant: the used-slot counter equals
    the bitmap count, the free-list head is the sentinel or a slot index, and the free list is
    acyclic, disjoint from the used slots and lists every free slot. -/
theorem slab_inv_structural {M : Nat} {e : RiskEngine} (hinv : SlabInv M e) :
    count_used M e = e.num_used_accounts ∧ (e.free_head = U16_MAX ∨ e.free_head < M) ∧
    FreeListOK M e := by
  refine ⟨count_used_eq hinv.1, ?_, hinv.2.2.1⟩
  obtain ⟨l, hc, -, hm, -⟩ := hinv.2.2.1
  rcases hc.head_cases with ⟨he, -⟩ | ⟨t, rfl⟩
  · exact Or.inl he
  · exact Or.inr (hm _ List.mem_cons_self).1

/-! ## Parameters, validators and small helpers -/

/-- Sanitized parameters respect the engine's policy: maintenance margin ≤ initial margin,
    trading and liquidation fees ≤ 100 %, a warmup of at least one slot, a crank staleness
    below the warmup period, a funding cap ≤ 100 bps/slot, at most `MAX_ACCOUNTS` accounts and
    an execution-price band ≤ 100 %. Hypothesis: the warmup period is a `u64` (its type). -/
theorem sanitize_params_policy {M : Nat} {p p' : RiskParams} (hw : InU 64 p.warmup_period_slots)
    (h : sanitize_params M p = some p') :
    p'.maintenance_margin_bps ≤ p'.initial_margin_bps ∧ p'.trading_fee_bps ≤ 10000 ∧
    p'.liquidation_fee_bps ≤ 10000 ∧ 1 ≤ p'.warmup_period_slots ∧
    p'.max_crank_staleness_slots < p'.warmup_period_slots ∧
    p'.max_funding_rate_bps_per_slot ≤ ABSOLUTE_MAX_FUNDING_RATE_BPS_PER_SLOT ∧
    p'.max_accounts ≤ as_u64 M ∧ p'.max_exec_deviation_bps ≤ 10000 := by
  unfold sanitize_params at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  rename_i h2
  simp only [Option.some.injEq] at h
  rw [← h]
  have hw' : InU 64 (if p.warmup_period_slots = 0 then { p with warmup_period_slots := 1 } else p).warmup_period_slots := by
    split <;> simp_all [InU]
  generalize hq : (if p.warmup_period_slots = 0 then { p with warmup_period_slots := 1 } else p) = q at hw'
  have hq1 : 1 ≤ q.warmup_period_slots ∧ q.maintenance_margin_bps = p.maintenance_margin_bps ∧
      q.initial_margin_bps = p.initial_margin_bps ∧ q.trading_fee_bps = p.trading_fee_bps ∧
      q.liquidation_fee_bps = p.liquidation_fee_bps := by
    rw [← hq]; split
    · exact ⟨Nat.le_refl _, rfl, rfl, rfl, rfl⟩
    · rename_i hz; exact ⟨by omega, rfl, rfl, rfl, rfl⟩
  obtain ⟨hq1, hm, hi, ht, hl⟩ := hq1
  simp only
  refine ⟨by omega, by omega, by omega, hq1, ?_, Nat.min_le_right _ _, Nat.min_le_right _ _,
    Nat.min_le_right _ _⟩
  have : u64_sat_sub q.warmup_period_slots 1 = q.warmup_period_slots - 1 := by
    unfold u64_sat_sub satU; unfold InU at hw'; split <;> (try split) <;> omega
  have := Nat.min_le_right q.max_crank_staleness_slots (u64_sat_sub q.warmup_period_slots 1)
  omega

/-- The vested part of a warming-up profit never exceeds the profit available. -/
theorem warmup_cap_for_le (e : RiskEngine) (avail slope elapsed : Nat) :
    warmup_cap_for e avail slope elapsed ≤ avail := by
  unfold warmup_cap_for
  split
  · omega
  · dsimp only; split
    · omega
    · exact Nat.min_le_left _ _

/-- A funding rate is accepted exactly when its magnitude is within the configured cap, itself
    never above 100 bps/slot. -/
theorem validate_funding_rate_ok_iff (e : RiskEngine) (rate : Int) :
    validate_funding_rate e rate = .ok () ↔
      rate.natAbs ≤ min e.params.max_funding_rate_bps_per_slot ABSOLUTE_MAX_FUNDING_RATE_BPS_PER_SLOT := by
  unfold validate_funding_rate effective_max_funding_rate_bps_per_slot i64_unsigned_abs
  split
  · constructor
    · intro h; cases h
    · intro h; omega
  · constructor
    · intro _; omega
    · intro _; rfl

/-- A fill price is accepted exactly when its distance from the oracle, in floor basis points
    of the oracle price, is within the configured band. Hypotheses: the prices are `u64`
    (their types), so the `· 10⁴` product cannot saturate. -/
theorem validate_exec_price_deviation_ok_iff (e : RiskEngine) (oracle exec : Nat)
    (ho : InU 64 oracle) (hx : InU 64 exec) :
    validate_exec_price_deviation e oracle exec = .ok () ↔
      (u64_abs_diff oracle exec) * 10000 / oracle ≤ e.params.max_exec_deviation_bps := by
  have hd : u64_abs_diff oracle exec < 2 ^ 64 := by
    unfold u64_abs_diff; unfold InU at ho hx; split <;> omega
  have hm : mul_u128 (u64_abs_diff oracle exec) 10000 = u64_abs_diff oracle exec * 10000 := by
    unfold mul_u128 u128_sat_mul satU; split
    · omega
    · split <;> omega
  unfold validate_exec_price_deviation
  dsimp only
  rw [hm]
  split
  · constructor
    · intro h; cases h
    · intro h; omega
  · constructor
    · intro _; omega
    · intro _; rfl

/-- The profit available for warmup is never more than the positive PnL. -/
theorem avail_gross_of_le (e : RiskEngine) (idx : Nat) :
    avail_gross_of e idx ≤ clamp_pos_i128 (acct e idx).pnl := by
  unfold avail_gross_of
  exact u128_sat_sub_le _ _

end ColadaEngine.Percolator
