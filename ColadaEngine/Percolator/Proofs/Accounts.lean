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

end ColadaEngine.Percolator
