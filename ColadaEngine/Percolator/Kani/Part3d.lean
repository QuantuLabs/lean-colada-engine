/-
  Kani harnesses 99–147 (continued): mark settlement and loss settlement on the trading model
  (`Utilities.lean`, `Trading.lean`): harnesses 110, 136, 139.
-/
import ColadaEngine.Percolator.Proofs.Accounts
import ColadaEngine.Percolator.Trading

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator

/-! ## The trading model's slab helpers are the slab helpers -/

theorem tl_acc_eq : Local.acc = acct := by
  funext e i; simp [Local.acc, acct, Array.getD_eq_getD_getElem?]; rfl
theorem tl_setAcc_eq : Local.setAcc = setAcct := by funext e i a; rfl
theorem tl_set_pnl_eq : Local.set_pnl = set_pnl := by
  funext e i p; simp only [Local.set_pnl, set_pnl, Local.modAcc, Local.setAcc, tl_acc_eq, Local.posPart]; rfl
theorem tl_set_capital_eq : Local.set_capital = set_capital := by
  funext e i p; simp only [Local.set_capital, set_capital, Local.modAcc, Local.setAcc, tl_acc_eq]; rfl
theorem tl_is_used_eq : Local.is_used = is_used := by
  funext M e i; simp only [Local.is_used, is_used]
  split
  · rfl
  · simp [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    rw [show i &&& 63 = i % 64 from Nat.and_two_pow_sub_one_eq_mod i 6]
theorem tl_modAcc_eq (e : RiskEngine) (i : Nat) (f : Account → Account) :
    Local.modAcc e i f = setAcct e i (f (acct e i)) := by
  simp only [Local.modAcc, tl_setAcc_eq, tl_acc_eq]

theorem chkI_some_le' {x y : Int} (h : chkI 128 x = some y) : y ≤ I128_MAX := by
  unfold chkI at h
  split at h
  · cases h; unfold I128_MAX; omega
  · cases h

theorem satU_le_max (x : Int) : satU 128 x ≤ U128_MAX := by
  unfold satU U128_MAX; split <;> (try split) <;> omega

/-! ## `settle_mark_to_oracle` (harnesses 110, 136) -/

/-- The two shapes of a successful mark settlement: no position — only the entry price moves;
    otherwise the PnL becomes some `p ≤ i128::MAX` through `set_pnl`, then the entry moves. -/
theorem settle_mark_ok_shape {M : Nat} {e e' : RiskEngine} {idx oracle : Nat}
    (h : Local.settle_mark_to_oracle M e idx oracle = .ok e') :
    is_used M e idx = true ∧
    (e' = setAcct e idx { acct e idx with entry_price := oracle } ∨
     ∃ p : Int, p ≤ I128_MAX ∧
       e' = setAcct (set_pnl e idx p) idx { acct (set_pnl e idx p) idx with entry_price := oracle }) := by
  unfold Local.settle_mark_to_oracle at h
  by_cases hg : (idx ≥ M || !Local.is_used M e idx) = true
  · simp [hg, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  have hu : is_used M e idx = true := by
    rw [← tl_is_used_eq]; simp at hg; exact hg.2
  refine ⟨hu, ?_⟩
  simp only [hg, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure] at h
  by_cases hz : (Local.acc e idx).position_size = 0
  · simp only [hz, ite_true] at h
    cases h
    left; rw [tl_modAcc_eq]
  · simp only [hz, ite_false] at h
    cases hm : Local.mark_pnl_for_position (Local.acc e idx).position_size (Local.acc e idx).entry_price oracle with
    | error err => simp [hm] at h
    | ok mark =>
      simp only [hm] at h
      cases hp : i128_checked_add (Local.acc e idx).pnl mark with
      | none => simp [hp, Local.okOr] at h
      | some p =>
        simp only [hp, Local.okOr] at h
        cases h
        right
        refine ⟨p, chkI_some_le' hp, ?_⟩
        rw [tl_modAcc_eq, tl_set_pnl_eq]

/-- Harness 136 (`kani.rs:7199`), money part. Realizing the mark never moves a token: on
    success the vault, `c_tot` and the insurance fund are unchanged, so conservation holds after
    any mark, for every position, entry and oracle price (Kani: |pos| small, ≤ 4 accounts). -/
theorem settle_mark_frame {M : Nat} {e e' : RiskEngine} {idx oracle : Nat}
    (h : Local.settle_mark_to_oracle M e idx oracle = .ok e') :
    e'.vault = e.vault ∧ e'.c_tot = e.c_tot ∧ e'.insurance_fund = e.insurance_fund := by
  rcases (settle_mark_ok_shape h).2 with h' | ⟨p, _, h'⟩ <;> subst h' <;> exact ⟨rfl, rfl, rfl⟩

theorem settle_mark_conservation {M : Nat} {e e' : RiskEngine} {idx oracle : Nat}
    (h : Local.settle_mark_to_oracle M e idx oracle = .ok e') (hc : Conservation e) :
    Conservation e' := by
  obtain ⟨h1, h2, h3⟩ := settle_mark_frame h
  unfold Conservation at *; rw [h1, h2, h3]; exact hc

/-- Harness 136, aggregate part. After a successful mark every O(1) aggregate is still exact.
    Hypotheses: exact aggregates before; slot in the slab (`RiskEngine.WF`); `hppt`: total
    positive PnL ≤ 2¹²⁷ (beyond it the saturating `set_pnl` can lose track; see Open). -/
theorem settle_mark_aggregates {M : Nat} {e e' : RiskEngine} {idx oracle : Nat}
    (h : Local.settle_mark_to_oracle M e idx oracle = .ok e') (hsz : idx < e.accounts.size)
    (hagg : AggregatesExact M e) (hppt : e.pnl_pos_tot ≤ 2 ^ 127) : AggregatesExact M e' := by
  obtain ⟨hu, hs⟩ := settle_mark_ok_shape h
  rcases hs with h' | ⟨p, hp, h'⟩ <;> subst h'
  · exact setAcct_inert_aggregates hsz hu hagg rfl rfl rfl rfl
  · have hno : e.pnl_pos_tot + clamp_pos_i128 p ≤ U128_MAX := by
      unfold clamp_pos_i128 U128_MAX; unfold I128_MAX at hp; split <;> omega
    have h1 := set_pnl_aggregates hsz hu hagg hno
    have hsz1 : idx < (set_pnl e idx p).accounts.size := by
      show idx < (setAcct _ idx _).accounts.size
      rw [size_setAcct]; exact hsz
    exact setAcct_inert_aggregates hsz1 hu h1 rfl rfl rfl rfl

/-- Harness 110 (`kani.rs:5954`). When realizing the mark would overflow the account's `i128`
    PnL (Kani: PnL `i128::MAX − 1`, position `MAX_POSITION_ABS`, oracle `MAX_ORACLE_PRICE`),
    the settlement fails with `Overflow` and returns no engine: nothing is written. Hypotheses:
    the slot is a used slot below `MAX_ACCOUNTS`, holds a position, the mark itself is computable,
    and adding it to the PnL overflows. -/
theorem settle_mark_overflow {M : Nat} {e : RiskEngine} {idx oracle : Nat} {mark : Int}
    (hM : idx < M) (hu : is_used M e idx = true) (hz : (acct e idx).position_size ≠ 0)
    (hm : Local.mark_pnl_for_position (acct e idx).position_size (acct e idx).entry_price oracle =
      .ok mark)
    (hp : i128_checked_add (acct e idx).pnl mark = none) :
    Local.settle_mark_to_oracle M e idx oracle = .error .Overflow := by
  unfold Local.settle_mark_to_oracle
  have hg : (idx ≥ M || !Local.is_used M e idx) = false := by
    rw [tl_is_used_eq, hu]; simp; omega
  simp only [hg, Bool.false_eq_true, ite_false, bind, Except.bind, pure, Except.pure, tl_acc_eq,
    hz, hm, hp, Local.okOr]

/-! ## `settle_loss_only` (harness 139) -/

/-- What every step of a loss settlement keeps: the vault and insurance are untouched,
    `c_tot` never rises and stays a `u128`, `pnl_pos_tot` stays a `u128`, and the aggregates stay
    exact; the slot stays in the slab. -/
def LossStepInv (M : Nat) (e0 e : RiskEngine) (idx : Nat) : Prop :=
  e.vault = e0.vault ∧ e.insurance_fund = e0.insurance_fund ∧ e.c_tot ≤ e0.c_tot ∧
  e.c_tot ≤ U128_MAX ∧ e.pnl_pos_tot ≤ U128_MAX ∧ AggregatesExact M e ∧
  idx < e.accounts.size ∧ is_used M e idx = true

theorem lossStep_set_pnl {M : Nat} {e0 e : RiskEngine} {idx : Nat} {p : Int}
    (h : LossStepInv M e0 e idx) (hp : p ≤ 0) : LossStepInv M e0 (set_pnl e idx p) idx := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hno : e.pnl_pos_tot + clamp_pos_i128 p ≤ U128_MAX := by
    unfold clamp_pos_i128; split <;> omega
  refine ⟨h1, h2, h3, h4, satU_le_max _, set_pnl_aggregates h7 h8 h6 hno, ?_, h8⟩
  show idx < (setAcct _ idx _).accounts.size
  rw [size_setAcct]; exact h7

theorem lossStep_set_capital_down {M : Nat} {e0 e : RiskEngine} {idx new : Nat}
    (h : LossStepInv M e0 e idx) (hd : new < (acct e idx).capital) :
    LossStepInv M e0 (set_capital e idx new) idx := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hle : (set_capital e idx new).c_tot ≤ e.c_tot := by
    show (if new ≥ (acct e idx).capital then u128_sat_add e.c_tot (new - (acct e idx).capital)
      else u128_sat_sub e.c_tot ((acct e idx).capital - new)) ≤ e.c_tot
    rw [if_neg (by omega)]
    unfold u128_sat_sub satU; split <;> (try split) <;> omega
  refine ⟨h1, h2, Nat.le_trans hle h3, Nat.le_trans hle h4, h5,
    set_capital_aggregates h7 h8 h6 h4 (fun h => absurd h (by omega)), ?_, h8⟩
  show idx < (setAcct _ idx _).accounts.size
  rw [size_setAcct]; exact h7

theorem i128_sat_add_nonpos {a b : Int} (ha : a ≤ 0) (hb : b ≤ -a) : i128_sat_add a b ≤ 0 := by
  unfold i128_sat_add satI; split <;> (try split) <;> omega

theorem u128_as_i128_le (x : Nat) : u128_as_i128 x ≤ x := by
  unfold u128_as_i128 wrapI wrapU
  have hr : ((x : Int) % ((2 ^ 128 : Nat) : Int)).toNat ≤ x := by
    omega
  generalize ((x : Int) % ((2 ^ 128 : Nat) : Int)).toNat = r at *
  dsimp only
  split <;> omega

theorem neg_i128_to_u128_eq {v : Int} (hv : v < 0) (hlo : I128_MIN ≤ v) :
    (neg_i128_to_u128 v : Int) = -v := by
  unfold neg_i128_to_u128
  split
  · rename_i h; subst h; unfold I128_MIN I128_MAX; decide
  · unfold i128_as_u128 wrapU
    have hlt : -v < ((2 ^ 128 : Nat) : Int) := by unfold I128_MIN at hlo; omega
    rw [Int.emod_eq_of_lt (by omega) hlt]
    omega

/-- Harness 139 (`kani.rs:7388`). Settling a loss pays it from the account's own capital and
    writes off the rest: no token enters or leaves the vault, the insurance fund is untouched,
    `c_tot` can only fall, the account ends with `pnl ≥ 0`, and every aggregate stays exact —
    so `vault ≥ c_tot + insurance` is preserved. For every capital and every loss, including a
    loss larger than the capital (Kani: capital < 5·10⁴, loss ≤ 10⁵). Hypotheses: exact
    aggregates, `c_tot` and `pnl_pos_tot` within `u128` and the slot in the slab
    (`RiskEngine.WF`); the account's PnL is an `i128` (`Account.WF`). -/
theorem settle_loss_only_inv {M : Nat} {e e' : RiskEngine} {idx : Nat}
    (h : settle_loss_only M e idx = .ok e') (hsz : idx < e.accounts.size)
    (hagg : AggregatesExact M e) (hct : e.c_tot ≤ U128_MAX) (hppt : e.pnl_pos_tot ≤ U128_MAX)
    (hlo : I128_MIN ≤ (acct e idx).pnl) :
    e'.vault = e.vault ∧ e'.insurance_fund = e.insurance_fund ∧ e'.c_tot ≤ e.c_tot ∧
      AggregatesExact M e' ∧ 0 ≤ (acct e' idx).pnl ∧ (Conservation e → Conservation e') := by
  unfold settle_loss_only at h
  rw [tl_is_used_eq] at h
  cases hu : is_used M e idx with
  | false => simp [hu] at h
  | true =>
  simp only [hu, Bool.not_true, Bool.false_eq_true, ite_false, Except.ok.injEq] at h
  subst h
  have h0 : LossStepInv M e e idx := ⟨rfl, rfl, Nat.le_refl _, hct, hppt, hagg, hsz, hu⟩
  suffices hfin : LossStepInv M e (settleLossCore e idx) idx ∧ 0 ≤ (acct (settleLossCore e idx) idx).pnl by
    obtain ⟨⟨h1, h2, h3, _, _, h6, _, _⟩, hp⟩ := hfin
    refine ⟨h1, h2, h3, h6, hp, fun hc => ?_⟩
    unfold Conservation at *; rw [h1, h2]; omega
  unfold settleLossCore
  simp only [tl_acc_eq, tl_set_pnl_eq]
  by_cases hneg : (acct e idx).pnl < 0
  case neg => rw [if_neg hneg]; exact ⟨h0, by omega⟩
  rw [if_pos hneg]
  have hmid : LossStepInv M e (lossPayStep e idx) idx := by
    unfold lossPayStep
    simp only [tl_acc_eq, tl_set_capital_eq, tl_set_pnl_eq]
    have hneed := neg_i128_to_u128_eq hneg hlo
    generalize hpay : min (neg_i128_to_u128 (acct e idx).pnl) (acct e idx).capital = pay
    have hpay1 : pay ≤ (acct e idx).capital := by rw [← hpay]; exact Nat.min_le_right _ _
    have hpay2 : (pay : Int) ≤ -(acct e idx).pnl := by
      have : pay ≤ neg_i128_to_u128 (acct e idx).pnl := by rw [← hpay]; exact Nat.min_le_left _ _
      omega
    split
    · rename_i hp0
      have hc := lossStep_set_capital_down (new := (acct e idx).capital - pay) h0 (by omega)
      apply lossStep_set_pnl hc
      have := u128_as_i128_le pay
      have hb : u128_as_i128 pay ≤ -(acct e idx).pnl := by omega
      exact i128_sat_add_nonpos (by omega) hb
    · exact h0
  generalize lossPayStep e idx = e2 at hmid ⊢
  split
  · refine ⟨lossStep_set_pnl hmid (Int.le_refl 0), ?_⟩
    rw [show acct (set_pnl e2 idx 0) idx = { acct e2 idx with pnl := 0 } from
      acct_setAcct_self _ idx _ hmid.2.2.2.2.2.2.1]
    exact Int.le_refl 0
  · exact ⟨hmid, by omega⟩

/-! ## Principal protection: a settlement touches one account only (harness 105) -/

/-- Every account other than `idx` is the same in `e'` as in `e`. -/
def OthersFixed (idx : Nat) (e e' : RiskEngine) : Prop := ∀ j, j ≠ idx → Local.acc e' j = Local.acc e j

theorem OthersFixed.refl (idx : Nat) (e : RiskEngine) : OthersFixed idx e e := fun _ _ => rfl

theorem OthersFixed.trans {idx : Nat} {a b c : RiskEngine} (h1 : OthersFixed idx a b)
    (h2 : OthersFixed idx b c) : OthersFixed idx a c := fun j hj => (h2 j hj).trans (h1 j hj)

theorem of_setAcc {idx : Nat} {e X : RiskEngine} {a : Account} (h : OthersFixed idx e X) :
    OthersFixed idx e (Local.setAcc X idx a) := by
  intro j hj
  rw [← h j hj]
  simp [Local.acc, Local.setAcc, Array.getElem?_setIfInBounds, Ne.symm hj]

theorem of_modAcc {idx : Nat} {e X : RiskEngine} {f : Account → Account} (h : OthersFixed idx e X) :
    OthersFixed idx e (Local.modAcc X idx f) := of_setAcc h

theorem of_set_pnl {idx : Nat} {e X : RiskEngine} {p : Int} (h : OthersFixed idx e X) :
    OthersFixed idx e (Local.set_pnl X idx p) :=
  of_modAcc (X := { X with pnl_pos_tot := _ }) (fun j hj => h j hj)

theorem of_set_capital {idx : Nat} {e X : RiskEngine} {c : Nat} (h : OthersFixed idx e X) :
    OthersFixed idx e (Local.set_capital X idx c) :=
  of_modAcc (X := { X with c_tot := _ }) (fun j hj => h j hj)

theorem of_creditInsurance {idx : Nat} {e X : RiskEngine} {p : Nat} (h : OthersFixed idx e X) :
    OthersFixed idx e (Local.creditInsurance X p) := fun j hj => h j hj

theorem of_pay_fee_debt {idx : Nat} {e X : RiskEngine} (h : OthersFixed idx e X) :
    OthersFixed idx e (Local.pay_fee_debt_from_capital X idx) := by
  unfold Local.pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · exact of_modAcc (of_creditInsurance (of_set_capital h))
    · exact h
  · exact h

theorem of_settleLossCore {idx : Nat} {e X : RiskEngine} (h : OthersFixed idx e X) :
    OthersFixed idx e (settleLossCore X idx) := by
  have hl : OthersFixed idx e (lossPayStep X idx) := by
    unfold lossPayStep; dsimp only
    split
    · exact of_set_pnl (of_set_capital h)
    · exact h
  unfold settleLossCore
  split
  · dsimp only
    split
    · exact of_set_pnl hl
    · exact hl
  · exact h

theorem of_warmupConvertCore {idx : Nat} {e X : RiskEngine} (h : OthersFixed idx e X) :
    OthersFixed idx e (warmupConvertCore X idx) := by
  unfold warmupConvertCore
  dsimp only
  split
  · apply of_modAcc
    apply of_modAcc
    split
    · exact of_pay_fee_debt (of_set_capital (of_set_pnl h))
    · exact h
  · exact h

/-- Harness 105 (`kani.rs:5475`). Settling one account's warmup — paying its loss from its own
    capital, writing off what its capital cannot cover, converting its vested profit — never
    changes any OTHER account: no other account's capital, PnL, position or any other field
    moves. One account's insolvency cannot reduce another's principal. For every engine and
    every pair of slots (Kani: two accounts, capital ≤ 10⁴, loss ≤ 2·10⁴). The conservation half
    of the harness is `warmupConvertCore_consAt`/`settleLossCore_consAt` (`Proofs/Trading.lean`). -/
theorem settle_warmup_others_fixed {M : Nat} {e e' : RiskEngine} {idx : Nat}
    (h : settle_warmup_to_capital M e idx = .ok e') : OthersFixed idx e e' := by
  unfold settle_warmup_to_capital at h
  split at h
  · cases h
  · cases h
    exact of_warmupConvertCore (of_settleLossCore (OthersFixed.refl idx e))

/-- Harness 110's inputs do reach the overflow: the mark of a `MAX_POSITION_ABS` long from
    entry 1 to `MAX_ORACLE_PRICE` is computable, and adding it to `i128::MAX − 1` overflows. -/
example : (Local.mark_pnl_for_position 100000000000000000000 1 1000000000000000 >>= fun m =>
    pure (i128_checked_add (I128_MAX - 1) m) : Result (Option Int)) = .ok none := rfl

end ColadaEngine.Percolator.Kani
