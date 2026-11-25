/-
  Kani harnesses 124, 125, 126 (commit step) and 138 (continuation of `Part3R3.lean`): the maintenance-fee margin check
  and `touch_account_full`, about wt/i's model (`Percolator/Trading.lean`, `Local` copies) and
  its step lemmas (`Percolator/Proofs/Trading.lean`). See `docs/scope/r3.md`.
-/
import ColadaEngine.Percolator.Proofs.Trading
import ColadaEngine.Percolator.Kani.Part3e

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator ColadaEngine.Percolator.Local

/-! ## `settle_maintenance_fee` leaves the account above margin or fails (harness 124) -/

/-- Harness 124 (`kani.rs:6632`), Ok half, for every engine, account, slot and price: when
    `settle_maintenance_fee` (`colada.rs:1190`) actually charges a fee (`dt > 0`) and returns Ok,
    an account that holds a position is strictly above maintenance margin AFTER the fee was taken
    from its capital. Kept hypothesis `dt > 0`: Kani's `now_slot ≥ 101 = last_fee_slot + 1`;
    without it the statement is false (see `settle_maintenance_fee_same_slot`). -/
theorem settle_maintenance_fee_ok_above {M : Nat} {e e' : RiskEngine} {i now o paid : Nat}
    (h : Local.settle_maintenance_fee M e i now o = .ok (e', paid))
    (hdt : u64_sat_sub now (Local.acc e i).last_fee_slot ≠ 0)
    (hpos : (Local.acc e' i).position_size ≠ 0) :
    is_above_maintenance_margin_mtm e' (Local.acc e' i) o = true := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · cases h
  · rename_i hm
    simp only [Except.ok.injEq] at h
    rw [h] at hm
    cases hb : is_above_maintenance_margin_mtm e' (Local.acc e' i) o
    · exact absurd ⟨hpos, by simp [hb]⟩ hm
    · rfl

/-- Harness 124 (`kani.rs:6632`), Err half: `Undercollateralized` is returned only for an account
    that holds a position (the fee charge never moves positions), so a flat account can always
    pay its maintenance fee. No hypothesis. -/
theorem settle_maintenance_fee_undercollateralized {M : Nat} {e : RiskEngine} {i now o : Nat}
    (h : Local.settle_maintenance_fee M e i now o = .error .Undercollateralized) :
    (Local.acc e i).position_size ≠ 0 := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  split at h
  · rename_i hm
    have := (maintenanceFeeCharge_samePos (e := e) (i := i) (now := now)
      (dt := u64_sat_sub now (Local.acc e i).last_fee_slot)).pos i
    rw [← this]; exact hm.1
  · cases h

/-- Harness 124 boundary: in the same slot (`dt = 0`, e.g. a second call after `touch_account_full`
    already settled the fee) `settle_maintenance_fee` returns `Ok(0)` and does NOT check margin,
    whatever the account's equity. So an Ok from it is a margin certificate only when `dt > 0`;
    every Rust caller that needs the margin (`touch_account_full`, `colada.rs:2604`) checks it again
    itself. Hypotheses: the slot is in use (else `Unauthorized`). -/
theorem settle_maintenance_fee_same_slot {M : Nat} {e : RiskEngine} {i now o : Nat}
    (hi : i < M) (hu : Local.is_used M e i = true)
    (hdt : u64_sat_sub now (Local.acc e i).last_fee_slot = 0) :
    Local.settle_maintenance_fee M e i now o = .ok (e, 0) := by
  unfold Local.settle_maintenance_fee
  have : ¬ (i ≥ M || !Local.is_used M e i) = true := by simp [hu]; omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h this)]; dsimp only; simp [hdt]

/-! ## `touch_account_full` keeps conservation and leaves the account above margin (harness 138) -/

/-- What a single-account step needs about the touched account `i`: conservation with its capital
    inside `c_tot` (`ConsAt`), its positive PnL inside `pnl_pos_tot`, and its PnL an `i128`. -/
structure TInv (e : RiskEngine) (i : Nat) : Prop where
  cons : ConsAt e i
  pp : posPart (Local.acc e i).pnl ≤ e.pnl_pos_tot
  max : (Local.acc e i).pnl ≤ I128_MAX

theorem posPart_le_max {p : Int} (hp : p ≤ I128_MAX) : (posPart p : Int) ≤ I128_MAX := by
  have : (0 : Int) ≤ I128_MAX := by unfold I128_MAX; decide
  unfold posPart; split <;> omega

theorem two_i128_le_u128 : 2 * I128_MAX + 1 ≤ ((2 ^ 128 - 1 : Nat) : Int) := by
  unfold I128_MAX; decide

theorem chkI_le {x y : Int} (h : chkI 128 x = some y) : y ≤ I128_MAX := by
  unfold chkI at h; split at h
  · rename_i hc; cases h; unfold I128_MAX; omega
  · cases h

theorem set_pnl_pp {e : RiskEngine} {i : Nat} {p : Int}
    (hold : posPart (Local.acc e i).pnl ≤ e.pnl_pos_tot) (hom : (Local.acc e i).pnl ≤ I128_MAX)
    (hp : p ≤ I128_MAX) :
    posPart (Local.acc (Local.set_pnl e i p) i).pnl ≤ (Local.set_pnl e i p).pnl_pos_tot := by
  have hn := posPart_le_max hp
  have ho := posPart_le_max hom
  have hK := two_i128_le_u128
  generalize hX : u128_sat_sub (u128_sat_add e.pnl_pos_tot (posPart p)) (posPart (Local.acc e i).pnl) = X
  have key : Local.set_pnl e i p =
      Local.modAcc { e with pnl_pos_tot := X } i (fun a => { a with pnl := p }) := by
    rw [← hX]; rfl
  have hacc : Local.acc { e with pnl_pos_tot := X } i = Local.acc e i := rfl
  have hsz : ({ e with pnl_pos_tot := X } : RiskEngine).accounts.size = e.accounts.size := rfl
  rw [key, acc_modAcc, hacc, hsz, modAcc_pnl_pos_tot]
  have hs : u128_sat_add e.pnl_pos_tot (posPart p) < 2 ^ 128 := u128_sat_add_lt
  rw [u128_sat_sub_spec hs] at hX
  have hsat : u128_sat_add e.pnl_pos_tot (posPart p) =
      min (e.pnl_pos_tot + posPart p) (2 ^ 128 - 1) := by
    unfold u128_sat_add satU
    generalize (2 ^ 128 - 1 : Nat) = K
    split
    · omega
    · split <;> omega
  rw [hsat] at hX
  simp only
  generalize (2 ^ 128 - 1 : Nat) = K at hK hX
  split
  · simp only; omega
  · rename_i hb
    by_cases hi : i < e.accounts.size
    · exact absurd (by simp [hi]) hb
    · have : Local.acc e i = empty_account := acc_oob hi
      rw [this]
      have : posPart empty_account.pnl = 0 := rfl
      omega

theorem set_pnl_tinv {e : RiskEngine} {i : Nat} {p : Int} (h : TInv e i) (hp : p ≤ I128_MAX) :
    TInv (Local.set_pnl e i p) i := by
  refine ⟨set_pnl_consAt h.cons, set_pnl_pp h.pp h.max hp, ?_⟩
  unfold Local.set_pnl; dsimp only; rw [acc_modAcc]
  split
  · exact hp
  · exact h.max

theorem modAcc_tinv {e : RiskEngine} {i : Nat} {f : Account → Account}
    (hc : ∀ a, (f a).capital = a.capital) (hq : ∀ a, (f a).pnl = a.pnl) (h : TInv e i) :
    TInv (Local.modAcc e i f) i := by
  have hp : (Local.acc (Local.modAcc e i f) i).pnl = (Local.acc e i).pnl := by
    rw [acc_modAcc]; split
    · exact hq _
    · rfl
  refine ⟨modAcc_consAt hc h.cons, ?_, ?_⟩
  · rw [hp]; simpa using h.pp
  · rw [hp]; exact h.max

theorem fundingPayStep_tinv {e e' : RiskEngine} {i : Nat} {d : Int}
    (h : Local.fundingPayStep e i d = .ok e') (hi : TInv e i) : TInv e' i := by
  unfold Local.fundingPayStep at h
  split at h
  · simp only [ex_bind_ok] at h
    obtain ⟨_, _, h⟩ := h
    split at h
    all_goals (simp only [ex_bind_ok, ex_pure_ok] at h)
    · obtain ⟨_, _, _, _, np, hnp, rfl⟩ := h
      unfold okOr at hnp; split at hnp
      · cases hnp; rename_i hc; exact set_pnl_tinv hi (chkI_le hc)
      · cases hnp
    · obtain ⟨_, _, np, hnp, rfl⟩ := h
      unfold okOr at hnp; split at hnp
      · cases hnp; rename_i hc; exact set_pnl_tinv hi (chkI_le hc)
      · cases hnp
  · simp only [ex_pure_ok] at h; subst h; exact hi

theorem touch_account_tinv {M : Nat} {e e' : RiskEngine} {i : Nat}
    (h : Local.touch_account M e i = .ok e') (hi : TInv e i) : TInv e' i := by
  unfold Local.touch_account at h
  split at h
  · cases h
  unfold Local.settle_account_funding at h
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, e1, h1, rfl⟩ := h
  exact modAcc_tinv (fun _ => rfl) (fun _ => rfl) (fundingPayStep_tinv h1 hi)

theorem settle_mark_tinv {M : Nat} {e e' : RiskEngine} {i o : Nat}
    (h : Local.settle_mark_to_oracle M e i o = .ok e') (hi : TInv e i) : TInv e' i := by
  unfold Local.settle_mark_to_oracle at h
  split at h
  · cases h
  split at h
  · cases h; exact modAcc_tinv (fun _ => rfl) (fun _ => rfl) hi
  simp only [ex_bind_ok, ex_pure_ok] at h
  obtain ⟨_, _, np, hnp, rfl⟩ := h
  unfold okOr at hnp; split at hnp
  · cases hnp; rename_i hc
    exact modAcc_tinv (fun _ => rfl) (fun _ => rfl) (set_pnl_tinv hi (chkI_le hc))
  · cases hnp

theorem restartWarmupIf_tinv {M : Nat} {e e' : RiskEngine} {i : Nat} {b : Bool}
    (h : Local.restartWarmupIf M e i b = .ok e') (hi : TInv e i) : TInv e' i := by
  unfold Local.restartWarmupIf at h
  split at h
  · unfold Local.update_warmup_slope at h
    split at h
    · cases h
    · cases h; exact modAcc_tinv (fun _ => rfl) (fun _ => rfl) hi
  · cases h; exact hi

theorem pnl_modAcc_of {e : RiskEngine} {i j : Nat} {f : Account → Account}
    (hq : ∀ a, (f a).pnl = a.pnl) : (Local.acc (Local.modAcc e i f) j).pnl = (Local.acc e j).pnl := by
  rw [acc_modAcc]; split
  · rename_i h; obtain ⟨rfl, _⟩ := h; exact hq _
  · rfl

theorem tinv_of {e e' : RiskEngine} {i : Nat} (h : TInv e i) (hc : ConsAt e' i)
    (hp : (Local.acc e' i).pnl = (Local.acc e i).pnl) (hq : e'.pnl_pos_tot = e.pnl_pos_tot) :
    TInv e' i := ⟨hc, by rw [hp, hq]; exact h.pp, by rw [hp]; exact h.max⟩

/-- Moving `pay ≤ capital` from an account's capital into the insurance fund keeps `ConsAt`. -/
theorem capital_to_insurance_consAt {e : RiskEngine} {i pay : Nat} (h : ConsAt e i)
    (hpl : pay ≤ (Local.acc e i).capital) :
    ConsAt (creditInsurance (Local.set_capital e i (u128_sat_sub (Local.acc e i).capital pay)) pay) i := by
  have hcap := h.cap
  have hc := h.cons
  have hct : e.c_tot < 2 ^ 128 := by have := h.vault; omega
  have hcl : (Local.acc e i).capital < 2 ^ 128 := by omega
  rw [u128_sat_sub_spec hcl]
  obtain ⟨s1, s2, s3⟩ := set_capital_spec (c := (Local.acc e i).capital - pay) hcap (by omega) hct
  have hb := @creditInsurance_balance (Local.set_capital e i ((Local.acc e i).capital - pay)) pay
  refine ⟨?_, ?_, ?_⟩
  · simp only [creditInsurance_c_tot, creditInsurance_vault, set_capital_vault,
      set_capital_insurance] at hb ⊢
    omega
  · simp only [creditInsurance_c_tot, creditInsurance_acc]; exact s2
  · simpa using h.vault

theorem maintenanceFeeCharge_tinv {e : RiskEngine} {i now dt : Nat} (h : TInv e i) :
    TInv (maintenanceFeeCharge e i now dt).1 i := by
  unfold maintenanceFeeCharge; dsimp only
  have h1 := modAcc_tinv (e := e) (i := i) (f := fun a => { a with last_fee_slot := now, fee_credits := i128_sat_sub a.fee_credits (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) (fun _ => rfl) (fun _ => rfl) h
  generalize (Local.modAcc e i fun a => { a with last_fee_slot := now, fee_credits := i128_sat_sub a.fee_credits (u128_as_i128 (u128_sat_mul e.params.maintenance_fee_per_slot dt)) }) = e1 at h1 ⊢
  split
  · dsimp only
    have hpl : min (neg_i128_to_u128 (Local.acc e1 i).fee_credits) (Local.acc e1 i).capital ≤
        (Local.acc e1 i).capital := Nat.min_le_right _ _
    generalize min (neg_i128_to_u128 (Local.acc e1 i).fee_credits) (Local.acc e1 i).capital = pay at *
    have c2 := capital_to_insurance_consAt h1.cons hpl
    refine tinv_of h1 (modAcc_consAt (fun _ => rfl) c2) ?_ ?_
    · rw [pnl_modAcc_of (f := fun a => { a with fee_credits := i128_sat_add a.fee_credits (u128_as_i128 pay) }) (fun _ => rfl), creditInsurance_acc, set_capital_pnl]
    · rfl
  · exact h1

theorem settle_maintenance_fee_tinv {M : Nat} {e e' : RiskEngine} {i now o paid : Nat}
    (h : Local.settle_maintenance_fee M e i now o = .ok (e', paid)) (hi : TInv e i) : TInv e' i := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; exact hi
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have t := maintenanceFeeCharge_tinv (now := now)
      (dt := u64_sat_sub now (Local.acc e i).last_fee_slot) hi
    rw [h] at t; exact t

/-- Harness 138 (`kani.rs:7327`), for every engine, account, slot and oracle price. A successful
    `touch_account_full` (`colada.rs:2604`: funding, mark-to-oracle, warmup restart, maintenance
    fee, loss settlement, profit conversion at the haircut, fee-debt sweep) never lets the
    obligations outgrow the vault: `c_tot + insurance ≤ vault` still holds, the account's capital
    is still inside `c_tot`, and — the final check — an account left with a position is strictly
    above maintenance margin. Hypotheses (`TInv e i`), each part of Kani's `canonical_inv`:
    conservation with the account's capital inside `c_tot` (`inv_accounting` + `inv_aggregates`),
    its positive PnL inside `pnl_pos_tot` (`inv_aggregates`), its PnL an `i128` (type), vault a
    `u128` (type). -/
theorem touch_account_full_preserves {M : Nat} {e e' : RiskEngine} {i now o : Nat}
    (h : Local.touch_account_full M e i now o = .ok e') (hi : TInv e i) :
    ConsAt e' i ∧ ((Local.acc e' i).position_size ≠ 0 →
      is_above_maintenance_margin_mtm e' (Local.acc e' i) o = true) := by
  unfold Local.touch_account_full at h
  simp only [ex_bind_ok] at h
  obtain ⟨e1, h1, e2, h2, e3, h3, e4, h4, ⟨e5, p5⟩, h5, e6, h6, h⟩ := h
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  cases h1
  have t1 : TInv { e with current_slot := now } i :=
    ⟨⟨hi.cons.cons, hi.cons.cap, hi.cons.vault⟩, hi.pp, hi.max⟩
  have t5 := settle_maintenance_fee_tinv h5 (restartWarmupIf_tinv h4
    (settle_mark_tinv h3 (touch_account_tinv h2 t1)))
  have c6 : ConsAt e6 i := by
    rw [settle_warmup_to_capital_eq h6]
    exact warmupConvertCore_consAt (settleLossCore_consAt t5.cons) (settleLossCore_pp t5.pp)
  have c7 := pay_fee_debt_consAt (i := i) c6
  split at h
  · split at h
    · cases h
    · rename_i hp hm
      simp only [ex_pure_ok] at h; subst h
      refine ⟨c7, fun _ => ?_⟩
      simpa using hm
  · rename_i hp
    simp only [ex_pure_ok] at h; subst h
    exact ⟨c7, fun h' => absurd h' hp⟩

/-! ## Maintenance fee never mints credits (harness 125, settle half) -/

theorem u128_as_i128_small {x : Nat} (h : x < 2 ^ 127) : u128_as_i128 x = x := by
  unfold u128_as_i128 wrapI wrapU
  have hr : ((x : Int) % ((2 ^ 128 : Nat) : Int)).toNat = x := by omega
  rw [hr]; dsimp only
  split <;> omega

theorem neg_i128_to_u128_le {v : Int} (hv : v < 0) (hlo : I128_MIN ≤ v) :
    (neg_i128_to_u128 v : Int) ≤ -v := by
  unfold neg_i128_to_u128
  split
  · rename_i h; subst h; unfold I128_MAX I128_MIN; decide
  · unfold i128_as_u128 wrapU I128_MIN at *
    have : (-v) % ((2 ^ 128 : Nat) : Int) = -v := by omega
    rw [this]; omega

theorem satI_nonpos {x : Int} (h : x ≤ 0) : satI 128 x ≤ 0 := by
  unfold satI; split
  · omega
  · split <;> omega

theorem satI_sub_le {a b : Int} (hb : 0 ≤ b) (hlo : I128_MIN ≤ a) : satI 128 (a - b) ≤ a := by
  unfold satI; unfold I128_MIN at hlo; split
  · omega
  · split <;> omega

theorem satI_ge_min (x : Int) : I128_MIN ≤ satI 128 x := by
  unfold satI I128_MIN; split
  · omega
  · split <;> omega

theorem maintenanceFeeCharge_no_mint {e : RiskEngine} {i now dt : Nat} (hi : i < e.accounts.size)
    (hlo : I128_MIN ≤ (acc e i).fee_credits)
    (hdue : u128_sat_mul e.params.maintenance_fee_per_slot dt < 2 ^ 127) :
    (acc (maintenanceFeeCharge e i now dt).1 i).fee_credits ≤ max (acc e i).fee_credits 0 := by
  unfold maintenanceFeeCharge; dsimp only
  generalize hd : u128_sat_mul e.params.maintenance_fee_per_slot dt = due at hdue
  have hc : u128_as_i128 due = due := u128_as_i128_small hdue
  have h1 : (acc (modAcc e i fun a => { a with last_fee_slot := now, fee_credits := i128_sat_sub a.fee_credits (u128_as_i128 due) }) i).fee_credits = i128_sat_sub (acc e i).fee_credits due := by
    rw [acc_modAcc, if_pos ⟨rfl, hi⟩, hc]
  have hsz : (modAcc e i fun a => { a with last_fee_slot := now, fee_credits := i128_sat_sub a.fee_credits (u128_as_i128 due) }).accounts.size = e.accounts.size := by simp
  generalize (modAcc e i fun a => { a with last_fee_slot := now, fee_credits := i128_sat_sub a.fee_credits (u128_as_i128 due) }) = e1 at h1 hsz ⊢
  have hle : i128_sat_sub (acc e i).fee_credits due ≤ (acc e i).fee_credits := by
    unfold i128_sat_sub; exact satI_sub_le (by omega) hlo
  split
  · rename_i hneg
    dsimp only
    have hlo1 : I128_MIN ≤ (acc e1 i).fee_credits := by rw [h1]; exact satI_ge_min _
    have hpay : ((min (neg_i128_to_u128 (acc e1 i).fee_credits) (acc e1 i).capital : Nat) : Int) ≤
        -(acc e1 i).fee_credits := by
      have := neg_i128_to_u128_le hneg hlo1; omega
    generalize min (neg_i128_to_u128 (acc e1 i).fee_credits) (acc e1 i).capital = pay at hpay ⊢
    have hc2 := u128_as_i128_le_self pay
    have hx := satI_nonpos (x := (acc e1 i).fee_credits + u128_as_i128 pay) (by omega)
    rw [acc_modAcc]; split
    · dsimp only
      rw [creditInsurance_acc, fee_credits_set_capital]
      unfold i128_sat_add; omega
    · rw [creditInsurance_acc, fee_credits_set_capital]; omega
  · rename_i hnn
    dsimp only
    rw [h1] at hnn ⊢; omega

/-- Harness 125 (`kani.rs:6701`), settle half, for every engine, account, slot, price and fee
    rate: `settle_maintenance_fee` never mints fee credits — afterwards the account holds at most
    what it held before, or 0 if it was in debt (paying a debt from capital raises credits toward
    0, never above). Kept hypotheses: the slot index is inside the slab (`RiskEngine.WF`:
    `accounts.size = MAX_ACCOUNTS`, and Ok implies `idx < MAX_ACCOUNTS`); `fee_credits` is an
    `i128` (type); and `due = rate · dt < 2^127` — WITHOUT it the statement is false: the
    wrapping cast `due as i128` (`colada.rs:1218`) turns the charge into a credit (Finding G1). -/
theorem settle_maintenance_fee_no_mint {M : Nat} {e e' : RiskEngine} {i now o paid : Nat}
    (h : Local.settle_maintenance_fee M e i now o = .ok (e', paid))
    (hi : i < e.accounts.size) (hlo : I128_MIN ≤ (acc e i).fee_credits)
    (hdue : u128_sat_mul e.params.maintenance_fee_per_slot
      (u64_sat_sub now (acc e i).last_fee_slot) < 2 ^ 127) :
    (acc e' i).fee_credits ≤ max (acc e i).fee_credits 0 := by
  unfold Local.settle_maintenance_fee at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; rw [← h.1]; omega
  split at h
  · cases h
  · simp only [Except.ok.injEq] at h
    have t := maintenanceFeeCharge_no_mint (now := now) hi hlo hdue
    rw [h] at t; exact t

/-! ## The trade's fee credit never goes negative or wraps (harness 126, commit step) -/

/-- The trading fee always fits `i128` (`(u128 + 9 999) / 10 000 < 2^127`), so the
    `fee as i128` cast at `colada.rs:3355` never wraps. No hypothesis. -/
theorem tradeFee_lt {bps p fee : Nat} {x : Int} (h : tradeFee bps p x = .ok fee) : fee < 2 ^ 127 := by
  unfold tradeFee at h
  dsimp only at h
  split at h
  · simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
    obtain ⟨v, hv, rfl⟩ := h
    unfold u128_checked_add chkU at hv
    split at hv
    · cases hv; rename_i hc; omega
    · cases hv
  · simp only [ex_pure_ok] at h; omega

/-- Harness 126 (`kani.rs:6766`), commit step, for every trade and every prior credit balance:
    the trade's fee credit is never negative and never wraps — the user's `fee_credits` after
    `tradeCommit` (`colada.rs:3350–3360`, `saturating_add(fee as i128)`) is at least what it was and
    at most `i128::MAX`. Kept hypotheses: user ≠ LP and the user slot inside the slab (both from
    `tradeChecks`: one account is an LP, the other a user; `accounts.size = MAX_ACCOUNTS` by WF), and
    `fee < 2^127` (always, `tradeFee_lt`), and the prior balance an `i128` (type). -/
theorem tradeCommit_fee_credits {e e' : RiskEngine} {l u o fee : Nat} {ou ol : Int} {g : TradeLegs}
    (hul : u ≠ l) (hu : u < e.accounts.size) (hf : fee < 2 ^ 127)
    (hfc : (acc e u).fee_credits ≤ I128_MAX)
    (h : tradeCommit e l u o fee ou ol g = .ok e') :
    (acc e u).fee_credits ≤ (acc e' u).fee_credits ∧ (acc e' u).fee_credits ≤ I128_MAX := by
  unfold tradeCommit at h
  simp only [ex_bind_ok, okOr_ok, ex_pure_ok] at h
  obtain ⟨oi, _, net, _, sa, _, rfl⟩ := h
  show (acc e u).fee_credits ≤ (acc (setAcc (setAcc e u _) l _) u).fee_credits ∧
    (acc (setAcc (setAcc e u _) l _) u).fee_credits ≤ I128_MAX
  rw [acc_setAcc_ne (Ne.symm hul), acc_setAcc_self hu]
  dsimp only
  rw [u128_as_i128_small hf]
  unfold i128_sat_add satI I128_MAX at *
  simp only [show (128 - 1 : Nat) = 127 from rfl]
  constructor
  · split
    · omega
    · split <;> omega
  · split
    · omega
    · split <;> omega

end ColadaEngine.Percolator.Kani
