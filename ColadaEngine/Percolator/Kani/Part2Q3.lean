/-
  `percolator/tests/kani.rs` harnesses 76 and 83 (the canonical invariant for a new engine and
  after a withdrawal commit), restated for every engine state, every `MAX_ACCOUNTS` and every value,
  about the executable model (`RiskEngine.new`, `withdrawCommit` in `Vault.lean`).
-/
import ColadaEngine.Percolator.Vault
import ColadaEngine.Percolator.Proofs.Accounts

namespace ColadaEngine.Percolator

/-! ## The canonical invariant of `kani.rs` -/

/-- `kani.rs:257` `inv_structural` S0 and S4: `params.max_accounts = MAX_ACCOUNTS` and the three
    crank cursors inside the slab. (S1–S3, the used count and the free list, are in `SlabInv`.) -/
def CrankBounds (M : Nat) (e : RiskEngine) : Prop :=
  e.params.max_accounts = M ∧ e.crank_cursor < M ∧ e.gc_cursor < M ∧ e.liq_cursor < M

/-- `kani.rs:441` `canonical_inv` = structural ∧ aggregates ∧ accounting ∧ per-account.
    `SlabInv` carries S1–S3, the aggregates (exact, unsaturated sums, plus the LP aggregates Kani
    does not check) and the accounting part `vault ≥ c_tot + insurance` (`inv_accounting`,
    `kani.rs:338`, is `signed_residual(..).0`, i.e. exactly that inequality). -/
def CanonInv (M : Nat) (e : RiskEngine) : Prop :=
  SlabInv M e ∧ CrankBounds M e ∧ PerAccountInv M e

/-! ## Harness 76: `proof_inv_holds_for_new_engine` (kani.rs:3828) -/

theorem as_u64_small {x : Nat} (h : x ≤ U16_MAX) : as_u64 x = x := by
  unfold as_u64 wrapU; unfold Percolator.U16_MAX at h
  exact Nat.mod_eq_of_lt (by omega)

/-- `colada.rs:679` (`sanitize_params`): the stored account cap is `min(requested, MAX_ACCOUNTS)`. -/
theorem new_max_accounts {M : Nat} {params : RiskParams} {e : RiskEngine} (hM : M ≤ U16_MAX)
    (h : RiskEngine.new M params = some e) : e.params.max_accounts = min params.max_accounts M := by
  unfold RiskEngine.new sanitize_params at h
  split at h
  · cases h
  split at h
  · cases h
  simp only [Option.map_some, Option.some.injEq] at h
  subst h
  dsimp only
  rw [as_u64_small hM]
  split <;> rfl

/-- **A fresh engine satisfies the whole canonical invariant**: no account, no money, every slot
    on the free list, cursors at 0, and the stored account cap equal to `MAX_ACCOUNTS`.
    Hypotheses: `0 < MAX_ACCOUNTS ≤ u16::MAX` (`colada.rs:41`, 4/64/4096); the requested
    `params.max_accounts ≥ MAX_ACCOUNTS` — this one is NOT an engine precondition, it is what S0
    of `canonical_inv` needs (Kani's `test_params` sets it to `MAX_ACCOUNTS`); without it S0 is
    false (`new_canonical_s0_false`). -/
theorem new_canon_inv {M : Nat} {params : RiskParams} {e : RiskEngine} (hM0 : 0 < M)
    (hM : M ≤ U16_MAX) (hmax : M ≤ params.max_accounts)
    (h : RiskEngine.new M params = some e) : CanonInv M e := by
  refine ⟨new_inv hM0 hM h, ⟨?_, ?_⟩, ?_⟩
  · rw [new_max_accounts hM h]; exact Nat.min_eq_right hmax
  · unfold RiskEngine.new at h
    cases hp : sanitize_params M params with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨hM0, hM0, hM0⟩
  · exact new_PAI h

/-- **S0 of `canonical_inv` is not an engine invariant**: a fresh engine built with a smaller
    account cap (allowed: `colada.rs:679` clamps with `min`) violates it from slot 0. -/
theorem new_canonical_s0_false {M : Nat} {params : RiskParams} {e : RiskEngine}
    (hM : M ≤ U16_MAX) (hlt : params.max_accounts < M)
    (h : RiskEngine.new M params = some e) : ¬ CrankBounds M e := by
  intro ⟨h0, _⟩
  rw [new_max_accounts hM h] at h0
  omega

/-! ## Harness 83: `proof_withdraw_preserves_inv` (kani.rs:4137) -/

theorem acc_eq_acct (e : RiskEngine) (i : Nat) : Local.acc e i = acct e i := by
  unfold Local.acc acct
  rw [Array.getD_eq_getD_getElem?]; rfl

/-- wt/i's local copy of `is_used` (`colada.rs:836`) is wt/g's. -/
theorem local_is_used_eq (M : Nat) (e : RiskEngine) (i : Nat) : Local.is_used M e i = is_used M e i := by
  unfold Local.is_used is_used
  have h63 : i &&& 63 = i % 64 := Nat.and_two_pow_sub_one_eq_mod i 6
  have h6 : i >>> 6 = i / 64 := Nat.shiftRight_eq_div_pow i 6
  simp only [h63, h6, Nat.and_one_is_mod]

/-- wt/i's local copy of `set_capital` (`colada.rs:909`), the one `withdrawCommit` calls, is
    wt/g's `set_capital`. -/
theorem local_set_capital_eq (e : RiskEngine) (i c : Nat) :
    Local.set_capital e i c = Percolator.set_capital e i c := by
  unfold Local.set_capital Percolator.set_capital Local.modAcc Local.setAcc setAcct
  simp only [acc_eq_acct]

/-- The committed state of a successful `withdrawCommit`: capital lowered by `amount`, vault
    lowered by `amount`, nothing else. -/
theorem withdrawCommit_eq {e e' : RiskEngine} {idx amount o : Nat}
    (h : withdrawCommit e idx amount o = .ok e') :
    amount ≤ (acct e idx).capital ∧
    e' = { Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount) with
            vault := sub_u128 e.vault amount } := by
  unfold withdrawCommit at h
  dsimp only at h
  split at h
  · cases h
  rename_i h1
  split at h
  · cases h
  split at h
  · cases h
  cases h
  rw [acc_eq_acct] at h1
  refine ⟨by omega, ?_⟩
  simp only [acc_eq_acct, local_set_capital_eq]
  rfl

theorem acct_set_capital_fields {e : RiskEngine} {idx new i : Nat} (hsz : idx < e.accounts.size) :
    (acct (Percolator.set_capital e idx new) i).reserved_pnl = (acct e i).reserved_pnl ∧
    (acct (Percolator.set_capital e idx new) i).pnl = (acct e i).pnl ∧
    (acct (Percolator.set_capital e idx new) i).position_size = (acct e i).position_size ∧
    (acct (Percolator.set_capital e idx new) i).warmup_slope_per_step = (acct e i).warmup_slope_per_step := by
  unfold Percolator.set_capital
  dsimp only
  rw [acct_setAcct _ idx i _ (by exact hsz)]
  by_cases hi : i = idx
  · subst hi; simp only [ite_true]; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [hi, ite_false]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **A withdrawal commit keeps the whole canonical invariant and moves the money it says**:
    the account's capital and the vault each drop by exactly `amount`, so
    `vault ≥ c_tot + insurance` survives, aggregates stay exact, the free list and cursors are
    untouched and no per-account field but capital moves. Hypotheses: the invariant holds on the
    settled state; the slot is used (`withdraw` refuses an unused slot with `AccountNotFound`,
    `colada.rs:2770`, before settling). -/
theorem withdrawCommit_canon {M : Nat} {e e' : RiskEngine} {idx amount o : Nat}
    (hinv : CanonInv M e) (hu : is_used M e idx = true)
    (h : withdrawCommit e idx amount o = .ok e') :
    CanonInv M e' ∧ (acct e' idx).capital + amount = (acct e idx).capital ∧
    e'.vault + amount = e.vault ∧ e'.c_tot + amount = e.c_tot ∧
    e'.insurance_fund = e.insurance_fund := by
  obtain ⟨⟨ha, hc, hf, hs, hus, hnf, hvm⟩, hcb, hpa⟩ := hinv
  obtain ⟨hle, rfl⟩ := withdrawCommit_eq h
  have hct : e.c_tot ≤ U128_MAX := by unfold Conservation at hc; omega
  have hcv : e.c_tot + e.insurance_fund.balance ≤ e.vault := hc
  have hsz : idx < e.accounts.size := hs ▸ is_used_lt hu
  have hcap := cap_le_c_tot ha hu
  have hcap' : (acct e idx).capital ≤ U128_MAX := Nat.le_trans hcap hct
  have hnew : sub_u128 (acct e idx).capital amount = (acct e idx).capital - amount := by
    unfold sub_u128; exact u128_sat_sub_eq hcap'
  have hagg := set_capital_aggregates (new := sub_u128 (acct e idx).capital amount) hsz hu ha hct
    (fun h0 => by rw [hnew] at h0 ⊢; omega)
  have hctot : (Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount)).c_tot = e.c_tot - amount := by
    rw [hnew]
    show (if (acct e idx).capital - amount ≥ (acct e idx).capital
      then u128_sat_add e.c_tot ((acct e idx).capital - amount - (acct e idx).capital)
      else u128_sat_sub e.c_tot ((acct e idx).capital - ((acct e idx).capital - amount))) = _
    split
    · rw [u128_sat_add_eq (by omega)]; omega
    · rw [u128_sat_sub_eq hct]; omega
  have hvault : sub_u128 e.vault amount = e.vault - amount := by
    unfold sub_u128; exact u128_sat_sub_eq hvm
  have hcapnew : (acct (Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount)) idx).capital =
      (acct e idx).capital - amount := by
    rw [acct_set_capital e idx _ hsz, hnew]
  refine ⟨⟨⟨hagg, ?_, ?_, ?_, hus, hnf, ?_⟩, hcb, ?_⟩, ?_, ?_, ?_, rfl⟩
  · unfold Conservation at *
    show (Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount)).c_tot + (Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount)).insurance_fund.balance ≤ sub_u128 e.vault amount
    rw [hctot, hvault]
    show e.c_tot - amount + e.insurance_fund.balance ≤ e.vault - amount
    omega
  · obtain ⟨l, h1, h2, h3, h4⟩ := hf
    exact ⟨l, h1, h2, h3, h4⟩
  · show (setAcct _ idx _).accounts.size = M; rw [setAcct_size]; exact hs
  · show sub_u128 e.vault amount ≤ U128_MAX; rw [hvault]; omega
  · intro i hi
    obtain ⟨r, p, q, w⟩ := acct_set_capital_fields (i := i) (new := sub_u128 (acct e idx).capital amount) hsz
    show PerAcct (acct (Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount)) i)
    unfold PerAcct
    show (acct (Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount)) i).reserved_pnl ≤ clamp_pos_i128 (acct (Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount)) i).pnl ∧
      (acct (Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount)) i).pnl ≠ I128_MIN ∧ (acct (Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount)) i).position_size ≠ I128_MIN ∧
      (acct (Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount)) i).warmup_slope_per_step ≠ U128_MAX
    rw [r, p, q, w]
    exact hpa i hi
  · show (acct (Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount)) idx).capital + amount = (acct e idx).capital
    rw [hcapnew]; omega
  · show sub_u128 e.vault amount + amount = e.vault
    rw [hvault]; omega
  · show (Percolator.set_capital e idx (sub_u128 (acct e idx).capital amount)).c_tot + amount = e.c_tot
    rw [hctot]; omega

end ColadaEngine.Percolator
