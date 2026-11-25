/-
  Kani harnesses 99–147 (continued): funding settlement `touch_account`
  (harnesses 109, 137), for every engine, position and index move.
-/
import ColadaEngine.Percolator.Proofs.Accounts
import ColadaEngine.Percolator.Funding

namespace ColadaEngine.Percolator.Kani

open ColadaEngine.Percolator

/-- The funding model (`Funding.lean`) calls local copies of the slab helpers; they are the
    same functions as the ones the aggregate lemmas are about. -/
theorem local_set_pnl_eq : KeeperLocal.set_pnl = set_pnl := rfl
theorem local_setAcct_eq : KeeperLocal.setAcct = setAcct := rfl
theorem local_acct_eq : KeeperLocal.acct = acct := rfl
theorem local_is_used_eq : KeeperLocal.is_used = is_used := rfl

theorem chkI_some_le {x y : Int} (h : chkI 128 x = some y) : y = x ∧ y ≤ I128_MAX := by
  unfold chkI at h
  split at h
  · rename_i hc; cases h; refine ⟨rfl, ?_⟩; unfold I128_MAX; omega
  · cases h

/-- What a successful `touch_account` does: either nothing to the money (no index move or no
    position) and only the index snapshot is written, or the account's PnL is replaced by
    `pnl − payment` through `set_pnl` and then the snapshot is written. -/
theorem touch_account_ok_shape {M : Nat} {e e' : RiskEngine} {idx : Nat}
    (h : touch_account M e idx = .ok e') :
    is_used M e idx = true ∧
    ((e' = setAcct e idx { acct e idx with funding_index := e.funding_index_qpb_e6 }) ∨
     (∃ p : Int, p ≤ I128_MAX ∧
       e' = setAcct (set_pnl e idx p) idx
         { acct (set_pnl e idx p) idx with funding_index := e.funding_index_qpb_e6 })) := by
  unfold touch_account at h
  split at h
  · cases h
  rename_i hu
  refine ⟨by simpa [local_is_used_eq] using hu, ?_⟩
  unfold settle_account_funding at h
  dsimp only at h
  cases hd : i128_checked_sub e.funding_index_qpb_e6 (KeeperLocal.acct e idx).funding_index with
  | none => simp [hd] at h
  | some d =>
    simp only [hd] at h
    by_cases hc : d ≠ 0 ∧ (KeeperLocal.acct e idx).position_size ≠ 0
    · rw [if_pos hc] at h
      cases hf : funding_payment (KeeperLocal.acct e idx).position_size d with
      | none => simp [hf] at h
      | some pay =>
        cases hp : i128_checked_sub (KeeperLocal.acct e idx).pnl pay with
        | none => simp [hf, hp] at h
        | some p =>
          simp only [hf, hp, Except.ok.injEq] at h
          subst h
          exact Or.inr ⟨p, (chkI_some_le hp).2, rfl⟩
    · rw [if_neg hc] at h
      simp only [Except.ok.injEq] at h
      subst h
      exact Or.inl rfl

/-- Harness 137 (`kani.rs:7264`), money part. Settling funding never moves a token: on success
    the vault, `c_tot` and the insurance fund are exactly as before, so `vault ≥ c_tot + insurance`
    is preserved — for every position, index move and PnL (Kani: |pos| ≤ 500, |ΔF| ≤ 10⁵). -/
theorem touch_account_frame {M : Nat} {e e' : RiskEngine} {idx : Nat}
    (h : touch_account M e idx = .ok e') :
    e'.vault = e.vault ∧ e'.c_tot = e.c_tot ∧ e'.insurance_fund = e.insurance_fund := by
  rcases (touch_account_ok_shape h).2 with h' | ⟨p, _, h'⟩ <;> subst h' <;> exact ⟨rfl, rfl, rfl⟩

theorem touch_account_conservation {M : Nat} {e e' : RiskEngine} {idx : Nat}
    (h : touch_account M e idx = .ok e') (hc : Conservation e) : Conservation e' := by
  obtain ⟨h1, h2, h3⟩ := touch_account_frame h
  unfold Conservation at *; rw [h1, h2, h3]; exact hc

/-- Harness 137, aggregate part. After a successful funding settlement every O(1) aggregate is
    still exact (`pnl_pos_tot` follows the new PnL; capital, positions and kinds are untouched).
    Hypotheses: exact aggregates before; the slot is in the slab (`RiskEngine.WF` gives
    `accounts.size = MAX_ACCOUNTS`, and `touch_account` refuses unused slots); `hppt`: total
    positive PnL is at most 2¹²⁷ — beyond it Rust's saturating `set_pnl` can lose track
    (`docs/scope/r.md`, Open). -/
theorem touch_account_aggregates {M : Nat} {e e' : RiskEngine} {idx : Nat}
    (h : touch_account M e idx = .ok e') (hsz : idx < e.accounts.size)
    (hagg : AggregatesExact M e) (hppt : e.pnl_pos_tot ≤ 2 ^ 127) : AggregatesExact M e' := by
  obtain ⟨hu, hs⟩ := touch_account_ok_shape h
  rcases hs with h' | ⟨p, hp, h'⟩ <;> subst h'
  · exact setAcct_inert_aggregates hsz hu hagg rfl rfl rfl rfl
  · have hno : e.pnl_pos_tot + clamp_pos_i128 p ≤ U128_MAX := by
      unfold clamp_pos_i128 U128_MAX; unfold I128_MAX at hp; split <;> omega
    have h1 := set_pnl_aggregates hsz hu hagg hno
    have hsz1 : idx < (set_pnl e idx p).accounts.size := by
      show idx < (setAcct _ idx _).accounts.size
      rw [size_setAcct]; exact hsz
    exact setAcct_inert_aggregates hsz1 hu h1 rfl rfl rfl rfl

/-- Harness 109 (`kani.rs:5894`). When the funding payment of a used account overflows `i128`
    (Kani: position `MAX_POSITION_ABS`, index move 10¹⁹), `touch_account` fails with `Overflow`
    and returns no engine: nothing is written (the model's `Result` carries no state on error,
    matching the Rust, which computes every checked value before its first write). Hypotheses:
    the index moved, the account has a position, and the payment overflows. -/
theorem touch_account_overflow {M : Nat} {e : RiskEngine} {idx : Nat} {d : Int}
    (hu : is_used M e idx = true)
    (hd : i128_checked_sub e.funding_index_qpb_e6 (acct e idx).funding_index = some d)
    (hc : d ≠ 0 ∧ (acct e idx).position_size ≠ 0)
    (hf : funding_payment (acct e idx).position_size d = none) :
    touch_account M e idx = .error .Overflow := by
  unfold touch_account
  rw [local_is_used_eq, hu]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  unfold settle_account_funding
  dsimp only
  rw [local_acct_eq, hd]
  dsimp only
  rw [if_pos hc, hf]

/-- `accrue_funding` only ever writes the global funding index and its slot. -/
theorem accrue_funding_shape {e e' : RiskEngine} {now oracle : Nat}
    (h : accrue_funding e now oracle = .ok e') :
    ∃ fi, e' = { e with funding_index_qpb_e6 := fi, last_funding_slot := e'.last_funding_slot } := by
  unfold accrue_funding at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h; exact ⟨e.funding_index_qpb_e6, rfl⟩
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · split at h
    · cases h; exact ⟨e.funding_index_qpb_e6, rfl⟩
    · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h; exact ⟨_, rfl⟩

/-- Harness 140 (`kani.rs:7451`). Accruing funding moves the global index only: no account,
    no aggregate and no token changes, so conservation and every aggregate survive any accrual
    (any rate, price and elapsed time). Funding reaches accounts only through `touch_account`
    (harness 137). -/
theorem accrue_funding_preserves {M : Nat} {e e' : RiskEngine} {now oracle : Nat}
    (h : accrue_funding e now oracle = .ok e') (hc : Conservation e) (ha : AggregatesExact M e) :
    Conservation e' ∧ AggregatesExact M e' ∧ e'.accounts = e.accounts ∧ e'.vault = e.vault := by
  obtain ⟨fi, h'⟩ := accrue_funding_shape h
  rw [h']
  exact ⟨hc, ha, rfl, rfl⟩

/-- Harness 109's inputs do reach the overflow: a `MAX_POSITION_ABS` position (10²⁰) times an
    index move of 10¹⁹ exceeds `i128`. -/
example : funding_payment 100000000000000000000 10000000000000000000 = none := rfl

end ColadaEngine.Percolator.Kani
