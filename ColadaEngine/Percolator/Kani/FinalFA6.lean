/-
  Kani harness 23 `fast_frame_deposit_only_mutates_one_account_vault_and_warmup` (`kani.rs:1410`):
  the harness's `assert_ok!(engine.deposit(…))`. A deposit to a used slot, at a slot that does not
  go back, that passes its own `u128` headroom check, succeeds (`deposit`, `colada.rs:2684`).
-/
import ColadaEngine.Percolator.Kani.FinalFA2

namespace ColadaEngine.Percolator.Kani.FinalFA6
open ColadaEngine.Percolator
set_option autoImplicit false

theorem ok_bind' {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

theorem used_set_capital (M : Nat) (E : RiskEngine) (i c j : Nat) :
    Local.is_used M (Local.set_capital E i c) j = Local.is_used M E j := rfl
theorem used_vault (M : Nat) (E : RiskEngine) (v j : Nat) :
    Local.is_used M { E with vault := v } j = Local.is_used M E j := rfl
theorem used_credit (M : Nat) (E : RiskEngine) (p j : Nat) :
    Local.is_used M (Local.creditInsurance E p) j = Local.is_used M E j := rfl
theorem used_setAcc (M : Nat) (E : RiskEngine) (i : Nat) (a : Account) (j : Nat) :
    Local.is_used M (Local.setAcc E i a) j = Local.is_used M E j := rfl
theorem used_slot (M : Nat) (E : RiskEngine) (n j : Nat) :
    Local.is_used M { E with current_slot := n } j = Local.is_used M E j := rfl

/-- Harness 23, `assert_ok!`, for every engine, every `MAX_ACCOUNTS`, slot and amount: a deposit
    into a used slot succeeds once the clock does not go back and the vault, insurance, fee
    revenue, `c_tot` and the account's capital all have room for `amount` (the `u128` headroom
    check of `colada.rs:2690`); no fee step, warmup settlement or fee-debt sweep can refuse it.
    Hypotheses: `hcs` the clock (the harness: slot 0 on a new engine); `hused` the slot is in use
    (the harness's `add_user`); `hci` the headroom check passes (the harness: balances 0, amount
    below 10 000). -/
theorem deposit_ok {M : Nat} {e : RiskEngine} {idx amount now : Nat} (hcs : e.current_slot ≤ now)
    (hused : Local.is_used M e idx = true)
    (hci : Local.check_inflow { e with current_slot := now } amount amount amount
      (Local.acc e idx).capital = .ok ()) :
    ∃ e', deposit M e idx amount now = .ok e' := by
  have hs : Local.set_current_slot_monotonic e now = .ok { e with current_slot := now } := by
    unfold Local.set_current_slot_monotonic; rw [if_neg (by omega)]
  have hu' : Local.is_used M { e with current_slot := now } idx = true := hused
  unfold deposit
  rw [hs, ok_bind']
  rw [if_neg (by simp [hu'])]
  try dsimp only
  rw [show Local.acc { e with current_slot := now } idx = Local.acc e idx from rfl, hci, ok_bind']
  try dsimp only
  generalize depositFeeCore e.params.maintenance_fee_per_slot (Local.acc e idx) amount now = d
  obtain ⟨a, rem, pay⟩ := d
  try dsimp only
  unfold settle_warmup_to_capital
  rw [if_neg (by simp only [used_set_capital, used_vault, used_credit, used_setAcc, used_slot, hused]; decide)]
  exact ⟨_, rfl⟩

end ColadaEngine.Percolator.Kani.FinalFA6
