/-
  Kani harnesses 1–49, lane P3: the success half of harness 46 (`close_account`, over the
  `Fees` model of wt/g).
-/
import ColadaEngine.Percolator.Fees

namespace ColadaEngine.Percolator.Kani.Part1P3
open ColadaEngine.Percolator
set_option autoImplicit false

/-! ## Harness 46 `proof_close_account_requires_flat_and_paid`, success half (`colada.rs:1489`) -/

/-- Helper: forgiving the fee debt (`fee_credits := 0`, `colada.rs:1508`) leaves the slot's PnL,
    capital and position, and the vault, as they were. -/
theorem forgive_parts (e : RiskEngine) (i : Nat) (c : Prop) [Decidable c] :
    let e2 := if c then setAcct e i { acct e i with fee_credits := 0 } else e
    (acct e2 i).pnl = (acct e i).pnl ∧ (acct e2 i).capital = (acct e i).capital ∧
      e2.vault = e.vault := by
  intro e2
  simp only [e2]
  split
  · by_cases hi : i < e.accounts.size
    · unfold acct setAcct
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_self_of_lt hi,
        Option.getD_some]
      trivial
    · unfold setAcct
      simp [Array.setIfInBounds, hi]
  · exact ⟨rfl, rfl, rfl⟩

/-- An account that is used and, once fully settled, is flat with zero PnL and capital the vault
    can cover, can ALWAYS close, and it is paid exactly its settled capital, whatever fee debt
    it still carries (the debt is forgiven, `colada.rs:1508`). No account in that state can be
    locked out of its money. Holds for every settlement function `touch` (the model takes
    `touch_account_full` as a parameter). Hypotheses, all real preconditions of the Rust:
    `hslot` the clock does not go back (`set_current_slot_monotonic`, `colada.rs:1490`, refuses
    otherwise); `hidx`/`hused` the slot exists and is used (`colada.rs:1493`); `htouch` the
    settlement succeeds (`colada.rs:1497` propagates its error; in the harness it is the fresh
    account at slot 0); `hflat`/`hpnl` flat with zero PnL after settlement (the harness's
    `!has_position && !has_pos_pnl` branch); `hcap` the vault covers the capital
    (`colada.rs:1520`; conservation `vault ≥ c_tot + insurance` gives it for every used slot). -/
theorem close_account_succeeds_when_flat {M : Nat}
    {touch : RiskEngine → Nat → Nat → Nat → Result RiskEngine}
    {e e1 : RiskEngine} {idx now p : Nat}
    (hslot : e.current_slot ≤ now) (hidx : idx < M)
    (hused : is_used M { e with current_slot := now } idx = true)
    (htouch : touch { e with current_slot := now } idx now p = .ok e1)
    (hflat : (acct e1 idx).position_size = 0) (hpnl : (acct e1 idx).pnl = 0)
    (hcap : (acct e1 idx).capital ≤ e1.vault) :
    ∃ e', close_account M touch e idx now p = .ok (e', (acct e1 idx).capital) := by
  unfold close_account set_current_slot_monotonic
  rw [if_neg (by omega)]
  dsimp only
  rw [if_neg (by simp [hused]; omega)]
  rw [htouch]
  dsimp only
  rw [if_neg (by rw [hflat]; decide)]
  obtain ⟨kp, kc, kv⟩ := forgive_parts e1 idx ((acct e1 idx).fee_credits < 0)
  generalize (if (acct e1 idx).fee_credits < 0 then
      setAcct e1 idx { acct e1 idx with fee_credits := 0 } else e1) = e2 at kp kc kv ⊢
  rw [kp, hpnl, if_neg (by decide), if_neg (by decide), kc, kv, if_neg (by omega)]
  exact ⟨_, rfl⟩

end ColadaEngine.Percolator.Kani.Part1P3
