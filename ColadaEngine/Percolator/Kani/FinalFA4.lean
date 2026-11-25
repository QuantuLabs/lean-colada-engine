/-
  Kani harness 11 `pnl_withdrawal_requires_warmup` (`kani.rs:936`), the error variant: once the
  withdrawal's guards and the account's full settlement have passed, an account with no capital
  whose profit has not vested is refused with exactly `InsufficientBalance` (one of the two
  errors the harness allows), over the vault model (`withdraw`, `colada.rs:2747`).
-/
import ColadaEngine.Percolator.Kani.Part1P3d

namespace ColadaEngine.Percolator.Kani.FinalFA4
open ColadaEngine.Percolator ColadaEngine.Percolator.Local ColadaEngine.Percolator.Kani.Part1P3
set_option autoImplicit false

/-- Harness 11, error variant, for every engine, every `MAX_ACCOUNTS`, PnL, position, amount and
    slot: an account with no capital whose warmup clock starts no earlier than `now` asks for a
    positive amount; once the guards pass (valid oracle, fresh crank, recent sweep, used slot,
    clock not going back) and its full settlement succeeds, the withdrawal fails with
    `InsufficientBalance` — unvested profit never pays out.
    Hypotheses: `hcap`, `hstart`, `hper`, `hamt` as in `withdraw_unvested_refused` (the harness:
    capital 0, slot 0, slope 10, amount in (0, 10 000)); `hcs`, `ho`, `hfresh`, `hsweep`, `hused`
    the guards of `colada.rs:2750–2760` (the harness: slot 0 on a new engine, oracle 10^6); `ht`
    the full settlement of `colada.rs:2762` succeeds (the harness's flat account). -/
theorem withdraw_unvested_insufficient {M : Nat} {e et : RiskEngine} {idx amount now o : Nat}
    (hcap : (acc e idx).capital = 0) (hstart : now ≤ (acc e idx).warmup_started_at_slot)
    (hper : 0 < e.params.warmup_period_slots) (hamt : 0 < amount)
    (hcs : e.current_slot ≤ now) (ho : ¬(o = 0 ∨ o > MAX_ORACLE_PRICE))
    (hfresh : require_fresh_crank { e with current_slot := now } now = .ok ())
    (hsweep : require_recent_full_sweep { e with current_slot := now } now = .ok ())
    (hused : is_used M { e with current_slot := now } idx = true)
    (ht : touch_account_full M { e with current_slot := now } idx now o = .ok et) :
    withdraw M e idx amount now o = .error .InsufficientBalance := by
  have g := G_touch_full (e := { e with current_slot := now }) ⟨hcap, hstart, rfl, hper⟩ ht
  have hs : set_current_slot_monotonic e now = .ok { e with current_slot := now } := by
    unfold set_current_slot_monotonic; rw [if_neg (by omega)]
  have hc : withdrawCommit et idx amount o = .error .InsufficientBalance := by
    unfold withdrawCommit
    rw [if_pos (by rw [g.cap]; exact hamt)]
  unfold withdraw
  simp only [hs, ho, hfresh, hsweep, hused, ht, hc, bind, Except.bind, if_false, Bool.not_true]
  rfl

end ColadaEngine.Percolator.Kani.FinalFA4
