/-
  `percolator/tests/kani.rs` harness 29 (`fast_valid_preserved_by_withdraw`, kani.rs:1684), the
  `is_ok()` half: on the fresh engine, after a deposit of any `0 < deposit < 10 000`, a withdrawal
  of any `0 < withdraw ≤ deposit` succeeds. `withdraw` (`Vault.lean`, `colada.rs:2747`) is its
  settlement prefix, which does not read the amount, followed by `withdrawCommit`; the prefix is
  run by the kernel for each of the 9 999 deposits, the commit is proven for every amount.
-/
import ColadaEngine.Percolator.Kani.FinalFL

namespace ColadaEngine.Percolator.KaniFL
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani Local

/-- The part of `withdraw` before `withdrawCommit` (`colada.rs:2747–2792`), verbatim: clock,
    oracle range, crank freshness, used slot, full settlement. -/
def withdrawPre (M : Nat) (e : RiskEngine) (idx now_slot oracle_price : Nat) : Result RiskEngine := do
  let e ← Local.set_current_slot_monotonic e now_slot
  if oracle_price = 0 ∨ oracle_price > MAX_ORACLE_PRICE then throw .Overflow
  Local.require_fresh_crank e now_slot
  Local.require_recent_full_sweep e now_slot
  if !Local.is_used M e idx then throw .AccountNotFound
  Local.touch_account_full M e idx now_slot oracle_price

/-- `withdraw` is its settlement prefix followed by `withdrawCommit` (the amount is read only by the commit). -/
theorem withdraw_eq_pre (M : Nat) (e : RiskEngine) (idx amount now o : Nat) :
    withdraw M e idx amount now o =
      (withdrawPre M e idx now o >>= fun e' => withdrawCommit e' idx amount o) := by
  unfold withdraw withdrawPre
  simp only [bind_assoc]
  cases Local.set_current_slot_monotonic e now with
  | error x => rfl
  | ok x =>
    show (if _ then _ else _) = (if _ then _ else _) >>= _
    split
    · rfl
    · simp only [bind_assoc]
      cases Local.require_fresh_crank x now with
      | error _ => rfl
      | ok _ =>
        cases Local.require_recent_full_sweep x now with
        | error _ => rfl
        | ok _ =>
          show (if _ then _ else _) = (if _ then _ else _) >>= _
          split <;> rfl

/-- Helper: writing capital leaves the position of the slot unchanged. -/
theorem acc_setcap_pos (e : RiskEngine) (idx c : Nat) :
    (Local.acc (Local.set_capital e idx c) idx).position_size = (Local.acc e idx).position_size := by
  unfold Local.set_capital Local.modAcc Local.setAcc Local.acc
  simp only [Array.getElem?_setIfInBounds]
  by_cases h : idx < e.accounts.size
  · simp [h]
  · simp [h, Array.getElem?_eq_none (Nat.le_of_not_lt h)]

/-- On an account without a position, the commit of a withdrawal succeeds exactly when the
    amount is at most the capital: neither margin check applies (`colada.rs:2805`, `2846`). -/
theorem withdrawCommit_ok_flat (e : RiskEngine) (idx amount o : Nat)
    (hflat : (Local.acc e idx).position_size = 0) (hle : amount ≤ (Local.acc e idx).capital) :
    ∃ e', withdrawCommit e idx amount o = .ok e' := by
  unfold withdrawCommit
  dsimp only
  rw [if_neg (by omega)]
  rw [if_neg (by simp [hflat])]
  split
  · rename_i hc
    exfalso
    apply hc.1
    have h := acc_setcap_pos e idx (sub_u128 (Local.acc e idx).capital amount)
    rw [hflat] at h
    exact h
  · exact ⟨_, rfl⟩

/-- `kani.rs:1686–1693`: the fresh engine, one user, then `deposit(user, d, 0).unwrap()`. -/
def h29Setup (d : Nat) : Option (RiskEngine × Nat) := do
  let e ← RiskEngine.new 4 kaniTestParams
  let (e, user) ← (add_user e 0).toOption
  let e ← (deposit 4 e user d 0).toOption
  pure (e, user)

/-- The check of `h29Pre` on a given setup result. -/
def h29PreOf (S : Option (RiskEngine × Nat)) (d : Nat) : Bool :=
  match S with
  | some (e, u) =>
    match withdrawPre 4 e u 0 1000000 with
    | .ok e' => decide ((Local.acc e' u).position_size = 0) && decide ((Local.acc e' u).capital = d)
    | .error _ => false
  | none => false

/-- For one deposit: the deposit succeeds, and the settlement prefix of the withdrawal at slot 0
    and price 10^6 succeeds and leaves the account flat with its whole deposit as capital. -/
def h29Pre (d : Nat) : Bool := h29PreOf (h29Setup d) d

/-- Helper: what a successful `h29PreOf` check says. -/
theorem h29PreOf_sound {S : Option (RiskEngine × Nat)} {d : Nat} (h : h29PreOf S d = true) :
    ∃ e u e1, S = some (e, u) ∧ withdrawPre 4 e u 0 1000000 = .ok e1 ∧
      (Local.acc e1 u).position_size = 0 ∧ (Local.acc e1 u).capital = d := by
  unfold h29PreOf at h
  split at h
  · rename_i e u
    split at h
    · rename_i e1 hpre
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨e, u, e1, rfl, hpre, h.1, h.2⟩
    · cases h
  · cases h

/-- The deposits `a + 1 .. a + n`. -/
def h29Chunk (a n : Nat) : Bool := (List.range n).all (fun k => h29Pre (a + k + 1))

/-- Helper: reading one deposit out of a checked chunk. -/
theorem h29Chunk_get {a n d : Nat} (h : h29Chunk a n = true) (h1 : a < d) (h2 : d ≤ a + n) :
    h29Pre d = true := by
  unfold h29Chunk at h
  simp only [List.all_eq_true, List.mem_range] at h
  have := h (d - a - 1) (by omega)
  rwa [show a + (d - a - 1) + 1 = d by omega] at this

/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c0 : h29Chunk 0 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c1 : h29Chunk 500 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c2 : h29Chunk 1000 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c3 : h29Chunk 1500 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c4 : h29Chunk 2000 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c5 : h29Chunk 2500 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c6 : h29Chunk 3000 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c7 : h29Chunk 3500 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c8 : h29Chunk 4000 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c9 : h29Chunk 4500 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c10 : h29Chunk 5000 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c11 : h29Chunk 5500 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c12 : h29Chunk 6000 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c13 : h29Chunk 6500 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c14 : h29Chunk 7000 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c15 : h29Chunk 7500 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c16 : h29Chunk 8000 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c17 : h29Chunk 8500 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c18 : h29Chunk 9000 500 = true := by decide +kernel
/-- Helper: one chunk of 500 deposits, checked by the kernel. -/
theorem h29c19 : h29Chunk 9500 499 = true := by decide +kernel

/-- Helper: the deposits of one quarter of the range. -/
theorem h29g0 {d : Nat} (h0 : 0 < d) (h1 : d ≤ 2500) (h2 : d < 10000) : h29Pre d = true := by
  by_cases c0 : d ≤ 500
  · exact h29Chunk_get h29c0 (by omega) c0
  by_cases c1 : d ≤ 1000
  · exact h29Chunk_get h29c1 (by omega) c1
  by_cases c2 : d ≤ 1500
  · exact h29Chunk_get h29c2 (by omega) c2
  by_cases c3 : d ≤ 2000
  · exact h29Chunk_get h29c3 (by omega) c3
  exact h29Chunk_get h29c4 (by omega) (by omega)

/-- Helper: the deposits of one quarter of the range. -/
theorem h29g1 {d : Nat} (h0 : 2500 < d) (h1 : d ≤ 5000) (h2 : d < 10000) : h29Pre d = true := by
  by_cases c5 : d ≤ 3000
  · exact h29Chunk_get h29c5 (by omega) c5
  by_cases c6 : d ≤ 3500
  · exact h29Chunk_get h29c6 (by omega) c6
  by_cases c7 : d ≤ 4000
  · exact h29Chunk_get h29c7 (by omega) c7
  by_cases c8 : d ≤ 4500
  · exact h29Chunk_get h29c8 (by omega) c8
  exact h29Chunk_get h29c9 (by omega) (by omega)

/-- Helper: the deposits of one quarter of the range. -/
theorem h29g2 {d : Nat} (h0 : 5000 < d) (h1 : d ≤ 7500) (h2 : d < 10000) : h29Pre d = true := by
  by_cases c10 : d ≤ 5500
  · exact h29Chunk_get h29c10 (by omega) c10
  by_cases c11 : d ≤ 6000
  · exact h29Chunk_get h29c11 (by omega) c11
  by_cases c12 : d ≤ 6500
  · exact h29Chunk_get h29c12 (by omega) c12
  by_cases c13 : d ≤ 7000
  · exact h29Chunk_get h29c13 (by omega) c13
  exact h29Chunk_get h29c14 (by omega) (by omega)

/-- Helper: the deposits of one quarter of the range. -/
theorem h29g3 {d : Nat} (h0 : 7500 < d) (h1 : d ≤ 10000) (h2 : d < 10000) : h29Pre d = true := by
  by_cases c15 : d ≤ 8000
  · exact h29Chunk_get h29c15 (by omega) c15
  by_cases c16 : d ≤ 8500
  · exact h29Chunk_get h29c16 (by omega) c16
  by_cases c17 : d ≤ 9000
  · exact h29Chunk_get h29c17 (by omega) c17
  by_cases c18 : d ≤ 9500
  · exact h29Chunk_get h29c18 (by omega) c18
  exact h29Chunk_get h29c19 (by omega) (by omega)

/-- Every deposit `0 < d < 10 000` passes the check (20 kernel-checked chunks of 500). -/
theorem h29Pre_range {d : Nat} (h0 : 0 < d) (h1 : d < 10000) : h29Pre d = true := by
  by_cases g0 : d ≤ 2500
  · exact h29g0 h0 g0 h1
  by_cases g1 : d ≤ 5000
  · exact h29g1 (by omega) g1 h1
  by_cases g2 : d ≤ 7500
  · exact h29g2 (by omega) g2 h1
  exact h29g3 (by omega) (by omega) h1

/-- **Harness 29, `is_ok()` half, for every value it admits**: on the fresh engine, a user who
    deposited any amount `0 < d < 10 000` at slot 0 can withdraw any amount `0 < w ≤ d` at slot 0
    and oracle 10^6 — the deposit succeeds, settlement leaves the whole deposit as capital, and
    the withdrawal is not refused. Together with `withdraw_keeps_valid_flat` (FinalFA7: a
    successful withdrawal by a flat account keeps `valid_state`), the whole harness holds. -/
theorem kani29_withdraw_ok (d w : Nat) (hd0 : 0 < d) (hd : d < 10000) (hw0 : 0 < w) (hw : w ≤ d) :
    ∃ e u e', h29Setup d = some (e, u) ∧ withdraw 4 e u w 0 1000000 = .ok e' := by
  obtain ⟨e, u, e1, hs, hpre, hflat, hcap⟩ := h29PreOf_sound (h29Pre_range hd0 hd)
  obtain ⟨e', he'⟩ := withdrawCommit_ok_flat e1 u w 1000000 hflat (by omega)
  refine ⟨e, u, e', hs, ?_⟩
  rw [withdraw_eq_pre, hpre]
  exact he'

end ColadaEngine.Percolator.KaniFL
