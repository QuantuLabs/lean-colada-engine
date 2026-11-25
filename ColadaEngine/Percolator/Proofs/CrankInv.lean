/-
  The full settlement of the only used account keeps Kani's `canonical_inv` with nothing assumed
  beyond the invariant itself and a zero reserve (Kani harness 138,
  `proof_touch_account_full_preserves_inv`, kani.rs:7327). Continues `SettleInv2.lean`.
-/
import ColadaEngine.Percolator.Proofs.SettleInv5

namespace ColadaEngine.Percolator.FM
open ColadaEngine.Percolator ColadaEngine.Percolator.Q3 ColadaEngine.Percolator.FS

/-- Account `i` is the only used slot of `e`. -/
def OnlyUsed (M : Nat) (e : RiskEngine) (i : Nat) : Prop :=
  ∀ j, is_used M e j = true → j = i

theorem sum_map_le_of_all_eq {l : List Nat} {i : Nat} (hl : l.Nodup) (h : ∀ x ∈ l, x = i)
    (f : Nat → Nat) : (l.map f).sum ≤ f i := by
  match l, hl, h with
  | [], _, _ => simp
  | [a], _, h => simp [h a (by simp)]
  | a :: b :: t, hl, h =>
    have ha := h a (by simp)
    have hb := h b (by simp)
    have : a ≠ b := by
      have := List.nodup_cons.mp hl
      intro hab; exact this.1 (by simp [hab])
    exact absurd (ha.trans hb.symm) this

theorem usedSlots_nodup (M : Nat) (e : RiskEngine) : (usedSlots M e).Nodup := by
  unfold usedSlots
  exact (List.nodup_range).filter _

/-- When account `i` is the only used slot, the exact positive-PnL aggregate is account `i`'s
    positive PnL, so an `i128` PnL leaves room below `2^127` (`PnlPosRoom`). -/
theorem room_of_only {M : Nat} {e : RiskEngine} {i : Nat} (hagg : AggregatesExact M e)
    (ho : OnlyUsed M e i) (hw : (acct e i).pnl < 2 ^ 127) : PnlPosRoom e := by
  unfold PnlPosRoom
  rw [hagg.2.1]
  unfold sum_pos_pnl slotSum
  have hle := sum_map_le_of_all_eq (usedSlots_nodup M e)
    (fun x hx => ho x (mem_usedSlots.mp hx)) (fun j => clamp_pos_i128 (acct e j).pnl)
  refine Nat.le_trans hle ?_
  unfold clamp_pos_i128
  split <;> omega

theorem onlyUsed_congr {M : Nat} {e e' : RiskEngine} {i : Nat} (h : e'.used = e.used)
    (ho : OnlyUsed M e i) : OnlyUsed M e' i := fun j hj =>
  ho j (by rw [is_used_congr h] at hj; exact hj)

theorem pnlWrite_used {e e1 : RiskEngine} {i : Nat} (hsz : i < e.accounts.size)
    (hw : PnlWrite e e1 i) : e1.used = e.used := by
  rcases pnlWrite_frame hsz hw with h | rfl
  · exact h.1
  · rfl

theorem touch_account_used {M : Nat} {e e' : RiskEngine} {i : Nat} (hsz : i < e.accounts.size)
    (h : Local.touch_account M e i = .ok e') : e'.used = e.used := by
  obtain ⟨-, e1, hw, rfl⟩ := touch_account_shape h
  have h1 : e1.used = e.used := pnlWrite_used hsz hw
  rw [Q6.local_modAcc_eq]
  exact h1

theorem settle_mark_used {M : Nat} {e e' : RiskEngine} {i o : Nat} (hsz : i < e.accounts.size)
    (h : Local.settle_mark_to_oracle M e i o = .ok e') : e'.used = e.used := by
  obtain ⟨-, e1, hw, rfl⟩ := settle_mark_shape h
  have h1 : e1.used = e.used := pnlWrite_used hsz hw
  rw [Q6.local_modAcc_eq]
  exact h1

/-- **Harness 138 for every value** (`proof_touch_account_full_preserves_inv`, kani.rs:7327):
    when the settled account is the only used slot and holds no reserved PnL, a successful
    `touch_account_full` (colada.rs:2604: funding, mark-to-oracle, warmup restart, maintenance
    fee, loss settlement or profit conversion, fee-debt sweep) keeps the whole canonical
    invariant — `c_tot + insurance ≤ vault`, the exact aggregates (`inv_aggregates`), the free
    list, the cursors and every per-account clause (`inv_per_account`) — and leaves the vault
    unchanged, for every `MAX_ACCOUNTS`, position, PnL, slot and oracle price.
    Hypotheses: `hinv` — `canonical_inv` before (`kani::assume`, kani.rs:7352); `hmin`, `hw` — the
    account's PnL is an `i128` (its Rust type); `ho` — the harness creates one account on a new
    engine (`add_user`, kani.rs:7333); `hres` — that fresh account's `reserved_pnl` is 0
    (colada.rs:1094; the harness never sets it). All of `FS.touch_account_full_canon`'s
    no-saturation and reserve hypotheses follow from these. -/
theorem touch_account_full_only_canon {M : Nat} {e et : RiskEngine} {i now o : Nat}
    (hinv : CanonInv M e) (hmin : I128_MIN ≤ (acct e i).pnl) (hw : (acct e i).pnl < 2 ^ 127)
    (ho : OnlyUsed M e i) (hres : (acct e i).reserved_pnl = 0)
    (h : Local.touch_account_full M e i now o = .ok et) :
    CanonInv M et ∧ is_used M et i = true ∧ et.vault = e.vault := by
  have hs : e.accounts.size = M := hinv.1.2.2.2.1
  have h' := h
  unfold Local.touch_account_full at h'
  simp only [ex_bind_ok] at h'
  obtain ⟨e1, h1, ef, hf, em, hm, -⟩ := h'
  unfold Local.set_current_slot_monotonic at h1
  split at h1
  · cases h1
  have he1 : e1 = { e with current_slot := now } := (Except.ok.inj h1).symm
  subst he1
  have hu : is_used M e i = true := (touch_account_shape hf).1
  have hsz0 : i < ({ e with current_slot := now } : RiskEngine).accounts.size := by
    show i < e.accounts.size
    exact hs ▸ is_used_lt hu
  obtain ⟨c2, hu2⟩ := touch_account_canonBut (e := { e with current_slot := now })
    (canonBut_of_canon hinv hu) (room_of_only hinv.1.1 ho hw) hf
  have hsz2 : i < ef.accounts.size := c2.1.2.2.2.1 ▸ is_used_lt hu2
  have hof : OnlyUsed M ef i := onlyUsed_congr (touch_account_used hsz0 hf) ho
  have hom : OnlyUsed M em i := onlyUsed_congr (settle_mark_used hsz2 hm) hof
  obtain ⟨-, hbf⟩ := touch_account_acct hsz0 hf
  obtain ⟨hminf, hwf⟩ := hbf hmin hw
  obtain ⟨c3, -⟩ := settle_mark_canonBut c2 (room_of_only c2.1.1 hof hwf) hm
  obtain ⟨-, hbm⟩ := settle_mark_acct hsz2 hm
  obtain ⟨-, hwm⟩ := hbm hminf hwf
  refine touch_account_full_canon hinv hmin hw hf hm (room_of_only hinv.1.1 ho hw)
    (room_of_only c2.1.1 hof hwf) (room_of_only c3.1.1 hom hwm) ?_ h
  unfold ReserveOk; rw [hres]; exact Nat.zero_le _

end ColadaEngine.Percolator.FM
