/-
  `percolator/tests/kani.rs` harnesses 63, 64, 65, 66, 68 (the liquidation family), for every
  engine state, every `MAX_ACCOUNTS`, every oracle price and every slot, about the liquidation
  model (`Liquidation.lean`, `liquidate_at_oracle`, wt/h). Kani checked each on one hand-built
  single-account engine.
-/
import ColadaEngine.Percolator.Proofs.Keeper

namespace ColadaEngine.Percolator
open KeeperLocal

namespace KaniQ5

/-- On every `Ok` run of `m` from a state satisfying `P`, the returned value and the final state
    satisfy `Q`. -/
def Trip {α : Type} (P : RiskEngine → Prop) (m : EngM α) (Q : α → RiskEngine → Prop) : Prop :=
  ∀ e a e', P e → m.exec e = (.ok a, e') → Q a e'

theorem Trip_bind {α β : Type} {P : RiskEngine → Prop} {m : EngM α} {f : α → EngM β}
    {R : α → RiskEngine → Prop} {Q : β → RiskEngine → Prop}
    (hm : Trip P m R) (hf : ∀ a, Trip (R a) (f a) Q) : Trip P (m >>= f) Q := by
  intro e b e' hP hx
  rw [exec_bind] at hx
  generalize hr : m.exec e = r at hx
  obtain ⟨r, s⟩ := r
  cases r with
  | ok a => exact hf a s b e' (hm e a s hP hr) hx
  | error x => cases hx

theorem Trip_get_bind {β : Type} {P : RiskEngine → Prop} {f : RiskEngine → EngM β}
    {Q : β → RiskEngine → Prop} (h : ∀ e0, P e0 → Trip (fun e => e = e0) (f e0) Q) :
    Trip P (get >>= f) Q := by
  intro e b e' hP hx
  rw [exec_bind, exec_get] at hx
  exact h e hP e b e' rfl hx

theorem Trip_set {P : RiskEngine → Prop} {x : RiskEngine} :
    Trip P (set x : EngM PUnit) (fun _ e => e = x) := by
  intro e a e' _ hx; rw [exec_set] at hx; cases hx; rfl

theorem Trip_pure {α : Type} {P : RiskEngine → Prop} {a : α} {Q : α → RiskEngine → Prop}
    (h : ∀ e, P e → Q a e) : Trip P (pure a) Q := by
  intro e b e' hP hx; rw [exec_pure] at hx; cases hx; exact h e hP

theorem Trip_ite {α : Type} {c : Prop} [Decidable c] {P : RiskEngine → Prop} {a b : EngM α}
    {Q : α → RiskEngine → Prop} (ha : c → Trip P a Q) (hb : ¬c → Trip P b Q) :
    Trip P (if c then a else b) Q := by
  split
  · exact ha (by assumption)
  · exact hb (by assumption)

theorem Trip_conseq {α : Type} {P P' : RiskEngine → Prop} {m : EngM α} {Q Q' : α → RiskEngine → Prop}
    (h : Trip P' m Q') (hP : ∀ e, P e → P' e) (hQ : ∀ a e, Q' a e → Q a e) : Trip P m Q := by
  intro e a e' hp hx; exact hQ _ _ (h e a e' (hP e hp) hx)

/-- Any step, with nothing known afterwards. -/
theorem Trip_true {α : Type} {P : RiskEngine → Prop} {m : EngM α} :
    Trip P m (fun _ _ => True) := by
  intro _ _ _ _ _; trivial

/-- A step that only reads and writes through `f`: the state it leaves on `Ok` is a successful
    result of `f`. -/
theorem Trip_liftStep {P : RiskEngine → Prop} {g : RiskEngine → Result RiskEngine} :
    Trip P (liftStep g) (fun _ e' => ∃ e, P e ∧ g e = .ok e') := by
  intro e a e' hP hx
  unfold liftStep at hx
  rw [exec_bind, exec_get] at hx
  dsimp only at hx
  cases hg : g e with
  | ok e1 => rw [hg] at hx; rw [exec_set] at hx; cases hx; exact ⟨e, hP, hg⟩
  | error x => rw [hg] at hx; cases hx

theorem Trip_someOr {α : Type} {P : RiskEngine → Prop} {o : Option α} {err : RiskError} :
    Trip P (someOr o err) (fun a e => P e ∧ o = some a) := by
  intro e a e' hP hx
  cases ho : o with
  | none => rw [ho] at hx; cases hx
  | some b => rw [ho] at hx; rw [someOr, exec_pure] at hx; cases hx; exact ⟨hP, rfl⟩

/-! ## The PnL of a closed account is never negative (N1) -/

/-- Helper: reading a slot past the end of the slab after a write gives the empty account. -/
theorem acct_setAcct_oob (e : RiskEngine) (idx : Nat) (a : Account) (h : ¬ idx < e.accounts.size) :
    acct (setAcct e idx a) idx = default := by
  simp [acct, setAcct, Array.getD_eq_getD_getElem?, h]

/-- Helper: after writing PnL 0 the slot's PnL is not negative (also past the end of the slab,
    where `acct` reads the empty account). -/
theorem set_pnl_zero_nonneg (e : RiskEngine) (idx : Nat) : 0 ≤ (acct (set_pnl e idx 0) idx).pnl := by
  unfold set_pnl
  dsimp only
  by_cases h : idx < e.accounts.size
  · rw [acct_setAcct_ne _ idx idx _ (by exact h)]; exact Int.le_refl 0
  · rw [acct_setAcct_oob _ _ _ (by exact h)]
    show 0 ≤ empty_account.pnl
    simp [empty_account]

/-- Helper: the last read of a close, from a state whose PnL is not negative. -/
theorem closeTail_jp (idx ab : Nat) (mp : Int) (cb : Nat) :
    Trip (fun e => 0 ≤ (acct e idx).pnl)
      (get >>= fun e => (pure (ClosedOutcome.mk ab mp cb (acct e idx).capital true) : EngM ClosedOutcome))
      (fun r e => r.position_was_closed = true ∧ 0 ≤ (acct e idx).pnl) := by
  refine Trip_get_bind (fun e1 h1 => ?_)
  exact Trip_pure (fun e h => by rw [h]; exact ⟨rfl, h1⟩)

/-- Helper: the tail of every close ends with the account's PnL not negative and reports the
    position as closed. -/
theorem closeTail_n1 (M idx abs : Nat) (mk : Int) (cap : Nat) (P : RiskEngine → Prop) :
    Trip P (closeTail M idx abs mk cap)
      (fun r e => r.position_was_closed = true ∧ 0 ≤ (acct e idx).pnl) := by
  unfold closeTail
  refine Trip_bind Trip_true (fun _ => ?_)
  refine Trip_get_bind (fun e0 _ => ?_)
  dsimp only
  refine Trip_ite (fun hneg => ?_) (fun hneg => ?_)
  · refine Trip_bind Trip_set (fun u => ?_)
    exact Trip_conseq (closeTail_jp idx abs mk cap) (fun e h => by rw [h]; exact set_pnl_zero_nonneg _ _)
      (fun _ _ h => h)
  · exact Trip_conseq (closeTail_jp idx abs mk cap) (fun e h => by rw [h]; omega) (fun _ _ h => h)

/-- What a close guarantees on `Ok`: if it reports the position closed, the account's PnL is
    not negative; if not, it wrote nothing (the caller's invariant `P` still holds). -/
def CloseN1 (P : RiskEngine → Prop) (idx : Nat) (r : ClosedOutcome) (e : RiskEngine) : Prop :=
  (r.position_was_closed = true → 0 ≤ (acct e idx).pnl) ∧ (r.position_was_closed = false → P e)

/-- Helper: `closeTail` in the `CloseN1` form. -/
theorem closeTail_c (M idx ab : Nat) (mp : Int) (cb : Nat) (P P' : RiskEngine → Prop) :
    Trip P' (closeTail M idx ab mp cb) (CloseN1 P idx) :=
  Trip_conseq (closeTail_n1 M idx ab mp cb P') (fun _ h => h)
    (fun _ _ h => ⟨fun _ => h.2, fun hf => by rw [h.1] at hf; cases hf⟩)

/-- Walk an engine-method body whose every `Ok` ends in `closeTail`. -/
macro "trip_walk" : tactic => `(tactic| (
  repeat (first
    | with_reducible exact closeTail_c _ _ _ _ _ _ _
    | with_reducible refine Trip_ite (fun _ => ?_) (fun _ => ?_)
    | with_reducible refine Trip_bind Trip_true (fun _ => ?_)
    | (dsimp only; done)
    | dsimp only)))

/-- Helper: every successful whole-position close at the oracle that reports the position as
    closed leaves the account's PnL not negative; one that closes nothing writes nothing. -/
theorem close_core_n1 (M idx o : Nat) (P : RiskEngine → Prop) :
    Trip P (oracle_close_position_core M idx o) (CloseN1 P idx) := by
  rw [close_core_split]
  refine Trip_get_bind (fun e0 h0 => ?_)
  refine Trip_ite (fun _ => ?_) (fun _ => ?_)
  · exact Trip_pure (fun e h => ⟨fun hc => by simp [ClosedOutcome.noClose] at hc, fun _ => h ▸ h0⟩)
  · unfold closeRest
    trip_walk

/-- Helper: the same for a partial close (which may delegate to the whole close). -/
theorem slice_core_n1 (M idx o c : Nat) (P : RiskEngine → Prop) :
    Trip P (oracle_close_position_slice_core M idx o c) (CloseN1 P idx) := by
  rw [slice_core_split]
  refine Trip_get_bind (fun e0 h0 => ?_)
  dsimp only
  refine Trip_ite (fun _ => ?_) (fun _ => ?_)
  · exact Trip_pure (fun e h => ⟨fun hc => by simp [ClosedOutcome.noClose] at hc, fun _ => h ▸ h0⟩)
  · refine Trip_ite (fun _ => ?_) (fun _ => ?_)
    · first
        | exact Trip_conseq (close_core_n1 M idx o P) (fun e h => h ▸ h0) (fun _ _ h => h)
        | (refine Trip_bind (Trip_conseq (close_core_n1 M idx o P) (fun e h => h ▸ h0) (fun _ _ h => h)) (fun r => ?_)
           exact Trip_pure (fun _ h => h))
    · unfold sliceRest
      trip_walk

/-- The account's PnL is not negative. -/
def PN (idx : Nat) (e : RiskEngine) : Prop := 0 ≤ (acct e idx).pnl

theorem core_T (M idx o : Nat) (P : RiskEngine → Prop) :
    Trip P (oracle_close_position_core M idx o) (fun r e => r.position_was_closed = true → PN idx e) :=
  Trip_conseq (close_core_n1 M idx o P) (fun _ h => h) (fun _ _ h => h.1)

theorem core_PN (M idx o : Nat) :
    Trip (PN idx) (oracle_close_position_core M idx o) (fun _ => PN idx) :=
  Trip_conseq (close_core_n1 M idx o (PN idx)) (fun _ h => h) (fun r _ h => by
    cases hc : r.position_was_closed
    · exact h.2 hc
    · exact h.1 hc)

theorem set_capital_pnl (e : RiskEngine) (idx c : Nat) (h : PN idx e) : PN idx (set_capital e idx c) := by
  unfold PN set_capital
  dsimp only
  by_cases hi : idx < e.accounts.size
  · rw [acct_setAcct_ne _ idx idx _ (by exact hi)]; exact h
  · rw [acct_setAcct_oob _ _ _ (by exact hi)]
    show 0 ≤ empty_account.pnl
    simp [empty_account]

theorem charge_PN (idx t o paid : Nat) :
    Trip (PN idx) (charge_liquidation_fee_delta idx t o paid) (fun _ => PN idx) := by
  intro e a e' h hx
  rw [charge_fee_exec] at hx
  split at hx
  · cases hx
  · split at hx
    · cases hx; exact h
    · split at hx
      · cases hx; exact h
      · cases hx; exact set_capital_pnl _ _ _ h

theorem Trip_modify_PN (idx : Nat) (f : RiskEngine → RiskEngine) (hf : ∀ e, (acct (f e) idx).pnl = (acct e idx).pnl) :
    Trip (PN idx) (modify f : EngM PUnit) (fun _ => PN idx) := by
  intro e a e' h hx
  have k : (modify f : EngM PUnit).exec e = (.ok (), f e) := rfl
  rw [k] at hx; cases hx
  unfold PN; rw [hf]; exact h

theorem Trip_get_PN {β : Type} {idx : Nat} {f : RiskEngine → EngM β} {Q : β → RiskEngine → Prop}
    (h : ∀ e0, Trip (PN idx) (f e0) Q) : Trip (PN idx) (get >>= f) Q := by
  intro e b e' hP hx
  rw [exec_bind, exec_get] at hx
  exact h e e b e' hP hx

theorem Trip_throw {α : Type} {P : RiskEngine → Prop} {err : RiskError} {Q : α → RiskEngine → Prop} :
    Trip P (throwR err : EngM α) Q := by
  intro e a e' _ hx
  have k : (throwR err : EngM α).exec e = (.error (.err err), e) := rfl
  rw [k] at hx; cases hx

theorem Trip_throw_bind {α β : Type} {P : RiskEngine → Prop} {err : RiskError} {f : α → EngM β}
    {Q : β → RiskEngine → Prop} : Trip P ((throwR err : EngM α) >>= f) Q := by
  intro e a e' _ hx
  have k : ((throwR err : EngM α) >>= f).exec e = (.error (.err err), e) := rfl
  rw [k] at hx; cases hx

theorem Trip_pure_bind {α β : Type} {P : RiskEngine → Prop} {a : α} {f : α → EngM β}
    {Q : β → RiskEngine → Prop} (h : Trip P (f a) Q) : Trip P (pure a >>= f) Q := by
  intro e b e' hP hx
  rw [exec_bind, exec_pure] at hx
  exact h e b e' hP hx

theorem tryR_exec {α : Type} (m : EngM α) (e : RiskEngine) : (tryR m).exec e =
      (match m.exec e with
       | (.ok a, s) => (.ok (.ok a), s)
       | (.error (.err x), s) => (.ok (.error x), s)
       | (.error .panic, s) => (.error .panic, s)) := by
  show (tryR m) e = _
  have : EngM.exec m e = m e := rfl
  rw [this]
  rcases hm : m e with ⟨r, s⟩
  rcases r with (x | _) | a
  all_goals
    simp only [tryR, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
      ExceptT.tryCatch, bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, StateT.bind, hm, pure,
      ExceptT.pure, StateT.pure, panicM, throw, throwThe, MonadExceptOf.throw]

/-- What the caught partial close guarantees. -/
def TR (idx : Nat) : Except RiskError ClosedOutcome → RiskEngine → Prop
  | .ok r => fun e => r.position_was_closed = true → PN idx e
  | .error _ => fun _ => True

theorem slice_TR (M idx o c : Nat) (P : RiskEngine → Prop) :
    Trip P (tryR (oracle_close_position_slice_core M idx o c)) (TR idx) := by
  intro e x e' hP hx
  rw [tryR_exec] at hx
  have hs := slice_core_n1 M idx o c P e
  generalize (oracle_close_position_slice_core M idx o c).exec e = p at hx hs
  obtain ⟨r, s⟩ := p
  rcases r with (y | _) | a
  · cases hx; trivial
  · cases hx
  · cases hx; exact (hs a e' hP rfl).1

theorem closed_ite {idx : Nat} {r : ClosedOutcome} {X : EngM Bool}
    {Q : Bool → RiskEngine → Prop} (hQ : ∀ e, Q false e) (hX : Trip (PN idx) X Q) :
    Trip (fun e => r.position_was_closed = true → PN idx e)
      (if (!r.position_was_closed) = true then pure false else X) Q := by
  split
  · exact Trip_pure (fun e _ => hQ e)
  · rename_i hc
    refine Trip_conseq hX (fun e h => h (by simpa using hc)) (fun _ _ h => h)

theorem Trip_pure_false {P : RiskEngine → Prop} {idx : Nat} :
    Trip P (pure false) (fun b e => b = true → PN idx e) :=
  Trip_pure (fun _ _ h => nomatch h)

theorem q_false (idx : Nat) : ∀ e, (fun b e => b = true → PN idx e) false e := fun _ h => nomatch h

theorem Trip_bindPN {α β : Type} {idx : Nat} {m : EngM α} {f : α → EngM β} {Q : β → RiskEngine → Prop}
    (hm : Trip (PN idx) m (fun _ => PN idx)) (hf : ∀ a, Trip (PN idx) (f a) Q) : Trip (PN idx) (m >>= f) Q :=
  Trip_bind hm hf

attribute [local irreducible] tryR liftStep charge_liquidation_fee_delta oracle_close_position_core
  oracle_close_position_slice_core touch_account_for_liquidation PN in
/-- **N1 after any liquidation.** Whenever `liquidate_at_oracle` succeeds and reports that it
    liquidated (`Ok(true)`), the liquidated account's PnL is not negative: every loss the close
    realized was paid from capital or written off, so no negative PnL survives to be charged to
    anyone later. Holds for every engine state, every `MAX_ACCOUNTS`, slot and oracle price, on
    the full-close, partial-close, `Overflow`-fallback and post-fee fallback paths. No
    precondition. -/
theorem liquidate_at_oracle_n1 (M idx now o : Nat) (e e' : RiskEngine)
    (h : (liquidate_at_oracle M idx now o).exec e = (.ok true, e')) : 0 ≤ (acct e' idx).pnl := by
  have key : Trip (fun _ => True) (liquidate_at_oracle M idx now o) (fun b e => b = true → PN idx e) := by
    unfold liquidate_at_oracle
    dsimp only
    repeat (first
      | with_reducible exact Trip_pure_false
      | with_reducible exact Trip_pure (fun _ hI _ => hI)
      | with_reducible exact Trip_throw
      | with_reducible exact Trip_throw_bind
      | with_reducible refine closed_ite (q_false _) ?_
      | with_reducible refine Trip_bindPN (charge_PN _ _ _ _) (fun _ => ?_)
      | with_reducible refine Trip_bindPN (core_PN _ _ _) (fun _ => ?_)
      | with_reducible refine Trip_bind (core_T _ _ _ _) (fun _ => ?_)
      | with_reducible refine Trip_bind (slice_TR _ _ _ _ _) (fun _ => ?_)
      | with_reducible refine Trip_bindPN (Trip_modify_PN _ _ (fun _ => rfl)) (fun _ => ?_)
      | with_reducible refine Trip_get_PN (fun _ => ?_)
      | with_reducible refine Trip_pure_bind ?_
      | with_reducible refine Trip_ite (fun _ => ?_) (fun _ => ?_)
      | with_reducible refine Trip_bind Trip_true (fun _ => ?_)
      | (split <;> (try dsimp only [TR]))
      | with_reducible refine Trip_throw_bind
      | (dsimp only; done)
      | dsimp only)
  have h2 := key e true e' trivial h rfl
  unfold PN at h2
  exact h2

/-! ## The position left by a liquidation -/

/-- The position size of slot `idx`. -/
def PosOf (idx : Nat) (e : RiskEngine) : Int := (acct e idx).position_size

theorem pos_setAcct (e : RiskEngine) (idx : Nat) (a : Account) (ha : a.position_size = PosOf idx e) :
    PosOf idx (setAcct e idx a) = PosOf idx e := by
  unfold PosOf
  by_cases hi : idx < e.accounts.size
  · rw [acct_setAcct_ne _ idx idx _ (by exact hi)]; exact ha
  · rw [acct_setAcct_oob _ _ _ (by exact hi)]
    have : acct e idx = default := by simp [acct, Array.getD_eq_getD_getElem?, hi]
    rw [this]

theorem pos_set_pnl (e : RiskEngine) (idx : Nat) (p : Int) : PosOf idx (set_pnl e idx p) = PosOf idx e :=
  pos_setAcct _ idx _ rfl

theorem pos_set_capital (e : RiskEngine) (idx : Nat) (c : Nat) :
    PosOf idx (set_capital e idx c) = PosOf idx e :=
  pos_setAcct _ idx _ rfl

theorem pos_pay_fee_debt (e : RiskEngine) (idx : Nat) :
    PosOf idx (pay_fee_debt_from_capital e idx) = PosOf idx e := by
  unfold pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · rw [pos_setAcct]
      · exact pos_set_capital _ _ _
      · rfl
    · rfl
  · rfl

theorem pos_warmLoss (e : RiskEngine) (idx : Nat) : PosOf idx (warmLoss e idx) = PosOf idx e := by
  unfold warmLoss
  dsimp only
  split
  · generalize hX : (if min (neg_i128_to_u128 (acct e idx).pnl) (acct e idx).capital > 0 then
        set_pnl (set_capital e idx ((acct e idx).capital - min (neg_i128_to_u128 (acct e idx).pnl) (acct e idx).capital)) idx
          (i128_sat_add (acct e idx).pnl (u128_as_i128 (min (neg_i128_to_u128 (acct e idx).pnl) (acct e idx).capital)))
      else e) = X
    have hXp : PosOf idx X = PosOf idx e := by
      rw [← hX]; split
      · rw [pos_set_pnl, pos_set_capital]
      · rfl
    split
    · rw [pos_set_pnl]; exact hXp
    · exact hXp
  · rfl

theorem pos_warmProfit (e e' : RiskEngine) (idx : Nat) (h : warmProfit e idx = .ok e') :
    PosOf idx e' = PosOf idx e := by
  unfold warmProfit at h
  dsimp only at h
  split at h
  · cases h
    rw [pos_setAcct, pos_setAcct]
    · split
      · rw [pos_pay_fee_debt, pos_set_capital, pos_set_pnl]
      · rfl
    all_goals rfl
  · cases h; rfl

theorem pos_settle_warmup (M : Nat) (e e' : RiskEngine) (idx : Nat)
    (h : settle_warmup_to_capital M e idx = .ok e') : PosOf idx e' = PosOf idx e := by
  rw [settle_warmup_split] at h
  split at h
  · cases h
  · rw [pos_warmProfit _ _ _ h, pos_warmLoss]

/-- The position of slot `idx` is zero. -/
def Z (idx : Nat) (e : RiskEngine) : Prop := PosOf idx e = 0

theorem Z_setAcct (e : RiskEngine) (idx : Nat) (a : Account) (ha : a.position_size = 0) :
    Z idx (setAcct e idx a) := by
  unfold Z PosOf
  by_cases hi : idx < e.accounts.size
  · rw [acct_setAcct_ne _ idx idx _ (by exact hi)]; exact ha
  · rw [acct_setAcct_oob _ _ _ (by exact hi)]; rfl

theorem Trip_bindZ {α β : Type} {idx : Nat} {m : EngM α} {f : α → EngM β} {Q : β → RiskEngine → Prop}
    (hm : Trip (Z idx) m (fun _ => Z idx)) (hf : ∀ a, Trip (Z idx) (f a) Q) : Trip (Z idx) (m >>= f) Q :=
  Trip_bind hm hf

theorem Trip_get_Z {β : Type} {idx : Nat} {f : RiskEngine → EngM β} {Q : β → RiskEngine → Prop}
    (h : ∀ e0, Z idx e0 → Trip (Z idx) (f e0) Q) : Trip (Z idx) (get >>= f) Q := by
  intro e b e' hP hx
  rw [exec_bind, exec_get] at hx
  exact h e hP e b e' hP hx

theorem Trip_set_Z {idx : Nat} {x : RiskEngine} (hx : Z idx x) :
    Trip (Z idx) (set x : EngM PUnit) (fun _ => Z idx) :=
  Trip_conseq Trip_set (fun _ h => h) (fun _ e h => by rw [h]; exact hx)

theorem Trip_someOr_Z {α : Type} {idx : Nat} {o : Option α} {err : RiskError} :
    Trip (Z idx) (someOr o err) (fun _ => Z idx) :=
  Trip_conseq Trip_someOr (fun _ h => h) (fun _ _ h => h.1)

theorem closeTail_Z (M idx ab : Nat) (mp : Int) (cb : Nat) :
    Trip (Z idx) (closeTail M idx ab mp cb) (fun _ => Z idx) := by
  unfold closeTail
  refine Trip_bind (Trip_liftStep) (fun _ => ?_)
  refine Trip_get_bind (fun e0 h0 => ?_)
  obtain ⟨e1, hz1, hs⟩ := h0
  have hz0 : Z idx e0 := by
    unfold Z at *; rw [pos_settle_warmup M e1 e0 idx hs]; exact hz1
  dsimp only
  refine Trip_ite (fun _ => ?_) (fun _ => ?_)
  · refine Trip_bind Trip_set (fun _ => ?_)
    refine Trip_get_bind (fun e2 h2 => ?_)
    refine Trip_pure (fun e h => ?_)
    rw [h, h2]; unfold Z; rw [pos_set_pnl]; exact hz0
  · refine Trip_get_bind (fun e2 h2 => ?_)
    refine Trip_pure (fun e h => ?_)
    rw [h, h2]; exact hz0

/-- Helper: every successful whole-position close leaves the position at zero. -/
theorem core_Z (M idx o : Nat) (P : RiskEngine → Prop) :
    Trip P (oracle_close_position_core M idx o) (fun _ => Z idx) := by
  rw [close_core_split]
  refine Trip_get_bind (fun e0 _ => ?_)
  refine Trip_ite (fun hz => ?_) (fun _ => ?_)
  · exact Trip_pure (fun e h => by rw [h]; exact hz)
  · unfold closeRest
    dsimp only
    refine Trip_bind Trip_set (fun _ => ?_)
    refine Trip_conseq (P' := Z idx) ?_ (fun e h => by rw [h]; exact Z_setAcct _ _ _ rfl) (fun _ _ h => h)
    have hX0 := Z_setAcct (set_pnl e0 idx (i128_sat_add (acct e0 idx).pnl
        (match mark_pnl_for_position (acct e0 idx).position_size (acct e0 idx).entry_price o with
          | .ok p => p
          | .error _ => -u128_to_i128_clamped (acct e0 idx).capital))) idx
      { acct (set_pnl e0 idx (i128_sat_add (acct e0 idx).pnl
        (match mark_pnl_for_position (acct e0 idx).position_size (acct e0 idx).entry_price o with
          | .ok p => p
          | .error _ => -u128_to_i128_clamped (acct e0 idx).capital))) idx with position_size := 0, entry_price := o } rfl
    repeat (first
      | with_reducible exact closeTail_Z _ _ _ _ _
      | with_reducible refine Trip_bindZ Trip_someOr_Z (fun _ => ?_)
      | ((with_reducible refine Trip_bindZ (Trip_set_Z ?_) (fun _ => ?_)) <;> try (first | exact hX0 | assumption))
      | with_reducible refine Trip_get_Z (fun _ _ => ?_)
      | with_reducible refine Trip_ite (fun _ => ?_) (fun _ => ?_)
      | (dsimp only; done)
      | dsimp only)

/-- Safe after a liquidation: the position is closed, or above `maintenance + buffer` bps. -/
def Safe (idx o : Nat) (e : RiskEngine) : Prop :=
  Z idx e ∨ is_above_margin_bps_mtm e (acct e idx) o
    (u64_sat_add e.params.maintenance_margin_bps e.params.liquidation_buffer_bps) = true

/-- Helper: the liquidation counter is not part of the margin test. -/
theorem is_above_lifetime (e : RiskEngine) (x : Nat) (a : Account) (o b : Nat) :
    is_above_margin_bps_mtm { e with lifetime_liquidations := x } a o b = is_above_margin_bps_mtm e a o b := rfl

theorem final_mod (idx o : Nat) (e0 : RiskEngine) (h : Safe idx o e0) :
    Trip (fun e => e = e0)
      (modify (fun e => { e with lifetime_liquidations := u64_sat_add e.lifetime_liquidations 1 }) >>=
        fun (_ : PUnit) => (pure true : EngM Bool))
      (fun b e => b = true → Safe idx o e) := by
  intro e b e' hP hx
  subst hP
  have k : (modify (fun e => { e with lifetime_liquidations := u64_sat_add e.lifetime_liquidations 1 }) >>=
        fun (_ : PUnit) => (pure true : EngM Bool)).exec e =
      (.ok true, { e with lifetime_liquidations := u64_sat_add e.lifetime_liquidations 1 }) := rfl
  rw [k] at hx; cases hx
  intro _
  unfold Safe at *
  rcases h with h | h
  · exact Or.inl h
  · right; rw [is_above_lifetime]; exact h

theorem charge_Z (idx t o paid : Nat) :
    Trip (Z idx) (charge_liquidation_fee_delta idx t o paid) (fun _ => Z idx) := by
  intro e a e' h hx
  rw [charge_fee_exec] at hx
  split at hx
  · cases hx
  · split at hx
    · cases hx; exact h
    · split at hx
      · cases hx; exact h
      · cases hx; unfold Z at *; exact (pos_set_capital _ _ _).trans h

theorem Trip_bind_toZ {α β : Type} {P : RiskEngine → Prop} {idx : Nat} {m : EngM α} {f : α → EngM β}
    {Q : β → RiskEngine → Prop} (hm : Trip P m (fun _ => Z idx)) (hf : ∀ a, Trip (Z idx) (f a) Q) :
    Trip P (m >>= f) Q :=
  Trip_bind hm hf

theorem Trip_pure_falseG {P R : RiskEngine → Prop} :
    Trip P (pure false) (fun b e => b = true → R e) :=
  Trip_pure (fun _ _ h => nomatch h)

theorem Trip_pure_true_Z {idx o : Nat} :
    Trip (Z idx) (pure true) (fun b e => b = true → Safe idx o e) :=
  Trip_pure (fun _ h _ => Or.inl h)

theorem Trip_modify_Z (idx : Nat) :
    Trip (Z idx) (modify (fun e => { e with lifetime_liquidations := u64_sat_add e.lifetime_liquidations 1 }) : EngM PUnit)
      (fun _ => Z idx) := by
  intro e a e' h hx
  have k : (modify (fun e => { e with lifetime_liquidations := u64_sat_add e.lifetime_liquidations 1 }) : EngM PUnit).exec e =
    (.ok (), { e with lifetime_liquidations := u64_sat_add e.lifetime_liquidations 1 }) := rfl
  rw [k] at hx; cases hx; exact h

attribute [local irreducible] tryR liftStep charge_liquidation_fee_delta oracle_close_position_core
  oracle_close_position_slice_core touch_account_for_liquidation Z Safe in
/-- **No under-margined remnant.** Whenever `liquidate_at_oracle` succeeds and reports a liquidation
    (`Ok(true)`), the account's position is either fully closed or strictly above the
    `maintenance + buffer` margin at the oracle, AFTER the liquidation fee: a partial
    liquidation never leaves a position the next crank would liquidate again. Holds for every
    engine state, `MAX_ACCOUNTS`, slot, oracle, fee and fee cap (the Kani harness fixed a fee
    cap of 100 000 and one single-account engine). No precondition. -/
theorem liquidate_at_oracle_safe (M idx now o : Nat) (e e' : RiskEngine)
    (h : (liquidate_at_oracle M idx now o).exec e = (.ok true, e')) :
    (acct e' idx).position_size = 0 ∨
      is_above_margin_bps_mtm e' (acct e' idx) o
        (u64_sat_add e'.params.maintenance_margin_bps e'.params.liquidation_buffer_bps) = true := by
  have key : Trip (fun _ => True) (liquidate_at_oracle M idx now o) (fun b e => b = true → Safe idx o e) := by
    unfold liquidate_at_oracle
    dsimp only
    repeat (first
      | with_reducible exact Trip_pure_falseG
      | with_reducible exact Trip_pure_true_Z
      | with_reducible exact Trip_throw
      | with_reducible exact Trip_throw_bind
      | with_reducible refine Trip_bindZ (charge_Z _ _ _ _) (fun _ => ?_)
      | with_reducible refine Trip_bindZ (Trip_modify_Z _) (fun _ => ?_)
      | with_reducible refine Trip_bind_toZ (core_Z _ _ _ _) (fun _ => ?_)
      | (with_reducible refine final_mod _ _ _ ?_
         unfold Safe Z PosOf
         first
           | (left; simpa using ‹¬(acct _ idx).position_size ≠ 0›)
           | (right; simpa using ‹¬(!is_above_margin_bps_mtm _ _ _ _) = true›))
      | with_reducible refine Trip_get_bind (fun _ _ => ?_)
      | with_reducible refine Trip_pure_bind ?_
      | with_reducible refine Trip_ite (fun _ => ?_) (fun _ => ?_)
      | with_reducible refine Trip_bind Trip_true (fun _ => ?_)
      | split
      | (dsimp only; done)
      | dsimp only)
  have h2 := key e true e' trivial h rfl
  unfold Safe Z PosOf at h2
  exact h2

/-! ## No dust after a liquidation -/

/-- Helper: a partial liquidation amount (`is_full_close = false`, nonzero) leaves at least
    `min_liquidation_abs` (the remainder is computed exactly as the slice writes it). -/
theorem compute_partial_rest (e : RiskEngine) (a : Account) (o c : Nat)
    (h : compute_liquidation_close_amount e a o = (c, false)) (hc : c ≠ 0) :
    e.params.min_liquidation_abs ≤ u128_sat_sub (saturating_abs_i128 a.position_size).toNat c := by
  simp only [compute_liquidation_close_amount] at h
  generalize (saturating_abs_i128 a.position_size).toNat = A at *
  generalize u64_sat_add e.params.maintenance_margin_bps e.params.liquidation_buffer_bps = T at *
  generalize account_equity_mtm_at_oracle e a o = E at *
  generalize u128_checked_mul E 10000000000 = on at h
  generalize u128_checked_mul o T = od at h
  generalize e.params.min_liquidation_abs = m at *
  split at h
  · cases h; exact absurd rfl hc
  · cases on with
    | none => simp only at h; cases h
    | some num =>
      cases od with
      | none => simp only at h; cases h
      | some den =>
        simp only at h
        by_cases hz : den = 0
        · simp only [hz, ↓reduceIte] at h; cases h
        · simp only [hz, ↓reduceIte] at h
          generalize u128_sat_sub A (if min (num / den) A > 0 then min (num / den) A - 1 else min (num / den) A) = cl at h
          by_cases hm : u128_sat_sub A cl < m
          · simp only [hm, ↓reduceIte] at h; cases h
          · simp only [hm, ↓reduceIte, Prod.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact Nat.le_of_not_lt hm

/-- No dust: the position is closed or at least `min_liquidation_abs` in magnitude. -/
def Dust (idx : Nat) (e : RiskEngine) : Prop :=
  Z idx e ∨ e.params.min_liquidation_abs ≤ (PosOf idx e).natAbs

theorem Trip_bindD {α β : Type} {idx : Nat} {m : EngM α} {f : α → EngM β} {Q : β → RiskEngine → Prop}
    (hm : Trip (Dust idx) m (fun _ => Dust idx)) (hf : ∀ a, Trip (Dust idx) (f a) Q) : Trip (Dust idx) (m >>= f) Q :=
  Trip_bind hm hf

theorem Trip_get_D {β : Type} {idx : Nat} {f : RiskEngine → EngM β} {Q : β → RiskEngine → Prop}
    (h : ∀ e0, Dust idx e0 → Trip (Dust idx) (f e0) Q) : Trip (Dust idx) (get >>= f) Q := by
  intro e b e' hP hx
  rw [exec_bind, exec_get] at hx
  exact h e hP e b e' hP hx

theorem Trip_set_D {idx : Nat} {x : RiskEngine} (hx : Dust idx x) :
    Trip (Dust idx) (set x : EngM PUnit) (fun _ => Dust idx) :=
  Trip_conseq Trip_set (fun _ h => h) (fun _ e h => by rw [h]; exact hx)

theorem Trip_someOr_D {α : Type} {idx : Nat} {o : Option α} {err : RiskError} :
    Trip (Dust idx) (someOr o err) (fun _ => Dust idx) :=
  Trip_conseq Trip_someOr (fun _ h => h) (fun _ _ h => h.1)

theorem Dust_of_pos {idx : Nat} {e e' : RiskEngine} (hp : PosOf idx e' = PosOf idx e)
    (hm : e'.params = e.params) (h : Dust idx e) : Dust idx e' := by
  unfold Dust Z at *; rw [hp, hm]; exact h

theorem params_pay_fee_debt (e : RiskEngine) (idx : Nat) :
    (pay_fee_debt_from_capital e idx).params = e.params := by
  unfold pay_fee_debt_from_capital
  dsimp only
  split
  · split
    · rfl
    · rfl
  · rfl

theorem params_setAcct (e : RiskEngine) (i : Nat) (a : Account) : (setAcct e i a).params = e.params := rfl
theorem params_set_pnl (e : RiskEngine) (i : Nat) (p : Int) : (set_pnl e i p).params = e.params := rfl
theorem params_set_capital (e : RiskEngine) (i c : Nat) : (set_capital e i c).params = e.params := rfl

theorem params_warmLoss (e : RiskEngine) (idx : Nat) : (warmLoss e idx).params = e.params := by
  unfold warmLoss
  dsimp only
  repeat (first | rfl | rw [params_set_pnl] | rw [params_set_capital] | split)

theorem warm_params (e e' : RiskEngine) (idx : Nat) (h : warmProfit (warmLoss e idx) idx = .ok e') :
    e'.params = e.params := by
  unfold warmProfit at h
  dsimp only at h
  split at h
  · cases h
    rw [params_setAcct, params_setAcct]
    split
    · rw [params_pay_fee_debt, params_set_capital, params_set_pnl]; exact params_warmLoss e idx
    · exact params_warmLoss e idx
  · cases h; exact params_warmLoss e idx

theorem closeTail_D (M idx ab : Nat) (mp : Int) (cb : Nat) :
    Trip (Dust idx) (closeTail M idx ab mp cb) (fun _ => Dust idx) := by
  unfold closeTail
  refine Trip_bind (Trip_liftStep) (fun _ => ?_)
  refine Trip_get_bind (fun e0 h0 => ?_)
  obtain ⟨e1, hz1, hs⟩ := h0
  have hpar : e0.params = e1.params := by
    rw [settle_warmup_split] at hs
    split at hs
    · cases hs
    · exact (warm_params e1 e0 idx hs)
  have hz0 : Dust idx e0 := Dust_of_pos (pos_settle_warmup M e1 e0 idx hs) hpar hz1
  dsimp only
  refine Trip_ite (fun _ => ?_) (fun _ => ?_)
  · refine Trip_bind Trip_set (fun _ => ?_)
    refine Trip_get_bind (fun e2 h2 => ?_)
    refine Trip_pure (fun e h => ?_)
    rw [h, h2]; exact Dust_of_pos (pos_set_pnl _ _ _) rfl hz0
  · refine Trip_get_bind (fun e2 h2 => ?_)
    refine Trip_pure (fun e h => ?_)
    rw [h, h2]; exact hz0

theorem Dust_slice_write (e : RiskEngine) (idx : Nat) (a : Account) (n : Nat) (pos : Int)
    (ha : a.position_size = if pos > 0 then (n : Int) else -(n : Int)) (hn : e.params.min_liquidation_abs ≤ n) :
    Dust idx (setAcct e idx a) := by
  unfold Dust Z PosOf
  by_cases hi : idx < e.accounts.size
  · right; rw [acct_setAcct_ne _ idx idx _ (by exact hi), ha]
    show e.params.min_liquidation_abs ≤ _
    split <;> simp <;> exact hn
  · left; rw [acct_setAcct_oob _ _ _ (by exact hi)]; rfl

/-- Helper: the writes of a partial close leave at least `min_liquidation_abs`. -/
theorem sliceRest_D (M idx o c : Nat) (e : RiskEngine) (pos : Int) (cur cap : Nat) (mk : Int)
    (hn : e.params.min_liquidation_abs ≤ u128_sat_sub cur c) :
    Trip (fun _ => True) (sliceRest M idx o c e pos cur cap mk)
      (fun r e => r.position_was_closed = true → Dust idx e) := by
  have hX0 := Dust_slice_write (set_pnl e idx (i128_sat_add (acct e idx).pnl mk)) idx
    { acct (set_pnl e idx (i128_sat_add (acct e idx).pnl mk)) idx with
      position_size := if pos > 0 then ((u128_sat_sub cur c : Nat) : Int) else -((u128_sat_sub cur c : Nat) : Int) }
    (u128_sat_sub cur c) pos rfl hn
  unfold sliceRest
  dsimp only
  refine Trip_bind Trip_set (fun _ => ?_)
  refine Trip_conseq (P' := Dust idx) ?_ (fun e h => by rw [h]; exact hX0) (fun _ _ h _ => h)
  repeat (first
    | with_reducible exact closeTail_D _ _ _ _ _
    | with_reducible refine Trip_bindD Trip_someOr_D (fun _ => ?_)
    | ((with_reducible refine Trip_bindD (Trip_set_D ?_) (fun _ => ?_)) <;> try (first | exact hX0 | assumption))
    | with_reducible refine Trip_get_D (fun _ _ => ?_)
    | with_reducible refine Trip_ite (fun _ => ?_) (fun _ => ?_)
    | (dsimp only; done)
    | dsimp only)

/-- Helper: the partial close leaves no dust (or delegates to the full close). -/
theorem slice_D (M idx o : Nat) (e0 : RiskEngine)
    (hfull : ¬(compute_liquidation_close_amount e0 (acct e0 idx) o).snd = true)
    (hc : ¬(compute_liquidation_close_amount e0 (acct e0 idx) o).fst = 0) :
    Trip (fun e => e = e0)
      (oracle_close_position_slice_core M idx o (compute_liquidation_close_amount e0 (acct e0 idx) o).fst)
      (fun r e => r.position_was_closed = true → Dust idx e) := by
  have hpair : compute_liquidation_close_amount e0 (acct e0 idx) o =
      ((compute_liquidation_close_amount e0 (acct e0 idx) o).fst, false) := by
    revert hfull; cases compute_liquidation_close_amount e0 (acct e0 idx) o with
    | mk a b => cases b <;> simp
  have hrest := compute_partial_rest _ _ _ _ hpair hc
  generalize (compute_liquidation_close_amount e0 (acct e0 idx) o).fst = c at hrest
  rw [slice_core_split]
  refine Trip_get_bind (fun e1 h1 => ?_)
  subst h1
  dsimp only
  refine Trip_ite (fun _ => ?_) (fun _ => ?_)
  · exact Trip_pure (fun e h hc => by simp [ClosedOutcome.noClose] at hc)
  · refine Trip_ite (fun _ => ?_) (fun _ => ?_)
    · first
        | exact Trip_conseq (core_Z M idx o _) (fun _ h => h) (fun _ _ h _ => Or.inl h)
        | (refine Trip_bind (core_Z M idx o _) (fun r => ?_)
           exact Trip_pure (fun _ h _ => Or.inl h))
    · exact Trip_conseq (sliceRest_D M idx o c e1 _ _ _ _ hrest) (fun _ _ => trivial) (fun _ _ h => h)

/-- What the caught partial close guarantees for the dust rule. -/
def TD (idx : Nat) : Except RiskError ClosedOutcome → RiskEngine → Prop
  | .ok r => fun e => r.position_was_closed = true → Dust idx e
  | .error _ => fun _ => True

theorem slice_TD (M idx o : Nat) (e0 : RiskEngine)
    (hfull : ¬(compute_liquidation_close_amount e0 (acct e0 idx) o).snd = true)
    (hc : ¬(compute_liquidation_close_amount e0 (acct e0 idx) o).fst = 0) :
    Trip (fun e => e = e0)
      (tryR (oracle_close_position_slice_core M idx o (compute_liquidation_close_amount e0 (acct e0 idx) o).fst))
      (TD idx) := by
  intro e x e' hP hx
  rw [tryR_exec] at hx
  have hs := slice_D M idx o e0 hfull hc e
  generalize (oracle_close_position_slice_core M idx o _).exec e = p at hx hs
  obtain ⟨r, s⟩ := p
  rcases r with (y | _) | a
  · cases hx; trivial
  · cases hx
  · cases hx; exact hs a e' hP rfl

theorem closed_iteG {I : RiskEngine → Prop} {r : ClosedOutcome} {X : EngM Bool}
    {Q : Bool → RiskEngine → Prop} (hQ : ∀ e, Q false e) (hX : Trip I X Q) :
    Trip (fun e => r.position_was_closed = true → I e)
      (if (!r.position_was_closed) = true then pure false else X) Q := by
  split
  · exact Trip_pure (fun e _ => hQ e)
  · rename_i hc
    refine Trip_conseq hX (fun e h => h (by simpa using hc)) (fun _ _ h => h)

theorem q_falseG (R : RiskEngine → Prop) : ∀ e, (fun b e => b = true → R e) false e := fun _ h => nomatch h

theorem charge_D (idx t o paid : Nat) :
    Trip (Dust idx) (charge_liquidation_fee_delta idx t o paid) (fun _ => Dust idx) := by
  intro e a e' h hx
  rw [charge_fee_exec] at hx
  split at hx
  · cases hx
  · split at hx
    · cases hx; exact h
    · split at hx
      · cases hx; exact h
      · cases hx; exact Dust_of_pos (pos_set_capital _ _ _) rfl h

theorem Trip_modify_D (idx : Nat) :
    Trip (Dust idx) (modify (fun e => { e with lifetime_liquidations := u64_sat_add e.lifetime_liquidations 1 }) : EngM PUnit)
      (fun _ => Dust idx) := by
  intro e a e' h hx
  have k : (modify (fun e => { e with lifetime_liquidations := u64_sat_add e.lifetime_liquidations 1 }) : EngM PUnit).exec e =
    (.ok (), { e with lifetime_liquidations := u64_sat_add e.lifetime_liquidations 1 }) := rfl
  rw [k] at hx; cases hx; exact h

theorem Trip_pure_true_D {idx : Nat} :
    Trip (Dust idx) (pure true) (fun b e => b = true → Dust idx e) :=
  Trip_pure (fun _ h _ => h)

theorem Trip_pure_true_ZD {idx : Nat} :
    Trip (Z idx) (pure true) (fun b e => b = true → Dust idx e) :=
  Trip_pure (fun _ h _ => Or.inl h)

attribute [local irreducible] tryR liftStep charge_liquidation_fee_delta oracle_close_position_core
  oracle_close_position_slice_core touch_account_for_liquidation Z Dust in
/-- **No dust after a liquidation.** Whenever `liquidate_at_oracle` succeeds and reports a
    liquidation (`Ok(true)`), the account's position is either zero or at least
    `min_liquidation_abs` in magnitude: a partial close never leaves an uneconomic remnant.
    Holds for every engine state, `MAX_ACCOUNTS`, slot, oracle price and parameters (the Kani
    harnesses fixed one engine with a zero fee rate). No precondition. -/
theorem liquidate_at_oracle_no_dust (M idx now o : Nat) (e e' : RiskEngine)
    (h : (liquidate_at_oracle M idx now o).exec e = (.ok true, e')) :
    (acct e' idx).position_size = 0 ∨ e'.params.min_liquidation_abs ≤ (acct e' idx).position_size.natAbs := by
  have key : Trip (fun _ => True) (liquidate_at_oracle M idx now o) (fun b e => b = true → Dust idx e) := by
    unfold liquidate_at_oracle
    dsimp only
    repeat (first
      | with_reducible exact Trip_pure_falseG
      | with_reducible exact Trip_pure_true_D
      | with_reducible exact Trip_pure_true_ZD
      | with_reducible exact Trip_throw
      | with_reducible exact Trip_throw_bind
      | with_reducible refine Trip_bindZ (charge_Z _ _ _ _) (fun _ => ?_)
      | with_reducible refine Trip_bindZ (Trip_modify_Z _) (fun _ => ?_)
      | with_reducible refine Trip_bindD (charge_D _ _ _ _) (fun _ => ?_)
      | with_reducible refine Trip_bindD (Trip_modify_D _) (fun _ => ?_)
      | with_reducible refine Trip_bind_toZ (core_Z _ _ _ _) (fun _ => ?_)
      | ((with_reducible refine Trip_bind (slice_TD _ _ _ _ ?_ ?_) (fun _ => ?_)) <;> try assumption)
      | with_reducible refine closed_iteG (q_falseG _) ?_
      | with_reducible refine Trip_get_Z (fun _ _ => ?_)
      | with_reducible refine Trip_get_D (fun _ _ => ?_)
      | with_reducible refine Trip_get_bind (fun _ _ => ?_)
      | with_reducible refine Trip_pure_bind ?_
      | with_reducible refine Trip_ite (fun _ => ?_) (fun _ => ?_)
      | with_reducible refine Trip_bind Trip_true (fun _ => ?_)
      | (split <;> (try dsimp only [TD]))
      | (dsimp only; done)
      | dsimp only)
  have h2 := key e true e' trivial h rfl
  unfold Dust Z PosOf at h2
  exact h2

/-! ## Corollaries for harnesses 66 and 68 -/

/-- Helper: the saturating `u128` product is monotone in its second factor. -/
theorem mul_u128_mono (x b1 b2 : Nat) (h : b1 ≤ b2) : mul_u128 x b1 ≤ mul_u128 x b2 := by
  have hm : (x : Int) * b1 ≤ (x : Int) * b2 := Int.mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by omega)
  have h1 : 0 ≤ (x : Int) * b1 := Int.mul_nonneg (by omega) (by omega)
  unfold mul_u128 u128_sat_mul satU
  generalize (2 ^ 128 - 1 : Nat) = B
  generalize (x : Int) * b1 = p at *
  generalize (x : Int) * b2 = q at *
  split <;> split <;> (try split) <;> (try split) <;> omega

/-- Helper: being above a margin of `b2` bps implies being above any smaller margin. -/
theorem is_above_mono (e : RiskEngine) (a : Account) (o b1 b2 : Nat) (h : b1 ≤ b2)
    (ha : is_above_margin_bps_mtm e a o b2 = true) : is_above_margin_bps_mtm e a o b1 = true := by
  unfold is_above_margin_bps_mtm at *
  simp only [decide_eq_true_eq] at *
  have := Nat.div_le_div_right (c := 10000)
    (mul_u128_mono (mul_u128 (saturating_abs_i128 a.position_size).toNat o / 1000000) b1 b2 h)
  omega

/-- Helper: `maintenance + buffer` (saturating `u64`) is at least the maintenance rate when that
    rate is a `u64` (`RiskParams` field width). -/
theorem target_ge_mm (m b : Nat) (hm : m < 2 ^ 64) : m ≤ u64_sat_add m b := by
  unfold u64_sat_add satU
  generalize hB : (2 ^ 64 - 1 : Nat) = B
  have : m ≤ B := by omega
  split <;> (try split) <;> omega

/-- **Harness 66, margin half.** After a successful liquidation that leaves a position open, the
    account is above maintenance margin at the oracle, after the fee. Precondition: the
    maintenance rate is a `u64` (`RiskParams.maintenance_margin_bps: u64`). -/
theorem liquidate_at_oracle_partial_above_mm (M idx now o : Nat) (e e' : RiskEngine)
    (hmm : e'.params.maintenance_margin_bps < 2 ^ 64)
    (h : (liquidate_at_oracle M idx now o).exec e = (.ok true, e'))
    (hpos : (acct e' idx).position_size ≠ 0) :
    is_above_maintenance_margin_mtm e' (acct e' idx) o = true := by
  rcases liquidate_at_oracle_safe M idx now o e e' h with h0 | ha
  · exact absurd h0 hpos
  · exact is_above_mono _ _ _ _ _ (target_ge_mm _ _ hmm) ha

/-- **Harness 68.** After any successful liquidation the two invariants the harness checks hold
    together, for every state and value: no dust (position zero or at least
    `min_liquidation_abs`) and N1 (here the stronger PnL ≥ 0). -/
theorem liquidate_at_oracle_dust_n1 (M idx now o : Nat) (e e' : RiskEngine)
    (h : (liquidate_at_oracle M idx now o).exec e = (.ok true, e')) :
    ((acct e' idx).position_size = 0 ∨
      e'.params.min_liquidation_abs ≤ (acct e' idx).position_size.natAbs) ∧
    0 ≤ (acct e' idx).pnl :=
  ⟨liquidate_at_oracle_no_dust M idx now o e e' h, liquidate_at_oracle_n1 M idx now o e e' h⟩

end KaniQ5

end ColadaEngine.Percolator
