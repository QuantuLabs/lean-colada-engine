/-
  `percolator/tests/kani.rs` harnesses 120 and 121 (trades at extreme prices and sizes), whose
  states are concrete: the whole harness is evaluated by the kernel on the executable model at
  `MAX_ACCOUNTS = 4`, the value `kani.rs` is compiled with (`colada.rs:28`) and the
  `max_accounts` of its `test_params` (`kani.rs:43`).
-/
import ColadaEngine.Percolator.Kani.Part2Q3
import ColadaEngine.Percolator.Proofs.Trading

namespace ColadaEngine.Percolator.Kani
open ColadaEngine.Percolator

/-- `kani.rs:37` `test_params`. -/
def kaniTestParams : RiskParams where
  warmup_period_slots := 100
  maintenance_margin_bps := 500
  initial_margin_bps := 1000
  trading_fee_bps := 10
  max_accounts := 4
  max_exec_deviation_bps := 1000
  new_account_fee := 0
  risk_reduction_threshold := 0
  maintenance_fee_per_slot := 0
  max_crank_staleness_slots := U64_MAX
  max_funding_rate_bps_per_slot := ABSOLUTE_MAX_FUNDING_RATE_BPS_PER_SLOT
  liquidation_fee_bps := 50
  liquidation_fee_cap := 10000
  liquidation_buffer_bps := 100
  min_liquidation_abs := 100000

/-- The common prefix of harnesses 120 and 121: a fresh engine with the given vault, insurance
    10 000, all three slots at 100, then a user (slot 0) and an LP (slot 1, matcher `[1; 32]`). -/
def kaniTwoAccounts (vault : Nat) : Option (RiskEngine × Nat × Nat) := do
  let e ← RiskEngine.new 4 kaniTestParams
  let e := { e with vault := vault, insurance_fund := { e.insurance_fund with balance := 10000 },
                    current_slot := 100, last_crank_slot := 100,
                    last_full_sweep_start_slot := 100 }
  let (e, user) ← (add_user e 0).toOption
  let (e, lp) ← (add_lp e (Array.replicate 32 1) ZERO32 0).toOption
  pure (e, user, lp)

/-- `kani.rs:6417`: both capitals written directly to 10^15, then `recompute_aggregates`. -/
def h120Setup : Option (RiskEngine × Nat × Nat) := do
  let (e, user, lp) ← kaniTwoAccounts 10000000000000000
  let e := setAcct e user { acct e user with capital := 1000000000000000 }
  let e := setAcct e lp { acct e lp with capital := 1000000000000000 }
  pure (recompute_aggregates 4 e, user, lp)

def h120Trade (price : Nat) : Option (Result RiskEngine) :=
  h120Setup.map fun (e, user, lp) => execute_trade 4 NoOpMatcher e lp user 100 price 100

/-- `kani.rs:6485`: deposits of 10^18 each into a vault of 10 000. -/
def h121Setup : Option (Result (RiskEngine × Nat × Nat)) :=
  (kaniTwoAccounts 10000).map fun (e, user, lp) => do
    let e ← deposit 4 e user 1000000000000000000 100
    let e ← deposit 4 e lp 1000000000000000000 100
    pure (e, user, lp)

def h121Trade (size : Int) : Option (Result RiskEngine) :=
  h121Setup.map fun r => r >>= fun (e, user, lp) =>
    execute_trade 4 NoOpMatcher e lp user 100 1000000 size

/-! ## A kernel-checkable sufficient condition for `CanonInv` -/

/-- The free-list walk from `h`, at most `n + 1` visits (a proof device: it produces the list
    `FreeListOK` asks for). -/
def freeWalk (nf : Array Nat) : Nat → Nat → Option (List Nat)
  | 0, h => if h = U16_MAX then some [] else none
  | n + 1, h => if h = U16_MAX then some [] else (freeWalk nf n (nf.getD h 0)).map (h :: ·)

theorem freeWalk_chain {nf : Array Nat} : ∀ {n h : Nat} {l : List Nat},
    freeWalk nf n h = some l → FreeChain nf h l
  | 0, h, l, hw => by
    unfold freeWalk at hw
    split at hw
    · cases hw; subst_vars; exact .nil
    · cases hw
  | n + 1, h, l, hw => by
    unfold freeWalk at hw
    split at hw
    · cases hw; subst_vars; exact .nil
    · rename_i hne
      cases hr : freeWalk nf n (nf.getD h 0) with
      | none => rw [hr] at hw; cases hw
      | some t =>
        rw [hr] at hw; cases hw
        exact .cons hne (freeWalk_chain hr)

/-- Every conjunct of `CanonInv`, with the free list given and the per-account clause over
    `i < M` (decidable as stated). -/
def CanonParts (M : Nat) (e : RiskEngine) (l : List Nat) : Prop :=
  (e.c_tot = sum_capital M e ∧ e.pnl_pos_tot = sum_pos_pnl M e ∧
    e.total_open_interest = sum_abs_pos M e ∧ e.net_lp_pos = sum_lp_pos M e ∧
    e.lp_sum_abs = sum_lp_abs M e ∧
    (∀ i ∈ usedSlots M e, (acct e i).is_lp = true →
      (acct e i).position_size.natAbs ≤ e.lp_max_abs) ∧
    e.num_used_accounts = (usedSlots M e).length) ∧
  e.c_tot + e.insurance_fund.balance ≤ e.vault ∧ l.Nodup ∧
  (∀ i ∈ l, i < M ∧ is_used M e i = false) ∧ l.length + (usedSlots M e).length = M ∧
  e.accounts.size = M ∧ e.used.size = BITMAP_WORDS M ∧ e.next_free.size = M ∧
  e.vault ≤ U128_MAX ∧
  (e.params.max_accounts = M ∧ e.crank_cursor < M ∧ e.gc_cursor < M ∧ e.liq_cursor < M) ∧
  ∀ i, i < M → (acct e i).reserved_pnl ≤ clamp_pos_i128 (acct e i).pnl ∧
    (acct e i).pnl ≠ I128_MIN ∧ (acct e i).position_size ≠ I128_MIN ∧
    (acct e i).warmup_slope_per_step ≠ U128_MAX

instance (M : Nat) (e : RiskEngine) (l : List Nat) : Decidable (CanonParts M e l) := by
  unfold CanonParts; infer_instance

/-- `true` when the whole canonical invariant holds (checked by evaluation). -/
def canonCheck (M : Nat) (e : RiskEngine) : Bool :=
  match freeWalk e.next_free M e.free_head with
  | some l => decide (CanonParts M e l)
  | none => false

theorem canonCheck_sound {M : Nat} {e : RiskEngine} (h : canonCheck M e = true) :
    CanonInv M e := by
  unfold canonCheck at h
  split at h
  · rename_i l hw
    have hp := of_decide_eq_true h
    obtain ⟨ha, hc, hn, hl, hlen, hs, hus, hnf, hv, hb, hpa⟩ := hp
    refine ⟨⟨ha, hc, ⟨l, freeWalk_chain hw, hn, hl, hlen⟩, hs, hus, hnf, hv⟩, hb, ?_⟩
    intro i hi
    exact hpa i (is_used_lt hi)
  · cases h

/-- `true` when the trade succeeded and its state satisfies the canonical invariant. -/
def okCanon (r : Option (Result RiskEngine)) : Bool :=
  match r with
  | some (.ok e) => canonCheck 4 e
  | _ => false

theorem okCanon_sound {r : Option (Result RiskEngine)} (h : okCanon r = true) :
    ∃ e, r = some (.ok e) ∧ CanonInv 4 e := by
  unfold okCanon at h
  split at h
  · exact ⟨_, rfl, canonCheck_sound h⟩
  · cases h

def isUndercollateralized (r : Option (Result RiskEngine)) : Bool :=
  match r with
  | some (.error .Undercollateralized) => true
  | _ => false

theorem isUndercollateralized_sound {r : Option (Result RiskEngine)}
    (h : isUndercollateralized r = true) : r = some (.error .Undercollateralized) := by
  unfold isUndercollateralized at h
  split at h
  · rfl
  · cases h

/-! ## Harness 120: `proof_gap4_trade_extreme_price_no_panic` (kani.rs:6417) -/

/-- **A size-100 trade at the minimum oracle price 1 goes through and leaves the whole canonical
    invariant**: every unit of capital and insurance stays backed by the vault, the aggregates
    match the accounts, and the slab stays well formed. (Kani asserts the invariant only if the
    trade succeeds; here it does.) -/
theorem kani120_min_price : ∃ e, h120Trade 1 = some (.ok e) ∧ CanonInv 4 e :=
  okCanon_sound (by decide +kernel)

/-- **The same trade at the standard price 10^6**: it succeeds, the user pays a fee of 1 into
    insurance, and the canonical invariant holds. -/
theorem kani120_standard_price : ∃ e, h120Trade 1000000 = some (.ok e) ∧ CanonInv 4 e :=
  okCanon_sound (by decide +kernel)

/-- **The same trade at `MAX_ORACLE_PRICE` = 10^15**: it succeeds (fee 10^8 from a capital of
    10^15) and the canonical invariant holds. -/
theorem kani120_max_price : ∃ e, h120Trade MAX_ORACLE_PRICE = some (.ok e) ∧ CanonInv 4 e :=
  okCanon_sound (by decide +kernel)

/-! ## Harness 121: `proof_gap4_trade_extreme_size_no_panic` (kani.rs:6485) -/

/-- **A one-unit trade between two accounts each holding 10^18 succeeds and keeps the canonical
    invariant** (both deposits of the harness succeed first). -/
theorem kani121_min_size : ∃ e, h121Trade 1 = some (.ok e) ∧ CanonInv 4 e :=
  okCanon_sound (by decide +kernel)

/-- **A trade of `MAX_POSITION_ABS / 2` = 5·10^19 at price 10^6 is refused
    `Undercollateralized`**: its initial margin (10 % of a notional of 5·10^19) exceeds the
    user's 10^18 of capital, so nobody's money moves and Kani's INV branch is never reached. -/
theorem kani121_half_max_size_refused :
    h121Trade ((MAX_POSITION_ABS / 2 : Nat) : Int) = some (.error .Undercollateralized) :=
  isUndercollateralized_sound (by decide +kernel)

/-- **A trade of `MAX_POSITION_ABS` = 10^20 is refused `Undercollateralized`** for the same
    reason (initial margin 10^19 against capital 10^18). -/
theorem kani121_max_size_refused :
    h121Trade (MAX_POSITION_ABS : Int) = some (.error .Undercollateralized) :=
  isUndercollateralized_sound (by decide +kernel)

end ColadaEngine.Percolator.Kani
