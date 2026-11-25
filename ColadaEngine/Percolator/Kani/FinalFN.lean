/-
  `percolator/tests/kani.rs` harnesses 79 (`proof_execute_trade_preserves_inv`) and 96
  (`proof_trade_creates_funding_settled_positions`): the canonical invariant after an opening
  trade through `NoOpMatcher`, for every size and every oracle price.
-/
import ColadaEngine.Percolator.Proofs.TradeCanon6
import ColadaEngine.Percolator.Kani.FinalFF
import ColadaEngine.Percolator.Kani.Part2Q7

namespace ColadaEngine.Percolator.Kani.FN
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani

/-- **An opening trade at the oracle price keeps `canonical_inv`** (`colada.rs:2978` through
    `NoOpMatcher`, `colada.rs:633`), for every engine, every `MAX_ACCOUNTS`, every size and every
    oracle price: when both traders are flat with no reserve, the trade cannot break the
    aggregates, the vault backing, the free list, the cursors or any account's reserve, PnL,
    position or slope bounds.
    Hypotheses: `hinv` — `canonical_inv` before (Kani assumes or asserts it); `hru`, `hrl` — no
    reserve; `hu0`, `hl0` — both traders flat (fresh accounts in the harnesses); `hroom` — the
    positive-PnL total plus the traders' positive PnL is below `2^127` (no saturation in
    `set_pnl`, `colada.rs:898`); `hoi` — the open interest has room for two maximal positions. -/
theorem execute_trade_noop_flat_canon {M : Nat} {e e' : RiskEngine} {l u now o : Nat}
    {size : Int} (hinv : CanonInv M e)
    (hru : (acct e u).reserved_pnl = 0) (hrl : (acct e l).reserved_pnl = 0)
    (hu0 : (acct e u).position_size = 0) (hl0 : (acct e l).position_size = 0)
    (hroom : e.pnl_pos_tot + clamp_pos_i128 (acct e u).pnl + clamp_pos_i128 (acct e l).pnl < 2 ^ 127)
    (hoi : e.total_open_interest + 2 * MAX_POSITION_ABS ≤ U128_MAX)
    (h : execute_trade M NoOpMatcher e l u now o size = .ok e') : CanonInv M e' := by
  refine TradeCanon.execute_trade_canon_noReserve hinv hru hrl (fun ex hx => ?_) h
  unfold NoOpMatcher at hx
  cases hx
  rw [← tl_acc_eq] at hu0 hl0 hroom
  exact TradeCanon.noSat_flat_at_oracle hu0 hl0 hroom hoi

/-- The facts of a harness state that `execute_trade_noop_flat_canon` needs, checked by
    evaluation: the whole canonical invariant, two distinct slots, both flat, no reserve, no
    PnL, a zero positive-PnL total and zero open interest. -/
def flatOpenReady (r : Option (RiskEngine × Nat × Nat)) : Bool :=
  match r with
  | some (e, user, lp) =>
    canonCheck 4 e && decide ((acct e user).reserved_pnl = 0) &&
      decide ((acct e lp).reserved_pnl = 0) && decide ((acct e user).position_size = 0) &&
      decide ((acct e lp).position_size = 0) && decide ((acct e user).pnl = 0) &&
      decide ((acct e lp).pnl = 0) && decide (e.pnl_pos_tot = 0) &&
      decide (e.total_open_interest = 0)
  | none => false

theorem flatOpenReady_sound {r : Option (RiskEngine × Nat × Nat)} (h : flatOpenReady r = true) :
    ∃ e user lp, r = some (e, user, lp) ∧ CanonInv 4 e ∧ (acct e user).reserved_pnl = 0 ∧
      (acct e lp).reserved_pnl = 0 ∧ (acct e user).position_size = 0 ∧
      (acct e lp).position_size = 0 ∧ (acct e user).pnl = 0 ∧ (acct e lp).pnl = 0 ∧
      e.pnl_pos_tot = 0 ∧ e.total_open_interest = 0 := by
  unfold flatOpenReady at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact ⟨_, _, _, rfl, canonCheck_sound hc, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · cases h

/-- `execute_trade_noop_flat_canon` on a harness state with the facts of `flatOpenReady`. -/
theorem flat_open_canon {e e' : RiskEngine} {user lp now o : Nat} {size : Int}
    (hinv : CanonInv 4 e) (hru : (acct e user).reserved_pnl = 0) (hrl : (acct e lp).reserved_pnl = 0)
    (hu0 : (acct e user).position_size = 0) (hl0 : (acct e lp).position_size = 0)
    (hpu : (acct e user).pnl = 0) (hpl : (acct e lp).pnl = 0) (hp : e.pnl_pos_tot = 0)
    (ho : e.total_open_interest = 0)
    (h : execute_trade 4 NoOpMatcher e lp user now o size = .ok e') : CanonInv 4 e' :=
  execute_trade_noop_flat_canon hinv hru hrl hu0 hl0
    (by rw [hpu, hpl, hp]; decide) (by rw [ho]; decide) h

/-! ## Harness 79 `proof_execute_trade_preserves_inv` (kani.rs:3920) -/

/-- `kani.rs:3921–3935`: vault 100 000, insurance 10 000, slots at 100, a user (slot 0) and an
    LP (slot 1) whose capitals are written to 10 000 and 50 000, then `recompute_aggregates`. -/
def h79Setup : Option (RiskEngine × Nat × Nat) := do
  let (e, user, lp) ← kaniTwoAccounts 100000
  let e := setAcct e user { acct e user with capital := 10000 }
  let e := setAcct e lp { acct e lp with capital := 50000 }
  pure (recompute_aggregates 4 e, user, lp)

theorem h79_ready : flatOpenReady h79Setup = true := by decide +kernel

/-- **Harness 79, for every size and every oracle price** (Kani: `|size| ≤ 100`, oracle in
    `[900 000, 1 100 000]`): on the harness's state — which satisfies `canonical_inv`, the
    harness's own assumption, checked here by evaluation — every successful `execute_trade`
    through `NoOpMatcher` leaves `canonical_inv` true, the user's position at exactly `+size` and
    the LP's at exactly `−size`. -/
theorem kani79_inv_positions {size : Int} {o : Nat} {e' : RiskEngine} :
    ∃ e user lp, h79Setup = some (e, user, lp) ∧ CanonInv 4 e ∧
      (execute_trade 4 NoOpMatcher e lp user 100 o size = .ok e' →
        CanonInv 4 e' ∧ (acct e' user).position_size = (acct e user).position_size + size ∧
        (acct e' lp).position_size = (acct e lp).position_size - size) := by
  obtain ⟨e, user, lp, hs, hinv, h1, h2, h3, h4, h5, h6, h7, h8⟩ := flatOpenReady_sound h79_ready
  refine ⟨e, user, lp, hs, hinv, fun h => ⟨flat_open_canon hinv h1 h2 h3 h4 h5 h6 h7 h8 h, ?_⟩⟩
  have hp := Q7.execute_trade_noop_settled hinv.1.2.2.2.1 h
  rw [← tl_acc_eq]
  exact ⟨hp.2.1, hp.2.2.1⟩

/-! ## Harness 96 `proof_trade_creates_funding_settled_positions` (kani.rs:4699) -/

/-- `kani.rs:4700–4713`: vault 100 000, insurance 10 000, slots at 100, a user (slot 0) and an
    LP (slot 1), then deposits of 10 000 (user) and 50 000 (LP) at slot 100. -/
def h96Setup : Option (RiskEngine × Nat × Nat) :=
  match kaniTwoAccounts 100000 with
  | some (e, user, lp) =>
    match deposit 4 e user 10000 100 with
    | .ok e => match deposit 4 e lp 50000 100 with
      | .ok e => some (e, user, lp)
      | .error _ => none
    | .error _ => none
  | none => none

theorem h96_ready : flatOpenReady h96Setup = true := by decide +kernel

/-- **Harness 96, for every size** (Kani: size in `[50, 200]`): the state built by the public
    API (both deposits succeed) satisfies `canonical_inv` (the harness's first assertion), and
    every successful `execute_trade` through `NoOpMatcher` at oracle 10^6 leaves `canonical_inv`
    true, both positions non-zero (exactly `+size` and `−size`) and both accounts funding-settled
    at the global index. -/
theorem kani96_inv {size : Int} {e' : RiskEngine} :
    ∃ e user lp, h96Setup = some (e, user, lp) ∧ CanonInv 4 e ∧
      (execute_trade 4 NoOpMatcher e lp user 100 1000000 size = .ok e' →
        CanonInv 4 e' ∧ (acct e' user).position_size = size ∧
        (acct e' lp).position_size = -size ∧ size ≠ 0 ∧
        (acct e' user).funding_index = e'.funding_index_qpb_e6 ∧
        (acct e' lp).funding_index = e'.funding_index_qpb_e6) := by
  obtain ⟨e, user, lp, hs, hinv, h1, h2, h3, h4, h5, h6, h7, h8⟩ := flatOpenReady_sound h96_ready
  refine ⟨e, user, lp, hs, hinv, fun h => ⟨flat_open_canon hinv h1 h2 h3 h4 h5 h6 h7 h8 h, ?_⟩⟩
  obtain ⟨hz, hpu, hpl, hsu, hsl, _⟩ := Q7.execute_trade_noop_settled hinv.1.2.2.2.1 h
  rw [← tl_acc_eq] at h3 h4
  rw [← tl_acc_eq]
  refine ⟨by rw [hpu, h3]; omega, by rw [hpl, h4]; omega, hz, hsu, hsl⟩

end ColadaEngine.Percolator.Kani.FN
