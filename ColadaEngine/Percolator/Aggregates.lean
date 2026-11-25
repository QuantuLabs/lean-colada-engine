/-
  O(1) aggregate helpers and the haircut ratio (`colada.rs:893–1000`), plus the account-level
  sums those aggregates must equal (what a full recomputation over the used slots gives).
-/
import ColadaEngine.Percolator.Bitmap

namespace ColadaEngine.Percolator

/-- The account in slot `idx` (`self.accounts[idx]`; `empty_account` past the end, where Rust
    would panic). -/
def acct (e : RiskEngine) (idx : Nat) : Account := e.accounts.getD idx default

/-- Replace the account in slot `idx` (no-op past the end). -/
def setAcct (e : RiskEngine) (idx : Nat) (a : Account) : RiskEngine :=
  { e with accounts := e.accounts.setIfInBounds idx a }

/-- `colada.rs:894` `set_pnl`: write an account's PnL and move `pnl_pos_tot` by the change of
    its positive part (saturating add, then saturating sub). No bounds check in Rust (an index
    `≥ MAX_ACCOUNTS` panics). -/
def set_pnl (e : RiskEngine) (idx : Nat) (new_pnl : Int) : RiskEngine :=
  let old := (acct e idx).pnl
  let old_pos : Nat := if old > 0 then old.toNat else 0
  let new_pos : Nat := if new_pnl > 0 then new_pnl.toNat else 0
  let e := { e with pnl_pos_tot := u128_sat_sub (u128_sat_add e.pnl_pos_tot new_pos) old_pos }
  setAcct e idx { acct e idx with pnl := new_pnl }

/-- `colada.rs:909` `set_capital`: write an account's capital and move `c_tot` by the change
    (saturating in both directions). -/
def set_capital (e : RiskEngine) (idx : Nat) (new_capital : Nat) : RiskEngine :=
  let old := (acct e idx).capital
  let c := if new_capital ≥ old then u128_sat_add e.c_tot (new_capital - old)
           else u128_sat_sub e.c_tot (old - new_capital)
  let e := { e with c_tot := c }
  setAcct e idx { acct e idx with capital := new_capital }

/-- `colada.rs:920` `recompute_aggregates`: `c_tot` and `pnl_pos_tot` recomputed from the used
    slots with saturating sums (open interest and LP aggregates are NOT recomputed). -/
def recompute_aggregates (M : Nat) (e : RiskEngine) : RiskEngine :=
  let (c, p) := for_each_used M e
    (fun _ a (s : Nat × Nat) =>
      (u128_sat_add s.1 a.capital, if a.pnl > 0 then u128_sat_add s.2 a.pnl.toNat else s.2))
    (0, 0)
  { e with c_tot := c, pnl_pos_tot := p }

/-- `colada.rs:953` `signed_residual`: `vault − (c_tot + insurance)` as (sign, magnitude);
    the obligations sum saturates at `u128::MAX`. -/
def signed_residual (vault c_tot insurance : Nat) : Bool × Nat :=
  let obligations := u128_sat_add c_tot insurance
  if vault ≥ obligations then (true, vault - obligations) else (false, obligations - vault)

/-- `colada.rs:936` `haircut_ratio`: the fraction `h_num / h_den` of positive PnL that the
    vault surplus over capital and insurance can pay; `(1, 1)` when nobody has profit. -/
def haircut_ratio (e : RiskEngine) : Nat × Nat :=
  if e.pnl_pos_tot = 0 then (1, 1)
  else
    let (solvent, residual) := signed_residual e.vault e.c_tot e.insurance_fund.balance
    let residual_u := if solvent then residual else 0
    (min residual_u e.pnl_pos_tot, e.pnl_pos_tot)

/-- `colada.rs:966` `effective_pos_pnl`: an account's positive PnL after the haircut,
    `floor(pnl · h_num / h_den)` with a saturating product. -/
def effective_pos_pnl (e : RiskEngine) (pnl : Int) : Nat :=
  if pnl ≤ 0 then 0
  else
    let pos_pnl := pnl.toNat
    let (h_num, h_den) := haircut_ratio e
    if h_den = 0 then pos_pnl else mul_u128 pos_pnl h_num / h_den

/-- `colada.rs:984` `effective_equity`: `max(0, capital + min(pnl, 0) + haircut positive pnl)`,
    each term clamped to `i128` and summed with saturating `i128` additions. -/
def effective_equity (e : RiskEngine) (a : Account) : Nat :=
  let cap_i := u128_to_i128_clamped a.capital
  let neg_pnl := min a.pnl 0
  let eff_pos := effective_pos_pnl e a.pnl
  let eq_i := i128_sat_add (i128_sat_add cap_i neg_pnl) (u128_to_i128_clamped eff_pos)
  if eq_i > 0 then eq_i.toNat else 0

/-! ## What the aggregates must equal -/

/-- The used slots, ascending (`is_used` over `0..MAX_ACCOUNTS`). Kani's `inv_aggregates`
    sums over exactly this list. -/
def usedSlots (M : Nat) (e : RiskEngine) : List Nat := (List.range M).filter (is_used M e)

/-- `Σ g(account)` over the used slots (exact, unbounded). -/
def slotSum (M : Nat) (e : RiskEngine) (g : Account → Nat) : Nat :=
  ((usedSlots M e).map (fun i => g (acct e i))).sum

/-- `Σ g(account)` over the used slots, signed. -/
def slotSumI (M : Nat) (e : RiskEngine) (g : Account → Int) : Int :=
  ((usedSlots M e).map (fun i => g (acct e i))).sum

/-- `Σ capital` over used slots. -/
def sum_capital (M : Nat) (e : RiskEngine) : Nat := slotSum M e (·.capital)
/-- `Σ max(pnl, 0)` over used slots. -/
def sum_pos_pnl (M : Nat) (e : RiskEngine) : Nat := slotSum M e (fun a => clamp_pos_i128 a.pnl)
/-- `Σ |position_size|` over used slots. -/
def sum_abs_pos (M : Nat) (e : RiskEngine) : Nat := slotSum M e (fun a => a.position_size.natAbs)
/-- `Σ position_size` over used LP slots. -/
def sum_lp_pos (M : Nat) (e : RiskEngine) : Int :=
  slotSumI M e (fun a => if a.is_lp then a.position_size else 0)
/-- `Σ |position_size|` over used LP slots. -/
def sum_lp_abs (M : Nat) (e : RiskEngine) : Nat :=
  slotSum M e (fun a => if a.is_lp then a.position_size.natAbs else 0)

/-- Every O(1) aggregate equals the exact account-level quantity it tracks:
    `c_tot`, `pnl_pos_tot`, `total_open_interest` (the three of Kani's `inv_aggregates`),
    `net_lp_pos`, `lp_sum_abs`, `lp_max_abs` (an upper bound only, as documented) and
    `num_used_accounts` (Kani's `inv_structural` S1). -/
def AggregatesExact (M : Nat) (e : RiskEngine) : Prop :=
  e.c_tot = sum_capital M e ∧ e.pnl_pos_tot = sum_pos_pnl M e ∧
  e.total_open_interest = sum_abs_pos M e ∧ e.net_lp_pos = sum_lp_pos M e ∧
  e.lp_sum_abs = sum_lp_abs M e ∧
  (∀ i ∈ usedSlots M e, (acct e i).is_lp → (acct e i).position_size.natAbs ≤ e.lp_max_abs) ∧
  e.num_used_accounts = (usedSlots M e).length

/-- The primary conservation inequality (`spec.md` §3.1 and §7 item 1, Kani `inv_accounting`):
    the vault holds at least all capital plus the insurance fund. -/
def Conservation (e : RiskEngine) : Prop := e.c_tot + e.insurance_fund.balance ≤ e.vault

end ColadaEngine.Percolator
