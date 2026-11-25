/-
  `percolator/src/colada.rs` lines 2867–3565 (Trading): equity and margin predicates,
  `execute_trade`, `settle_loss_only`, `settle_warmup_to_capital`.

  Local copies of `settle_maintenance_fee` (line 1190) and `touch_account_full` (line 2604) sit
  between the definitions they need, in `namespace ColadaEngine.Percolator.Local`.
-/
import ColadaEngine.Percolator.Utilities

namespace ColadaEngine.Percolator
open Local

/-! ## Equity and margin (`colada.rs:2877–2975`) -/

/-- `colada.rs:2877` `account_equity`: realised-only equity `max(0, capital + pnl)`, saturating.
    (`&self` is unused by the Rust body.) -/
def account_equity (a : Account) : Nat :=
  if a.pnl ≥ 0 then u128_sat_add a.capital a.pnl.toNat
  else u128_sat_sub a.capital (neg_i128_to_u128 a.pnl)

/-- `colada.rs:2898–2905`: pay `debt` out of the three positive buckets in order
    (`for value in &mut positive { paid = min(*value, debt); … }`). -/
def payDebt3 (p : Nat × Nat × Nat) (debt : Nat) : Nat × Nat × Nat :=
  let pa := min p.1 debt
  let debt := debt - pa
  let pb := min p.2.1 debt
  let debt := debt - pb
  let pc := min p.2.2 debt
  (p.1 - pa, p.2.1 - pb, p.2.2 - pc)

/-- `colada.rs:2892` `account_equity_mtm_at_oracle`: mark-to-market equity at the oracle price
    with positive PnL haircut, minus fee debt; 0 if the mark PnL overflows. -/
def account_equity_mtm_at_oracle (e : RiskEngine) (a : Account) (oracle_price : Nat) : Nat :=
  match mark_pnl_for_position a.position_size a.entry_price oracle_price with
  | .error _ => 0
  | .ok mark =>
    let pnl := a.pnl
    let positive := (a.capital, effective_pos_pnl e pnl, clamp_pos_i128 mark)
    let positive := payDebt3 positive (min pnl 0).natAbs
    let positive := payDebt3 positive (min mark 0).natAbs
    let eq := u128_sat_add (u128_sat_add positive.1 positive.2.1) positive.2.2
    let fee_debt := if a.fee_credits < 0 then neg_i128_to_u128 a.fee_credits else 0
    u128_sat_sub eq fee_debt

/-- `mul_u128(saturating_abs_i128(pos) as u128, oracle_price as u128) / 1_000_000`: the notional
    value of a position at a price (written inline at lines 2928, 2960, 2856, 3277, 3326). -/
def notionalAt (pos : Int) (price : Nat) : Nat :=
  mul_u128 (saturating_abs_i128 pos).toNat price / 1000000

/-- `colada.rs:2924` `is_above_margin_bps_mtm`: equity strictly above `bps` of the notional. -/
def is_above_margin_bps_mtm (e : RiskEngine) (a : Account) (oracle_price bps : Nat) : Bool :=
  let equity := account_equity_mtm_at_oracle e a oracle_price
  let position_value := notionalAt a.position_size oracle_price
  let margin_required := mul_u128 position_value bps / 10000
  decide (equity > margin_required)

/-- `colada.rs:2941` `is_above_maintenance_margin_mtm`. -/
def is_above_maintenance_margin_mtm (e : RiskEngine) (a : Account) (oracle_price : Nat) : Bool :=
  is_above_margin_bps_mtm e a oracle_price e.params.maintenance_margin_bps

/-- `colada.rs:2953` `liq_priority_score` (private): how far the account is below maintenance
    margin (0 when flat or above). -/
def liq_priority_score (e : RiskEngine) (a : Account) (oracle_price : Nat) : Nat :=
  if a.position_size = 0 then 0
  else
    let equity := account_equity_mtm_at_oracle e a oracle_price
    let pos_value := notionalAt a.position_size oracle_price
    let maint := mul_u128 pos_value e.params.maintenance_margin_bps / 10000
    if equity ≥ maint then 0 else maint - equity

end ColadaEngine.Percolator

namespace ColadaEngine.Percolator.Local
open ColadaEngine.Percolator

/-- `colada.rs:1209–1240` (part of `settle_maintenance_fee`, local copy): with `dt > 0` slots
    elapsed, charge `fee_per_slot × dt` against fee credits and pay any resulting debt from
    capital into insurance. Returns the amount paid from capital. `due as i128` and `pay as i128`
    are `as` casts (wrapping). -/
def maintenanceFeeCharge (e : RiskEngine) (idx now_slot dt : Nat) : RiskEngine × Nat :=
  let due := u128_sat_mul e.params.maintenance_fee_per_slot dt
  let e := modAcc e idx fun a =>
    { a with last_fee_slot := now_slot,
             fee_credits := i128_sat_sub a.fee_credits (u128_as_i128 due) }
  if (acc e idx).fee_credits < 0 then
    let owed := neg_i128_to_u128 (acc e idx).fee_credits
    let current_cap := (acc e idx).capital
    let pay := min owed current_cap
    let e := set_capital e idx (u128_sat_sub current_cap pay)
    let e := creditInsurance e pay
    let e := modAcc e idx fun a =>
      { a with fee_credits := i128_sat_add a.fee_credits (u128_as_i128 pay) }
    (e, pay)
  else (e, 0)

/-- `colada.rs:1190` `settle_maintenance_fee` (local copy): charge the maintenance fee accrued
    since `last_fee_slot` (`maintenanceFeeCharge`), then refuse if a position is left at or below
    maintenance margin. Returns the amount paid from capital. -/
def settle_maintenance_fee (M : Nat) (e : RiskEngine) (idx now_slot oracle_price : Nat) :
    Result (RiskEngine × Nat) :=
  if idx ≥ M || !is_used M e idx then .error .Unauthorized
  else
    let dt := u64_sat_sub now_slot (acc e idx).last_fee_slot
    if dt = 0 then .ok (e, 0)
    else
      let r := maintenanceFeeCharge e idx now_slot dt
      if (acc r.1 idx).position_size ≠ 0 ∧
          !is_above_maintenance_margin_mtm r.1 (acc r.1 idx) oracle_price then
        .error .Undercollateralized
      else .ok r

end ColadaEngine.Percolator.Local

namespace ColadaEngine.Percolator
open Local

/-! ## Loss settlement and warmup conversion (`colada.rs:3458–3565`) -/

/-- `colada.rs:3466–3473` (and 3501–3508): pay as much of the loss as capital covers
    (`pay as i128` is an `as` cast). -/
def lossPayStep (e : RiskEngine) (idx : Nat) : RiskEngine :=
  let pnl := (acc e idx).pnl
  let need := neg_i128_to_u128 pnl
  let capital := (acc e idx).capital
  let pay := min need capital
  if pay > 0 then
    let e := set_capital e idx (capital - pay)
    set_pnl e idx (i128_sat_add pnl (u128_as_i128 pay))
  else e

/-- `colada.rs:3462–3478` (repeated verbatim at 3497–3513): negative PnL is paid from capital;
    whatever capital cannot cover is written off (PnL set to 0). -/
def settleLossCore (e : RiskEngine) (idx : Nat) : RiskEngine :=
  if (acc e idx).pnl < 0 then
    let e := lossPayStep e idx
    if (acc e idx).pnl < 0 then set_pnl e idx 0 else e
  else e

/-- `colada.rs:3458` `settle_loss_only`: realise an account's loss against its capital and write
    off the uncovered rest. -/
def settle_loss_only (M : Nat) (e : RiskEngine) (idx : Nat) : Result RiskEngine :=
  if !is_used M e idx then .error .AccountNotFound else .ok (settleLossCore e idx)

/-- `colada.rs:3515–3562`: the profit-conversion half of `settle_warmup_to_capital`. The matured
    profit `x` leaves PnL and `floor(x · h_num / h_den)` enters capital. `pnl - (x as i128)`
    cannot overflow (`x ≤ AvailGross ≤ pnl`). -/
def warmupConvertCore (e : RiskEngine) (idx : Nat) : RiskEngine :=
  let pnl := (acc e idx).pnl
  if pnl > 0 then
    let positive_pnl := pnl.toNat
    let reserved := (acc e idx).reserved_pnl
    let avail_gross := u128_sat_sub positive_pnl reserved
    let started_at := (acc e idx).warmup_started_at_slot
    let elapsed := u64_sat_sub e.current_slot started_at
    let slope := (acc e idx).warmup_slope_per_step
    let cap := warmup_cap_for e avail_gross slope elapsed
    let x := min avail_gross cap
    let e :=
      if x > 0 then
        let h := haircut_ratio e
        let y := if h.2 = 0 then x else mul_u128 x h.1 / h.2
        let e := set_pnl e idx (pnl - u128_as_i128 x)
        let new_cap := add_u128 (acc e idx).capital y
        let e := set_capital e idx new_cap
        pay_fee_debt_from_capital e idx
      else e
    let cs := e.current_slot
    let e := modAcc e idx fun a => { a with warmup_started_at_slot := cs }
    let new_avail := availGross (acc e idx)
    let slope :=
      if e.params.warmup_period_slots > 0 then new_avail / e.params.warmup_period_slots
      else new_avail
    modAcc e idx fun a => { a with warmup_slope_per_step := slope }
  else e

/-- `colada.rs:3490` `settle_warmup_to_capital`: settle losses, then convert matured profit to
    capital at the haircut ratio and restart the warmup clock. -/
def settle_warmup_to_capital (M : Nat) (e : RiskEngine) (idx : Nat) : Result RiskEngine :=
  if !is_used M e idx then .error .AccountNotFound
  else .ok (warmupConvertCore (settleLossCore e idx) idx)

end ColadaEngine.Percolator

namespace ColadaEngine.Percolator.Local
open ColadaEngine.Percolator

/-- `colada.rs:2604` `touch_account_full` (local copy): funding, mark, maintenance fee, warmup,
    fee-debt sweep, then a maintenance-margin check. -/
def touch_account_full (M : Nat) (e : RiskEngine) (idx now_slot oracle_price : Nat) :
    Result RiskEngine := do
  let e ← set_current_slot_monotonic e now_slot
  let e ← touch_account M e idx
  let old_avail_gross := availGross (acc e idx)
  let e ← settle_mark_to_oracle M e idx oracle_price
  let new_avail_gross := availGross (acc e idx)
  let e ← restartWarmupIf M e idx (decide (new_avail_gross > old_avail_gross))
  let (e, _) ← settle_maintenance_fee M e idx now_slot oracle_price
  let e ← settle_warmup_to_capital M e idx
  let e := pay_fee_debt_from_capital e idx
  if (acc e idx).position_size ≠ 0 then
    if !is_above_maintenance_margin_mtm e (acc e idx) oracle_price then
      throw .Undercollateralized
  pure e

end ColadaEngine.Percolator.Local

namespace ColadaEngine.Percolator
open Local

/-! ## `execute_trade` (`colada.rs:2978`) -/

/-- `colada.rs:3125–3133`: the trading fee, `ceil(notional · trading_fee_bps / 10_000)` with
    `notional = floor(|exec_size| · exec_price / 10^6)`; 0 when either factor is 0.
    `Overflow` if the saturated product plus 9 999 overflows `u128`. -/
def tradeFee (trading_fee_bps exec_price : Nat) (exec_size : Int) : Result Nat :=
  let notional := notionalAt exec_size exec_price
  if notional > 0 ∧ trading_fee_bps > 0 then do
    let v ← okOr (u128_checked_add (mul_u128 notional trading_fee_bps) 9999) .Overflow
    pure (v / 10000)
  else pure 0

/-- `colada.rs:3186–3194` (and again 3368–3375): `pnl_pos_tot` after replacing the two accounts'
    positive PnL, in the Rust order of saturating steps. -/
def projectPnlPosTot (pnl_pos_tot old_user new_user old_lp new_lp : Nat) : Nat :=
  u128_sat_sub (u128_sat_add (u128_sat_sub (u128_sat_add pnl_pos_tot new_user) old_user) new_lp)
    old_lp

/-- `colada.rs:3196–3209`: the haircut `(h_num, h_den)` recomputed on the projected
    `pnl_pos_tot` (vault, `c_tot` and insurance as before the fee move). -/
def projectedHaircut (e : RiskEngine) (projected : Nat) : Nat × Nat :=
  if projected = 0 then (1, 1)
  else
    let r := signed_residual e.vault e.c_tot e.insurance_fund.balance
    let residual_u := if r.1 then r.2 else 0
    (min residual_u projected, projected)

/-- `colada.rs:3212` the closure `eff_pos_pnl_inline`: positive PnL after the projected haircut. -/
def effPosInline (h : Nat × Nat) (pnl : Int) : Nat :=
  if pnl ≤ 0 then 0
  else if h.2 = 0 then pnl.toNat else mul_u128 pnl.toNat h.1 / h.2

/-- `colada.rs:3228–3250` / `3257–3275`: one side's post-trade equity for the margin check,
    `max(0, capital + min(pnl, 0) + eff_pos(pnl))` (saturating `i128`) minus fee debt. -/
def tradeSideEquity (h : Nat × Nat) (capital : Nat) (new_pnl fee_credits : Int) : Nat :=
  let eq_i := i128_sat_add (i128_sat_add (u128_to_i128_clamped capital) (min new_pnl 0))
    (u128_to_i128_clamped (effPosInline h new_pnl))
  let equity := if eq_i > 0 then eq_i.toNat else 0
  let fee_debt := if fee_credits < 0 then neg_i128_to_u128 fee_credits else 0
  u128_sat_sub equity fee_debt

/-- `colada.rs:3280–3291` / `3329–3339`: risk-increasing for the margin check = the absolute
    position grows or the position crosses zero. -/
def tradeRiskIncreasing (old_pos new_pos : Int) : Bool :=
  decide (saturating_abs_i128 new_pos > saturating_abs_i128 old_pos) ||
    decide ((old_pos > 0 ∧ new_pos < 0) ∨ (old_pos < 0 ∧ new_pos > 0))

/-- `colada.rs:3292–3297` / `3340–3345`: the margin a side must strictly exceed. -/
def tradeMarginRequired (p : RiskParams) (old_pos new_pos : Int) (oracle_price : Nat) : Nat :=
  let position_value := notionalAt new_pos oracle_price
  let margin_bps :=
    if tradeRiskIncreasing old_pos new_pos then p.initial_margin_bps else p.maintenance_margin_bps
  mul_u128 position_value margin_bps / 10000

/-- `colada.rs:2992–3031`: the checks before the matcher is called, on the engine whose clock
    `set_current_slot_monotonic` (2989) has just advanced — crank freshness, both slots used,
    oracle price and requested size in bounds, LP and user kinds, and the full-sweep freshness
    gate when the REQUEST grows either side's absolute position. -/
def tradeChecks (M : Nat) (e : RiskEngine) (lp_idx user_idx now_slot oracle_price : Nat)
    (size : Int) : Result Unit :=
  require_fresh_crank e now_slot >>= fun _ =>
  if !is_used M e lp_idx || !is_used M e user_idx then .error .AccountNotFound
  else if oracle_price = 0 ∨ oracle_price > MAX_ORACLE_PRICE then .error .Overflow
  else if size = 0 ∨ size = I128_MIN then .error .Overflow
  else if saturating_abs_i128 size > (MAX_POSITION_ABS : Int) then .error .Overflow
  else if !(acc e lp_idx).is_lp then .error .AccountKindMismatch
  else if !(acc e user_idx).is_user then .error .AccountKindMismatch
  else
    let old_user_pos := (acc e user_idx).position_size
    let old_lp_pos := (acc e lp_idx).position_size
    let new_user_pos := i128_sat_add old_user_pos size
    let new_lp_pos := i128_sat_sub old_lp_pos size
    let user_inc := decide (saturating_abs_i128 new_user_pos > saturating_abs_i128 old_user_pos)
    let lp_inc := decide (saturating_abs_i128 new_lp_pos > saturating_abs_i128 old_lp_pos)
    if user_inc || lp_inc then require_recent_full_sweep e now_slot else .ok ()

/-- `colada.rs:3046–3074`: the trust boundary on the matcher's output. `false` is the no-fill
    early return (`exec_size == 0`, `Ok(())`); `true` lets the fill proceed. -/
def validateExecution (e : RiskEngine) (oracle_price : Nat) (size : Int) (x : TradeExecution) :
    Result Bool :=
  if x.price = 0 ∨ x.price > MAX_ORACLE_PRICE then .error .InvalidMatchingEngine
  else validate_exec_price_deviation e oracle_price x.price >>= fun _ =>
  if x.size = 0 then .ok false
  else if x.size = I128_MIN then .error .InvalidMatchingEngine
  else if saturating_abs_i128 x.size > (MAX_POSITION_ABS : Int) then .error .InvalidMatchingEngine
  else if decide (x.size > 0) != decide (size > 0) then .error .InvalidMatchingEngine
  else if saturating_abs_i128 x.size > saturating_abs_i128 size then .error .InvalidMatchingEngine
  else .ok true

/-- `colada.rs:3079–3122`: funding, mark-to-oracle, warmup restart and maintenance fees for both
    sides. Returns the engine and both sides' `AvailGross` after the mark. -/
def tradeSettle (M : Nat) (e : RiskEngine) (lp_idx user_idx now_slot oracle_price : Nat) :
    Result (RiskEngine × Nat × Nat) := do
  let e ← touch_account M e user_idx
  let e ← touch_account M e lp_idx
  let user_old_avail := availGross (acc e user_idx)
  let lp_old_avail := availGross (acc e lp_idx)
  let e ← settle_mark_to_oracle M e user_idx oracle_price
  let e ← settle_mark_to_oracle M e lp_idx oracle_price
  let user_new_avail := availGross (acc e user_idx)
  let lp_new_avail := availGross (acc e lp_idx)
  let e ← restartWarmupIf M e user_idx (decide (user_new_avail > user_old_avail))
  let e ← restartWarmupIf M e lp_idx (decide (lp_new_avail > lp_old_avail))
  let (e, _) ← settle_maintenance_fee M e user_idx now_slot oracle_price
  let (e, _) ← settle_maintenance_fee M e lp_idx now_slot oracle_price
  pure (e, user_new_avail, lp_new_avail)

/-- The two legs of a fill as computed at `colada.rs:3136–3184`. -/
structure TradeLegs where
  new_user_position : Int
  new_lp_position : Int
  new_user_pnl : Int
  new_lp_pnl : Int
  new_user_capital : Nat
  deriving DecidableEq, Repr

/-- `colada.rs:3136–3184`: new positions (user `+exec_size`, LP `−exec_size`, checked and bounded
    by `MAX_POSITION_ABS`), the trade PnL `t = (oracle − exec_price)·exec_size / 10^6` (truncated)
    booked `+t` to the user and `−t` to the LP, and the fee taken from the user's capital. -/
def tradeLegs (user lp : Account) (oracle_price exec_price fee : Nat) (exec_size : Int) :
    Result TradeLegs := do
  let new_user_position ← okOr (i128_checked_add user.position_size exec_size) .Overflow
  let new_lp_position ← okOr (i128_checked_sub lp.position_size exec_size) .Overflow
  if saturating_abs_i128 new_user_position > (MAX_POSITION_ABS : Int) ∨
      saturating_abs_i128 new_lp_position > (MAX_POSITION_ABS : Int) then throw .Overflow
  let price_diff ← okOr (i128_checked_sub oracle_price exec_price) .Overflow
  let t ← okOr (i128_checked_mul price_diff exec_size) .Overflow
  let trade_pnl ← okOr (i128_checked_div t 1000000) .Overflow
  let new_user_pnl ← okOr (i128_checked_add user.pnl trade_pnl) .Overflow
  let new_lp_pnl ← okOr (i128_checked_sub lp.pnl trade_pnl) .Overflow
  let new_user_capital ← okOr (u128_checked_sub user.capital fee) .InsufficientBalance
  pure { new_user_position, new_lp_position, new_user_pnl, new_lp_pnl, new_user_capital }

/-- `colada.rs:3186–3348`: the post-trade margin checks with the haircut recomputed on the
    projected `pnl_pos_tot`. -/
def tradeMarginChecks (e : RiskEngine) (user lp : Account) (oracle_price : Nat) (g : TradeLegs) :
    Result Unit := do
  let projected := projectPnlPosTot e.pnl_pos_tot (posPart user.pnl) (posPart g.new_user_pnl)
    (posPart lp.pnl) (posPart g.new_lp_pnl)
  let h := projectedHaircut e projected
  if g.new_user_position ≠ 0 then
    if tradeSideEquity h g.new_user_capital g.new_user_pnl user.fee_credits ≤
        tradeMarginRequired e.params user.position_size g.new_user_position oracle_price then
      throw .Undercollateralized
  if g.new_lp_position ≠ 0 then
    if tradeSideEquity h lp.capital g.new_lp_pnl lp.fee_credits ≤
        tradeMarginRequired e.params lp.position_size g.new_lp_position oracle_price then
      throw .Undercollateralized

/-- `colada.rs:3381–3393` and `3402–3412`: move an incrementally maintained sum from `old_v` to
    `new_v` — an increase is added saturating, a decrease is subtracted checked (`Overflow` if the
    aggregate is smaller than the decrease). -/
def deltaUpdate (v old_v new_v : Nat) : Result Nat :=
  if new_v > old_v then .ok (u128_sat_add v (new_v - old_v))
  else okOr (u128_checked_sub v (old_v - new_v)) .Overflow

/-- `colada.rs:3350–3416`: commit both legs, the fee (user capital → insurance, also credited to
    the user's `fee_credits`), and the aggregates `c_tot`, `pnl_pos_tot`, `total_open_interest`,
    `net_lp_pos`, `lp_sum_abs`, `lp_max_abs`. `old_user_pos`/`old_lp_pos` are the positions read
    at line 3019. -/
def tradeCommit (e : RiskEngine) (lp_idx user_idx oracle_price fee : Nat)
    (old_user_pos old_lp_pos : Int) (g : TradeLegs) : Result RiskEngine := do
  let user := acc e user_idx
  let lp := acc e lp_idx
  let insurance_fund : InsuranceFund :=
    { fee_revenue := add_u128 e.insurance_fund.fee_revenue fee
      balance := add_u128 e.insurance_fund.balance fee }
  let user' : Account :=
    { user with fee_credits := i128_sat_add user.fee_credits (u128_as_i128 fee),
                pnl := g.new_user_pnl, position_size := g.new_user_position,
                entry_price := oracle_price, capital := g.new_user_capital }
  let lp' : Account :=
    { lp with pnl := g.new_lp_pnl, position_size := g.new_lp_position,
              entry_price := oracle_price }
  let e := setAcc (setAcc e user_idx user') lp_idx lp'
  let e := { e with insurance_fund := insurance_fund, c_tot := u128_sat_sub e.c_tot fee,
                    pnl_pos_tot := projectPnlPosTot e.pnl_pos_tot (posPart user.pnl)
                      (posPart g.new_user_pnl) (posPart lp.pnl) (posPart g.new_lp_pnl) }
  let old_oi := (saturating_abs_i128 old_user_pos).toNat + (saturating_abs_i128 old_lp_pos).toNat
  let new_oi := (saturating_abs_i128 g.new_user_position).toNat +
    (saturating_abs_i128 g.new_lp_position).toNat
  let oi ← deltaUpdate e.total_open_interest old_oi new_oi
  let e := { e with total_open_interest := oi }
  let old_lp_abs := (saturating_abs_i128 old_lp_pos).toNat
  let new_lp_abs := (saturating_abs_i128 g.new_lp_position).toNat
  let net ← okOr ((i128_checked_sub e.net_lp_pos old_lp_pos).bind
    (fun n => i128_checked_add n g.new_lp_position)) .Overflow
  let e := { e with net_lp_pos := net }
  let sum_abs ← deltaUpdate e.lp_sum_abs old_lp_abs new_lp_abs
  let e := { e with lp_sum_abs := sum_abs }
  pure { e with lp_max_abs := max e.lp_max_abs new_lp_abs }

/-- `colada.rs:3418–3449`: restart warmup if the trade raised `AvailGross`, settle losses of both
    sides before any profit conversion, then recompute both warmup slopes. -/
def tradeAfter (M : Nat) (e : RiskEngine) (lp_idx user_idx : Nat) (g : TradeLegs)
    (user_new_avail lp_new_avail : Nat) : Result RiskEngine := do
  let user_post_trade_avail :=
    if g.new_user_pnl > 0 then u128_sat_sub g.new_user_pnl.toNat (acc e user_idx).reserved_pnl
    else 0
  let lp_post_trade_avail :=
    if g.new_lp_pnl > 0 then u128_sat_sub g.new_lp_pnl.toNat (acc e lp_idx).reserved_pnl else 0
  let e ← restartWarmupIf M e user_idx (decide (user_post_trade_avail > user_new_avail))
  let e ← restartWarmupIf M e lp_idx (decide (lp_post_trade_avail > lp_new_avail))
  let e ← settle_loss_only M e user_idx
  let e ← settle_loss_only M e lp_idx
  let e ← settle_warmup_to_capital M e user_idx
  let e ← settle_warmup_to_capital M e lp_idx
  let e ← update_warmup_slope M e user_idx
  update_warmup_slope M e lp_idx

/-- `colada.rs:3076–3449`: a validated fill of `exec_size` at `exec_price`. `e` is the engine after
    `tradeChecks` (positions as at line 3019). -/
def tradeFill (M : Nat) (e : RiskEngine) (lp_idx user_idx now_slot oracle_price exec_price : Nat)
    (exec_size : Int) : Result RiskEngine := do
  let old_user_pos := (acc e user_idx).position_size
  let old_lp_pos := (acc e lp_idx).position_size
  let (e, user_new_avail, lp_new_avail) ← tradeSettle M e lp_idx user_idx now_slot oracle_price
  let fee ← tradeFee e.params.trading_fee_bps exec_price exec_size
  let g ← tradeLegs (acc e user_idx) (acc e lp_idx) oracle_price exec_price fee exec_size
  tradeMarginChecks e (acc e user_idx) (acc e lp_idx) oracle_price g
  let e ← tradeCommit e lp_idx user_idx oracle_price fee old_user_pos old_lp_pos g
  tradeAfter M e lp_idx user_idx g user_new_avail lp_new_avail

/-- `colada.rs:2978` `execute_trade`: the user trades `size` against the LP through `matcher`.
    Both accounts are settled to the oracle price, the fill's price difference to the oracle is
    booked as PnL (user `+t`, LP `−t`), the user pays the trading fee from capital into
    insurance, and the trade is refused if either side ends with a non-zero position whose
    equity does not strictly exceed its (initial or maintenance) margin. -/
def execute_trade (M : Nat) (matcher : MatchingEngine) (e : RiskEngine)
    (lp_idx user_idx now_slot oracle_price : Nat) (size : Int) : Result RiskEngine := do
  let e ← set_current_slot_monotonic e now_slot
  tradeChecks M e lp_idx user_idx now_slot oracle_price size
  let lp := acc e lp_idx
  let execution ← matcher lp.matcher_program lp.matcher_context lp.account_id oracle_price size
  let fill ← validateExecution e oracle_price size execution
  if !fill then return e
  tradeFill M e lp_idx user_idx now_slot oracle_price execution.price execution.size

end ColadaEngine.Percolator
