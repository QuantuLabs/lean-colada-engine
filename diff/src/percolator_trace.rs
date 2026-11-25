//! State-machine traces of `RiskEngine` (`percolator/src/colada.rs`). Format: docs/TRACES.md.

use crate::ppure::{gen_params, params_json, zero_engine};
use crate::{arr, bytes32, catch, fnv1a, jstr, obj, q, res, val, Args, Rng, ALL_RISK_ERRORS, ENGINE_COMMIT, MAX_ACCOUNTS};
use colada::*;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufWriter, Write};

/// Every public `&mut self` method of `RiskEngine`, with the error variants that reading the
/// Rust says it can return (the matcher's own error passes through `execute_trade`).
pub const OPS: [(&str, &[&str]); 30] = [
    ("init_in_place", &["Unauthorized", "Overflow"]),
    ("set_pnl", &[]),
    ("set_capital", &[]),
    ("recompute_aggregates", &[]),
    ("add_user", &["Overflow", "InsufficientBalance"]),
    ("add_lp", &["Overflow", "InsufficientBalance"]),
    ("settle_maintenance_fee", &["Unauthorized", "Undercollateralized"]),
    ("set_owner", &["Unauthorized"]),
    ("set_reserved_pnl", &["Unauthorized", "InsufficientBalance"]),
    ("deposit_fee_credits", &["Unauthorized", "Overflow"]),
    ("add_fee_credits", &["Unauthorized"]),
    ("set_risk_reduction_threshold", &[]),
    ("close_account", &["Unauthorized", "AccountNotFound", "Overflow", "Undercollateralized", "PnlNotWarmedUp", "InsufficientBalance"]),
    ("garbage_collect_dust", &[]),
    ("keeper_crank", &["Overflow", "Unauthorized"]),
    ("liquidate_at_oracle", &["Unauthorized", "Overflow"]),
    ("update_warmup_slope", &["AccountNotFound"]),
    ("accrue_funding", &["Unauthorized", "Overflow"]),
    ("set_funding_rate_for_next_interval", &["Overflow"]),
    ("accrue_funding_with_rate", &["Unauthorized", "Overflow"]),
    ("touch_account", &["AccountNotFound", "Overflow"]),
    ("settle_mark_to_oracle", &["AccountNotFound", "Overflow"]),
    ("touch_account_full", &["Unauthorized", "AccountNotFound", "Overflow", "Undercollateralized"]),
    ("deposit", &["Unauthorized", "AccountNotFound", "Overflow"]),
    ("withdraw", &["Unauthorized", "Overflow", "AccountNotFound", "Undercollateralized", "InsufficientBalance"]),
    ("execute_trade", &["Unauthorized", "AccountNotFound", "Overflow", "AccountKindMismatch", "InvalidMatchingEngine", "InsufficientBalance", "Undercollateralized"]),
    ("settle_loss_only", &["AccountNotFound"]),
    ("settle_warmup_to_capital", &["AccountNotFound"]),
    ("top_up_insurance_fund", &["Overflow"]),
    ("advance_slot", &[]),
];

pub const VIEWS: [&str; 14] = [
    "view.is_used",
    "view.haircut_ratio",
    "view.effective_pos_pnl",
    "view.effective_equity",
    "view.withdrawable_pnl",
    "view.compute_liquidation_close_amount",
    "view.account_equity",
    "view.account_equity_mtm_at_oracle",
    "view.is_above_margin_bps_mtm",
    "view.is_above_maintenance_margin_mtm",
    "view.require_fresh_crank",
    "view.require_recent_full_sweep",
    "view.risk_reduction_threshold",
    "view.check_conservation",
];

fn err_of(i: u64) -> RiskError {
    use RiskError::*;
    [InsufficientBalance, Undercollateralized, Unauthorized, InvalidMatchingEngine, PnlNotWarmedUp, Overflow, AccountNotFound, NotAnLPAccount, PositionSizeMismatch, AccountKindMismatch][(i % 10) as usize]
}

struct Scripted {
    fill: Result<TradeExecution>,
    called: Cell<bool>,
}
impl MatchingEngine for Scripted {
    fn execute_match(&self, _p: &[u8; 32], _c: &[u8; 32], _id: u64, _o: u64, _s: i128) -> Result<TradeExecution> {
        self.called.set(true);
        self.fill
    }
}

// ---------- state ----------

fn default_next_free(i: usize) -> u16 {
    if i + 1 < MAX_ACCOUNTS {
        (i + 1) as u16
    } else {
        u16::MAX
    }
}

fn account_full(i: usize, a: &Account) -> String {
    obj(&[
        ("idx", q(i)),
        ("account_id", q(a.account_id)),
        ("capital", q(a.capital.get())),
        ("kind", q(a.kind)),
        ("pnl", q(a.pnl.get())),
        ("reserved_pnl", q(a.reserved_pnl)),
        ("warmup_started_at_slot", q(a.warmup_started_at_slot)),
        ("warmup_slope_per_step", q(a.warmup_slope_per_step.get())),
        ("position_size", q(a.position_size.get())),
        ("entry_price", q(a.entry_price)),
        ("funding_index", q(a.funding_index.get())),
        ("matcher_program", bytes32(&a.matcher_program)),
        ("matcher_context", bytes32(&a.matcher_context)),
        ("owner", bytes32(&a.owner)),
        ("fee_credits", q(a.fee_credits.get())),
        ("last_fee_slot", q(a.last_fee_slot)),
    ])
}

pub fn state_json(e: &RiskEngine) -> String {
    let empty = crate::ppure::empty_account();
    let nf: Vec<String> = (0..MAX_ACCOUNTS)
        .filter(|&i| e.next_free[i] != default_next_free(i))
        .map(|i| arr(&[q(i), q(e.next_free[i])]))
        .collect();
    let accs: Vec<String> = (0..MAX_ACCOUNTS)
        .filter(|&i| e.is_used(i) || e.accounts[i] != empty)
        .map(|i| account_full(i, &e.accounts[i]))
        .collect();
    let used: Vec<String> = e.used.iter().map(|w| q(w)).collect();
    obj(&[
        ("vault", q(e.vault.get())),
        ("insurance_fund", obj(&[("balance", q(e.insurance_fund.balance.get())), ("fee_revenue", q(e.insurance_fund.fee_revenue.get()))])),
        ("params", params_json(&e.params)),
        ("current_slot", q(e.current_slot)),
        ("funding_index_qpb_e6", q(e.funding_index_qpb_e6.get())),
        ("last_funding_slot", q(e.last_funding_slot)),
        ("funding_rate_bps_per_slot_last", q(e.funding_rate_bps_per_slot_last)),
        ("last_crank_slot", q(e.last_crank_slot)),
        ("max_crank_staleness_slots", q(e.max_crank_staleness_slots)),
        ("total_open_interest", q(e.total_open_interest.get())),
        ("c_tot", q(e.c_tot.get())),
        ("pnl_pos_tot", q(e.pnl_pos_tot.get())),
        ("liq_cursor", q(e.liq_cursor)),
        ("gc_cursor", q(e.gc_cursor)),
        ("last_full_sweep_start_slot", q(e.last_full_sweep_start_slot)),
        ("last_full_sweep_completed_slot", q(e.last_full_sweep_completed_slot)),
        ("crank_cursor", q(e.crank_cursor)),
        ("sweep_start_idx", q(e.sweep_start_idx)),
        ("lifetime_liquidations", q(e.lifetime_liquidations)),
        ("lifetime_force_realize_closes", q(e.lifetime_force_realize_closes)),
        ("net_lp_pos", q(e.net_lp_pos.get())),
        ("lp_sum_abs", q(e.lp_sum_abs.get())),
        ("lp_max_abs", q(e.lp_max_abs.get())),
        ("lp_max_abs_sweep", q(e.lp_max_abs_sweep.get())),
        ("used", arr(&used)),
        ("num_used_accounts", q(e.num_used_accounts)),
        ("next_account_id", q(e.next_account_id)),
        ("free_head", q(e.free_head)),
        ("next_free", arr(&nf)),
        ("accounts", arr(&accs)),
    ])
}

// ---------- invariants (harness-side, for findings only) ----------

fn invariants(e: &RiskEngine) -> Vec<&'static str> {
    let mut c = 0u128;
    let mut pp = 0u128;
    let mut oi = 0u128;
    let mut net = 0i128;
    let mut lsum = 0u128;
    let mut n = 0u32;
    let mut sat = false;
    for i in 0..MAX_ACCOUNTS {
        if !e.is_used(i) {
            continue;
        }
        n += 1;
        let a = &e.accounts[i];
        c = c.checked_add(a.capital.get()).unwrap_or_else(|| { sat = true; u128::MAX });
        pp = pp.checked_add(a.pnl.get().max(0) as u128).unwrap_or_else(|| { sat = true; u128::MAX });
        oi = oi.saturating_add(a.position_size.get().unsigned_abs());
        if a.is_lp() {
            net = net.saturating_add(a.position_size.get());
            lsum = lsum.saturating_add(a.position_size.get().unsigned_abs());
        }
    }
    let mut v = Vec::new();
    if !sat && e.c_tot.get() != c {
        v.push("c_tot");
    }
    if !sat && e.pnl_pos_tot.get() != pp {
        v.push("pnl_pos_tot");
    }
    if e.total_open_interest.get() != oi {
        v.push("total_open_interest");
    }
    if e.net_lp_pos.get() != net {
        v.push("net_lp_pos");
    }
    if e.lp_sum_abs.get() != lsum {
        v.push("lp_sum_abs");
    }
    if u32::from(e.num_used_accounts) != n {
        v.push("num_used_accounts");
    }
    if e.vault.get() < e.c_tot.get().saturating_add(e.insurance_fund.balance.get()) {
        v.push("vault_covers_c_tot_plus_insurance");
    }
    v
}

// ---------- generation ----------

#[derive(Clone, Copy, PartialEq)]
pub enum Mix {
    Uniform,
    Realistic,
    Stress,
    Directed,
}
impl Mix {
    fn name(self) -> &'static str {
        match self {
            Mix::Uniform => "a_uniform",
            Mix::Realistic => "b_realistic",
            Mix::Stress => "c_stress",
            Mix::Directed => "d_directed",
        }
    }
}

struct Ctx {
    r: Rng,
    mix: Mix,
    px: u64,
    keys: Vec<[u8; 32]>,
}

struct Step {
    op: &'static str,
    args: String,
    run: Box<dyn FnOnce(&mut RiskEngine) -> (String, String, Option<bool>)>,
}

fn used_list(e: &RiskEngine, lp: Option<bool>) -> Vec<u16> {
    (0..MAX_ACCOUNTS)
        .filter(|&i| e.is_used(i) && lp.map_or(true, |l| e.accounts[i].is_lp() == l))
        .map(|i| i as u16)
        .collect()
}

impl Ctx {
    fn edge(&mut self) -> bool {
        let p = match self.mix {
            Mix::Uniform => 15,
            Mix::Realistic => 2,
            Mix::Stress => 35,
            Mix::Directed => 25,
        };
        self.r.pct(p)
    }
    fn idx_from(&mut self, e: &RiskEngine, lp: Option<bool>) -> u16 {
        let l = used_list(e, lp);
        if !l.is_empty() && !self.r.pct(if self.mix == Mix::Realistic { 2 } else { 15 }) {
            return self.r.pick(&l);
        }
        match self.r.below(4) {
            0 => self.r.pick(&[u16::MAX, MAX_ACCOUNTS as u16, (MAX_ACCOUNTS + 1) as u16, 4096, 65534]),
            _ => self.r.below(MAX_ACCOUNTS as u64) as u16,
        }
    }
    fn idx(&mut self, e: &RiskEngine) -> u16 {
        self.idx_from(e, None)
    }
    fn slot(&mut self, e: &RiskEngine) -> u64 {
        let cur = e.current_slot;
        let st = e.max_crank_staleness_slots.min(1_000_000).max(1);
        if self.edge() {
            return match self.r.below(6) {
                0 => cur.saturating_sub(1 + self.r.below(10)),
                1 => cur.saturating_add(st + 1 + self.r.below(st)),
                2 => cur.saturating_add(31_536_000 + self.r.below(10)),
                3 => cur.saturating_add(e.params.warmup_period_slots.min(1 << 40) + self.r.below(5)),
                4 if self.r.pct(3) => u64::MAX - self.r.below(3),
                _ => cur.saturating_add(self.r.bits64() >> 30),
            };
        }
        cur.saturating_add(self.r.below(1 + st / 3))
    }
    fn oracle(&mut self) -> u64 {
        if self.edge() {
            return match self.r.below(5) {
                0 => self.r.pick(&[0, 1, MAX_ORACLE_PRICE, MAX_ORACLE_PRICE + 1, u64::MAX]),
                1 => 1 + self.r.below(MAX_ORACLE_PRICE),
                2 => self.px.saturating_mul(2 + self.r.below(5)).min(MAX_ORACLE_PRICE),
                3 => (self.px / (2 + self.r.below(5))).max(1),
                _ => self.r.edge_u64(),
            };
        }
        let dev = self.px / 200;
        self.px - dev + self.r.below(2 * dev + 1)
    }
    fn amount(&mut self) -> u128 {
        if self.edge() {
            return match self.r.below(3) {
                0 => self.r.edge_u128(),
                1 => self.r.bits128(),
                _ => self.r.pick(&[0, 1, u128::MAX, i128::MAX as u128, (i128::MAX as u128) + 1]),
            };
        }
        match self.r.below(10) {
            0 => 0,
            1..=2 => self.r.below128(1_000),
            _ => self.r.below128(10_000_000_000),
        }
    }
    fn rate(&mut self, e: &RiskEngine) -> i64 {
        if self.edge() {
            return self.r.edge_i64();
        }
        let m = e.params.max_funding_rate_bps_per_slot.min(100) as i64;
        if self.r.pct(40) {
            0
        } else {
            self.r.below((2 * m + 1) as u64) as i64 - m
        }
    }
    fn key(&mut self) -> [u8; 32] {
        if self.r.pct(15) {
            return [0; 32];
        }
        let i = self.r.below(self.keys.len() as u64) as usize;
        self.keys[i]
    }
    fn size(&mut self, e: &RiskEngine, user: u16) -> i128 {
        if self.edge() {
            return match self.r.below(4) {
                0 => self.r.pick(&[0, i128::MIN, i128::MAX, MAX_POSITION_ABS as i128, MAX_POSITION_ABS as i128 + 1, -(MAX_POSITION_ABS as i128)]),
                1 => crate::ppure::position(&mut self.r),
                2 => -(e.accounts[user as usize % MAX_ACCOUNTS].position_size.get()),
                _ => self.r.edge_i128(),
            };
        }
        let cap = e.accounts[user as usize % MAX_ACCOUNTS].capital.get().max(1_000);
        let lev = 1 + self.r.below(if self.mix == Mix::Realistic { 12 } else { 25 }) as u128;
        let notional = cap.saturating_mul(lev);
        let s = (notional.saturating_mul(1_000_000) / u128::from(self.px.max(1))).min(MAX_POSITION_ABS) as i128;
        let s = s.max(1);
        if self.r.pct(25) {
            // reduce or flip the current position
            let p = e.accounts[user as usize % MAX_ACCOUNTS].position_size.get();
            if p != 0 {
                return (-(p / (1 + self.r.below(3) as i128)).clamp(-(MAX_POSITION_ABS as i128), MAX_POSITION_ABS as i128)).saturating_sub(if self.r.pct(20) { p.signum() } else { 0 });
            }
        }
        if self.r.bool() {
            s
        } else {
            -s
        }
    }
    fn fill(&mut self, e: &RiskEngine, oracle: u64, size: i128) -> (Result<TradeExecution>, String) {
        let dev = e.params.max_exec_deviation_bps.min(10_000) as u128;
        let honest_price = |r: &mut Rng| -> u64 {
            let span = (u128::from(oracle) * dev / 10_000) as u64;
            let span = span.min(oracle.saturating_sub(1));
            oracle.saturating_sub(span).saturating_add(r.below(span.saturating_mul(2).saturating_add(1))).clamp(1, MAX_ORACLE_PRICE)
        };
        let adversarial = if self.mix == Mix::Realistic { 5 } else { 40 };
        if !self.r.pct(adversarial) {
            let p = honest_price(&mut self.r);
            let s = if self.r.pct(80) || size.unsigned_abs() < 2 { size } else { size / (1 + self.r.below(4) as i128) };
            return (Ok(TradeExecution { price: p, size: s }), "honest".into());
        }
        let k = self.r.below(9);
        let p = honest_price(&mut self.r);
        let (f, kind) = match k {
            0 => (Ok(TradeExecution { price: p, size: 0 }), "zero_size"),
            1 => (Ok(TradeExecution { price: p, size: size.checked_neg().unwrap_or(1) }), "wrong_sign"),
            2 => (Ok(TradeExecution { price: p, size: size.saturating_mul(2).saturating_add(size.signum()) }), "oversize"),
            3 => (Ok(TradeExecution { price: 0, size }), "price_zero"),
            4 => (Ok(TradeExecution { price: MAX_ORACLE_PRICE + 1 + self.r.below(3), size }), "price_above_max"),
            5 => {
                let far = if self.r.bool() { oracle.saturating_mul(3).min(MAX_ORACLE_PRICE) } else { (oracle / 3).max(1) };
                (Ok(TradeExecution { price: far, size }), "price_out_of_band")
            }
            6 => (Ok(TradeExecution { price: p, size: i128::MIN }), "size_min"),
            7 => (Ok(TradeExecution { price: p, size: if size > 0 { MAX_POSITION_ABS as i128 + 1 } else { -(MAX_POSITION_ABS as i128) - 1 } }), "size_above_max"),
            _ => (Err(err_of(self.r.u64())), "matcher_error"),
        };
        (f, kind.into())
    }
}

fn unit(_: &()) -> String {
    "null".into()
}
fn r_unit(r: std::result::Result<Result<()>, String>) -> (String, String, Option<bool>) {
    let (a, b) = res(r, unit);
    (a, b, None)
}

fn gen_op(c: &mut Ctx, e: &RiskEngine, name: &'static str) -> Step {
    macro_rules! st {
        ($args:expr, $run:expr) => {
            Step { op: name, args: $args, run: Box::new($run) }
        };
    }
    match name {
        "init_in_place" => {
            let ok = c.r.pct(70);
            let p = gen_params(&mut c.r, ok);
            st!(obj(&[("params", params_json(&p))]), move |e: &mut RiskEngine| r_unit(catch(|| e.init_in_place(p))))
        }
        "set_pnl" => {
            let i = c.idx(e) as usize;
            let i = if c.r.pct(5) { MAX_ACCOUNTS + c.r.below(3) as usize } else { i };
            let v = if c.edge() { c.r.edge_i128() } else { c.r.below128(1 << 34) as i128 - (1 << 33) };
            st!(obj(&[("idx", q(i)), ("new_pnl", q(v))]), move |e: &mut RiskEngine| {
                let (a, b) = val(catch(|| e.set_pnl(i, v)), unit);
                (a, b, None)
            })
        }
        "set_capital" => {
            let i = c.idx(e) as usize;
            let i = if c.r.pct(5) { MAX_ACCOUNTS + c.r.below(3) as usize } else { i };
            let v = c.amount();
            st!(obj(&[("idx", q(i)), ("new_capital", q(v))]), move |e: &mut RiskEngine| {
                let (a, b) = val(catch(|| e.set_capital(i, v)), unit);
                (a, b, None)
            })
        }
        "recompute_aggregates" => st!("{}".into(), move |e: &mut RiskEngine| {
            let (a, b) = val(catch(|| e.recompute_aggregates()), unit);
            (a, b, None)
        }),
        "add_user" | "add_lp" => {
            let fee = e.params.new_account_fee.get();
            let pay = if c.edge() {
                c.amount()
            } else if c.r.pct(8) {
                fee.saturating_sub(1)
            } else {
                fee.saturating_add(c.amount())
            };
            if name == "add_user" {
                st!(obj(&[("fee_payment", q(pay))]), move |e: &mut RiskEngine| {
                    let (a, b) = res(catch(|| e.add_user(pay)), |v| q(v));
                    (a, b, None)
                })
            } else {
                let (p, x) = (c.key(), c.key());
                st!(obj(&[("matching_engine_program", bytes32(&p)), ("matching_engine_context", bytes32(&x)), ("fee_payment", q(pay))]), move |e: &mut RiskEngine| {
                    let (a, b) = res(catch(|| e.add_lp(p, x, pay)), |v| q(v));
                    (a, b, None)
                })
            }
        }
        "settle_maintenance_fee" => {
            let (i, s, o) = (c.idx(e), c.slot(e), c.oracle());
            st!(obj(&[("idx", q(i)), ("now_slot", q(s)), ("oracle_price", q(o))]), move |e: &mut RiskEngine| {
                let (a, b) = res(catch(|| e.settle_maintenance_fee(i, s, o)), |v| q(v));
                (a, b, None)
            })
        }
        "set_owner" => {
            let i = c.idx(e);
            let cur = e.accounts[i as usize % MAX_ACCOUNTS].owner;
            let owner = c.key();
            let caller = match c.r.below(3) {
                0 => owner,
                1 => cur,
                _ => c.key(),
            };
            st!(obj(&[("idx", q(i)), ("caller", bytes32(&caller)), ("owner", bytes32(&owner))]), move |e: &mut RiskEngine| r_unit(catch(|| e.set_owner(i, caller, owner))))
        }
        "set_reserved_pnl" => {
            let i = c.idx(e);
            let pos = e.accounts[i as usize % MAX_ACCOUNTS].pnl.get().max(0);
            let v = if c.edge() { c.r.edge_u64() } else { ((pos as u128).min(u64::MAX as u128) as u64 / (1 + c.r.below(4))).saturating_add(if c.r.pct(10) { 1 } else { 0 }) };
            st!(obj(&[("idx", q(i)), ("reserved_pnl", q(v))]), move |e: &mut RiskEngine| r_unit(catch(|| e.set_reserved_pnl(i, v))))
        }
        "deposit_fee_credits" => {
            let (i, a, s) = (c.idx(e), c.amount(), c.slot(e));
            st!(obj(&[("idx", q(i)), ("amount", q(a)), ("now_slot", q(s))]), move |e: &mut RiskEngine| r_unit(catch(|| e.deposit_fee_credits(i, a, s))))
        }
        #[cfg(feature = "percolator-64")]
        "add_fee_credits" => {
            let (i, a) = (c.idx(e), c.amount());
            st!(obj(&[("idx", q(i)), ("amount", q(a))]), move |e: &mut RiskEngine| r_unit(catch(|| e.add_fee_credits(i, a))))
        }
        "set_risk_reduction_threshold" => {
            let t = if c.edge() { c.r.edge_u128() } else { e.insurance_fund.balance.get().saturating_add(c.r.below128(2_000)).saturating_sub(1_000) };
            st!(obj(&[("new_threshold", q(t))]), move |e: &mut RiskEngine| {
                let (a, b) = val(catch(|| e.set_risk_reduction_threshold(t)), unit);
                (a, b, None)
            })
        }
        "close_account" | "liquidate_at_oracle" | "touch_account_full" => {
            let (i, s, o) = (c.idx(e), c.slot(e), c.oracle());
            let args = obj(&[("idx", q(i)), ("now_slot", q(s)), ("oracle_price", q(o))]);
            match name {
                "close_account" => st!(args, move |e: &mut RiskEngine| {
                    let (a, b) = res(catch(|| e.close_account(i, s, o)), |v| q(v));
                    (a, b, None)
                }),
                "liquidate_at_oracle" => st!(args, move |e: &mut RiskEngine| {
                    let (a, b) = res(catch(|| e.liquidate_at_oracle(i, s, o)), |v| v.to_string());
                    (a, b, None)
                }),
                _ => st!(args, move |e: &mut RiskEngine| r_unit(catch(|| e.touch_account_full(i, s, o)))),
            }
        }
        "garbage_collect_dust" => st!("{}".into(), move |e: &mut RiskEngine| {
            let (a, b) = val(catch(|| e.garbage_collect_dust()), |v| q(v));
            (a, b, None)
        }),
        "keeper_crank" => {
            let (i, s, o, f, p) = (c.idx(e), c.slot(e), c.oracle(), c.rate(e), c.r.bool());
            let args = obj(&[("caller_idx", q(i)), ("now_slot", q(s)), ("oracle_price", q(o)), ("funding_rate_bps_per_slot", q(f)), ("allow_panic", p.to_string())]);
            st!(args, move |e: &mut RiskEngine| {
                let (a, b) = res(catch(|| e.keeper_crank(i, s, o, f, p)), |x| {
                    obj(&[
                        ("advanced", x.advanced.to_string()),
                        ("slots_forgiven", q(x.slots_forgiven)),
                        ("caller_settle_ok", x.caller_settle_ok.to_string()),
                        ("force_realize_needed", x.force_realize_needed.to_string()),
                        ("panic_needed", x.panic_needed.to_string()),
                        ("num_liquidations", q(x.num_liquidations)),
                        ("num_liq_errors", q(x.num_liq_errors)),
                        ("num_gc_closed", q(x.num_gc_closed)),
                        ("force_realize_closed", q(x.force_realize_closed)),
                        ("force_realize_errors", q(x.force_realize_errors)),
                        ("last_cursor", q(x.last_cursor)),
                        ("sweep_complete", x.sweep_complete.to_string()),
                    ])
                });
                (a, b, None)
            })
        }
        "update_warmup_slope" | "touch_account" | "settle_loss_only" | "settle_warmup_to_capital" => {
            let i = c.idx(e);
            let args = obj(&[("idx", q(i))]);
            match name {
                "update_warmup_slope" => st!(args, move |e: &mut RiskEngine| r_unit(catch(|| e.update_warmup_slope(i)))),
                "touch_account" => st!(args, move |e: &mut RiskEngine| r_unit(catch(|| e.touch_account(i)))),
                "settle_loss_only" => st!(args, move |e: &mut RiskEngine| r_unit(catch(|| e.settle_loss_only(i)))),
                _ => st!(args, move |e: &mut RiskEngine| r_unit(catch(|| e.settle_warmup_to_capital(i)))),
            }
        }
        "accrue_funding" => {
            let s = if c.r.pct(10) { e.last_funding_slot.saturating_sub(1 + c.r.below(5)) } else { c.slot(e) };
            let o = c.oracle();
            st!(obj(&[("now_slot", q(s)), ("oracle_price", q(o))]), move |e: &mut RiskEngine| r_unit(catch(|| e.accrue_funding(s, o))))
        }
        "set_funding_rate_for_next_interval" => {
            let f = c.rate(e);
            st!(obj(&[("new_rate_bps_per_slot", q(f))]), move |e: &mut RiskEngine| r_unit(catch(|| e.set_funding_rate_for_next_interval(f))))
        }
        "accrue_funding_with_rate" => {
            let (s, o, f) = (c.slot(e), c.oracle(), c.rate(e));
            st!(obj(&[("now_slot", q(s)), ("oracle_price", q(o)), ("funding_rate_bps_per_slot", q(f))]), move |e: &mut RiskEngine| r_unit(catch(|| e.accrue_funding_with_rate(s, o, f))))
        }
        "settle_mark_to_oracle" => {
            let (i, o) = (c.idx(e), c.oracle());
            st!(obj(&[("idx", q(i)), ("oracle_price", q(o))]), move |e: &mut RiskEngine| r_unit(catch(|| e.settle_mark_to_oracle(i, o))))
        }
        "deposit" => {
            let (i, a, s) = (c.idx(e), c.amount(), c.slot(e));
            st!(obj(&[("idx", q(i)), ("amount", q(a)), ("now_slot", q(s))]), move |e: &mut RiskEngine| r_unit(catch(|| e.deposit(i, a, s))))
        }
        "withdraw" => {
            let i = c.idx(e);
            let cap = e.accounts[i as usize % MAX_ACCOUNTS].capital.get();
            let a = if c.edge() { c.amount() } else { (cap / (1 + c.r.below(4) as u128)).saturating_add(if c.r.pct(10) { 1 } else { 0 }) };
            let (s, o) = (c.slot(e), c.oracle());
            st!(obj(&[("idx", q(i)), ("amount", q(a)), ("now_slot", q(s)), ("oracle_price", q(o))]), move |e: &mut RiskEngine| r_unit(catch(|| e.withdraw(i, a, s, o))))
        }
        "execute_trade" => {
            let lp = c.idx_from(e, Some(true));
            let user = c.idx_from(e, Some(false));
            let (lp, user) = if c.edge() && c.r.pct(30) { (user, lp) } else { (lp, user) };
            let (s, o) = (c.slot(e), c.oracle());
            let size = c.size(e, user);
            let (fill, kind) = c.fill(e, o, size);
            let fj = match fill {
                Ok(t) => obj(&[("ok", obj(&[("price", q(t.price)), ("size", q(t.size))]))]),
                Err(x) => obj(&[("err", q(format!("{x:?}")))]),
            };
            let args = obj(&[("lp_idx", q(lp)), ("user_idx", q(user)), ("now_slot", q(s)), ("oracle_price", q(o)), ("size", q(size)), ("fill", fj), ("fill_kind", jstr(&kind))]);
            st!(args, move |e: &mut RiskEngine| {
                let m = Scripted { fill, called: Cell::new(false) };
                let r = catch(|| e.execute_trade(&m, lp, user, s, o, size));
                let called = m.called.get();
                let passthrough = matches!((&r, &fill), (Ok(Err(x)), Err(y)) if called && x == y);
                let (a, mut b) = res(r, unit);
                if passthrough {
                    b.push_str("/matcher");
                }
                (a, b, Some(called))
            })
        }
        "top_up_insurance_fund" => {
            let a = c.amount();
            st!(obj(&[("amount", q(a))]), move |e: &mut RiskEngine| {
                let (x, y) = res(catch(|| e.top_up_insurance_fund(a)), |v| v.to_string());
                (x, y, None)
            })
        }
        "advance_slot" => {
            let s = if c.edge() { c.r.edge_u64() } else { c.r.below(50) };
            st!(obj(&[("slots", q(s))]), move |e: &mut RiskEngine| {
                let (a, b) = val(catch(|| e.advance_slot(s)), unit);
                (a, b, None)
            })
        }
        _ => gen_view(c, e, name),
    }
}

fn gen_view(c: &mut Ctx, e: &RiskEngine, name: &'static str) -> Step {
    let i = (c.idx(e) as usize) % MAX_ACCOUNTS;
    let o = c.oracle();
    macro_rules! v {
        ($args:expr, $f:expr, $enc:expr) => {
            Step {
                op: name,
                args: $args,
                run: Box::new(move |e: &mut RiskEngine| {
                    let (a, b) = val(catch(|| $f(&*e)), $enc);
                    (a, b, None)
                }),
            }
        };
    }
    let ia = obj(&[("idx", q(i))]);
    let io = obj(&[("idx", q(i)), ("oracle_price", q(o))]);
    match name {
        "view.is_used" => {
            let k = if c.r.pct(10) { c.r.edge_u64() as usize } else { i };
            v!(obj(&[("idx", q(k))]), |e: &RiskEngine| e.is_used(k), |b: &bool| b.to_string())
        }
        "view.haircut_ratio" => v!("{}".into(), |e: &RiskEngine| e.haircut_ratio(), |(a, b): &(u128, u128)| arr(&[q(a), q(b)])),
        "view.effective_pos_pnl" => {
            let p = e.accounts[i].pnl.get();
            let p = if c.r.pct(30) { c.r.edge_i128() } else { p };
            v!(obj(&[("pnl", q(p))]), |e: &RiskEngine| e.effective_pos_pnl(p), |x: &u128| q(x))
        }
        "view.effective_equity" => v!(ia, |e: &RiskEngine| e.effective_equity(&e.accounts[i]), |x: &u128| q(x)),
        "view.withdrawable_pnl" => v!(ia, |e: &RiskEngine| e.withdrawable_pnl(&e.accounts[i]), |x: &u128| q(x)),
        "view.compute_liquidation_close_amount" => v!(io, |e: &RiskEngine| e.compute_liquidation_close_amount(&e.accounts[i], o), |(a, b): &(u128, bool)| arr(&[q(a), b.to_string()])),
        "view.account_equity" => v!(ia, |e: &RiskEngine| e.account_equity(&e.accounts[i]), |x: &u128| q(x)),
        "view.account_equity_mtm_at_oracle" => v!(io, |e: &RiskEngine| e.account_equity_mtm_at_oracle(&e.accounts[i], o), |x: &u128| q(x)),
        "view.is_above_margin_bps_mtm" => {
            let bps = if c.r.pct(10) { c.r.edge_u64() } else { c.r.below(3000) };
            v!(obj(&[("idx", q(i)), ("oracle_price", q(o)), ("bps", q(bps))]), |e: &RiskEngine| e.is_above_margin_bps_mtm(&e.accounts[i], o, bps), |b: &bool| b.to_string())
        }
        "view.is_above_maintenance_margin_mtm" => v!(io, |e: &RiskEngine| e.is_above_maintenance_margin_mtm(&e.accounts[i], o), |b: &bool| b.to_string()),
        "view.require_fresh_crank" | "view.require_recent_full_sweep" => {
            let s = c.slot(e);
            let fresh = name == "view.require_fresh_crank";
            Step {
                op: name,
                args: obj(&[("now_slot", q(s))]),
                run: Box::new(move |e: &mut RiskEngine| {
                    let r = catch(|| if fresh { e.require_fresh_crank(s) } else { e.require_recent_full_sweep(s) });
                    let (a, b) = res(r, unit);
                    (a, b, None)
                }),
            }
        }
        "view.risk_reduction_threshold" => v!("{}".into(), |e: &RiskEngine| e.risk_reduction_threshold(), |x: &u128| q(x)),
        _ => v!(obj(&[("oracle_price", q(o))]), |e: &RiskEngine| e.check_conservation(o), |b: &bool| b.to_string()),
    }
}

fn mutating_names() -> Vec<&'static str> {
    OPS.iter()
        .map(|(n, _)| *n)
        .filter(|n| cfg!(feature = "percolator-64") || *n != "add_fee_credits")
        .collect()
}

fn realistic_params(r: &mut Rng) -> RiskParams {
    let mut p = crate::ppure::default_params();
    p.warmup_period_slots = 50 + r.below(1_000);
    p.maintenance_margin_bps = 200 + r.below(600);
    p.initial_margin_bps = p.maintenance_margin_bps + r.below(1_000);
    p.trading_fee_bps = r.below(30);
    p.max_accounts = if r.pct(80) { MAX_ACCOUNTS as u64 } else { 4 + r.below(20) };
    p.max_exec_deviation_bps = 50 + r.below(500);
    p.new_account_fee = U128::new(r.below128(5_000));
    p.risk_reduction_threshold = U128::new(if r.pct(60) { 0 } else { r.below128(50_000) });
    p.maintenance_fee_per_slot = U128::new(r.below128(5));
    p.max_crank_staleness_slots = 10 + r.below(200);
    p.max_funding_rate_bps_per_slot = 1 + r.below(10);
    p.liquidation_fee_bps = r.below(200);
    p.liquidation_fee_cap = U128::new(r.below128(1 << 36));
    p.liquidation_buffer_bps = r.below(300);
    p.min_liquidation_abs = U128::new(r.below128(100_000));
    p
}

pub struct Stats {
    pub outcomes: BTreeMap<String, BTreeMap<String, u64>>,
    pub mutate_before_fail: BTreeMap<String, BTreeMap<String, u64>>,
    pub panics: BTreeMap<String, u64>,
    pub inv_breaks: BTreeMap<String, (u64, String)>,
    pub conservation_breaks: BTreeMap<String, (u64, String)>,
    pub fill_kinds: BTreeMap<String, BTreeMap<String, u64>>,
    pub steps: u64,
}

fn missing_ops(st: &Stats) -> Vec<&'static str> {
    let mut v = Vec::new();
    for n in mutating_names() {
        let errs: &[&str] = if n == "execute_trade" { &ALL_RISK_ERRORS } else { OPS.iter().find(|o| o.0 == n).unwrap().1 };
        let hit = st.outcomes.get(n);
        let need_ok = hit.map_or(true, |h| !h.contains_key("ok"));
        let miss = errs.iter().any(|x| hit.map_or(true, |h| !h.keys().any(|k| k.starts_with(&format!("err:{x}")))));
        if need_ok || miss {
            v.push(n);
        }
    }
    v
}

fn pick_op(c: &mut Ctx, e: &RiskEngine, st: &Stats) -> &'static str {
    let names = mutating_names();
    let view = match c.mix {
        Mix::Realistic => 8,
        _ => 12,
    };
    if c.r.pct(view) {
        return c.r.pick(&VIEWS);
    }
    match c.mix {
        Mix::Uniform | Mix::Stress => {
            if c.mix == Mix::Stress && c.r.pct(25) {
                return c.r.pick(&["add_user", "add_lp", "execute_trade", "keeper_crank", "accrue_funding_with_rate", "withdraw"]);
            }
            c.r.pick(&names)
        }
        Mix::Directed => {
            let m = missing_ops(st);
            if !m.is_empty() && c.r.pct(60) {
                c.r.pick(&m)
            } else {
                c.r.pick(&names)
            }
        }
        Mix::Realistic => {
            let users = used_list(e, Some(false)).len();
            let lps = used_list(e, Some(true)).len();
            if e.current_slot.saturating_sub(e.last_crank_slot) * 2 > e.max_crank_staleness_slots && c.r.pct(70) {
                return "keeper_crank";
            }
            if lps < 2 && c.r.pct(50) {
                return "add_lp";
            }
            if users < 6 && c.r.pct(30) {
                return "add_user";
            }
            let w: [(&'static str, u64); 18] = [
                ("execute_trade", 30),
                ("deposit", 10),
                ("withdraw", 8),
                ("keeper_crank", 8),
                ("liquidate_at_oracle", 5),
                ("accrue_funding_with_rate", 4),
                ("touch_account_full", 5),
                ("settle_warmup_to_capital", 4),
                ("close_account", 3),
                ("add_user", 3),
                ("top_up_insurance_fund", 2),
                ("set_owner", 2),
                ("set_reserved_pnl", 1),
                ("deposit_fee_credits", 2),
                ("settle_maintenance_fee", 3),
                ("garbage_collect_dust", 1),
                ("update_warmup_slope", 1),
                ("settle_mark_to_oracle", 2),
            ];
            let tot: u64 = w.iter().map(|x| x.1).sum();
            let mut k = c.r.below(tot);
            for (n, x) in w {
                if k < x {
                    return n;
                }
                k -= x;
            }
            "execute_trade"
        }
    }
}

fn tag_base(tag: &str) -> String {
    tag.split('/').next().unwrap().to_string()
}

fn run_trace(seed: u64, mix: Mix, steps: usize, path: &std::path::Path, st: &mut Stats, sample: Option<&mut Vec<String>>) {
    let mut c = Ctx { r: Rng::new(seed), mix, px: 1_000_000, keys: Vec::new() };
    for k in 0..4u8 {
        let mut b = [0u8; 32];
        for (j, x) in b.iter_mut().enumerate() {
            *x = (c.r.u64() as u8) ^ (j as u8) ^ k;
        }
        c.keys.push(b);
    }
    c.px = match mix {
        Mix::Stress if c.r.pct(30) => MAX_ORACLE_PRICE - c.r.below(1000),
        Mix::Stress if c.r.pct(30) => 1 + c.r.below(100),
        _ => 100_000 + c.r.below(1_000_000_000),
    };
    let params = match mix {
        Mix::Realistic => realistic_params(&mut c.r),
        Mix::Stress if c.r.pct(50) => {
            let mut p = gen_params(&mut c.r, true);
            p.max_accounts = MAX_ACCOUNTS as u64;
            p
        }
        _ => {
            if c.r.pct(50) {
                realistic_params(&mut c.r)
            } else {
                gen_params(&mut c.r, true)
            }
        }
    };
    let init_mode = if c.r.pct(30) { "init_in_place" } else { "new" };
    let mut e: Box<RiskEngine> = Box::new(RiskEngine::new(crate::ppure::default_params()));
    let mut w = BufWriter::new(fs::File::create(path).unwrap());
    let header = obj(&[
        ("seed", q(seed)),
        ("engine_commit", q(ENGINE_COMMIT)),
        ("max_accounts", q(MAX_ACCOUNTS)),
        ("mix", q(mix.name())),
        ("init", q(init_mode)),
        ("params", params_json(&params)),
        ("steps", q(steps)),
    ]);
    writeln!(w, "{header}").unwrap();
    let mut sample = sample;
    if let Some(s) = sample.as_deref_mut() {
        s.push(header.clone());
    }
    // step 0: construction
    let (op0, out0) = if init_mode == "new" {
        *e = RiskEngine::new(params);
        ("new", obj(&[("ok", "null".into())]))
    } else {
        zero_engine(&mut e);
        let r = e.init_in_place(params);
        ("init_in_place", res(Ok::<_, String>(r), unit).0)
    };
    let line0 = format!(
        "{{\"step\":\"0\",\"op\":\"{op0}\",\"args\":{},\"out\":{out0},\"rolled_back_state_differed\":false,\"state\":{}}}",
        obj(&[("params", params_json(&params))]),
        state_json(&e)
    );
    writeln!(w, "{line0}").unwrap();
    if let Some(s) = sample.as_deref_mut() {
        s.push(line0);
    }
    let mut snap: Box<RiskEngine> = e.clone();
    let mut prev_inv: BTreeSet<&'static str> = invariants(&e).into_iter().collect();
    let mut prev_cons = e.check_conservation(c.px);
    let mut seen_tags: BTreeSet<String> = BTreeSet::new();
    for n in 1..=steps {
        // the market moves
        let mv = match mix {
            Mix::Realistic => {
                if c.r.pct(3) {
                    c.px / 5
                } else {
                    c.px / 300
                }
            }
            _ => c.px / 50,
        };
        let up = c.r.bool();
        let d = c.r.below(mv + 1);
        c.px = if up { c.px.saturating_add(d) } else { c.px.saturating_sub(d) }.clamp(1, MAX_ORACLE_PRICE);
        let name = pick_op(&mut c, &e, st);
        let step = gen_op(&mut c, &e, name);
        let is_view = step.op.starts_with("view.");
        snap.clone_from(&e);
        let (out, tag, called) = (step.run)(&mut e);
        let failed = !tag.starts_with("ok");
        let mut differed = false;
        if failed {
            differed = *e != *snap;
            if differed {
                *st.mutate_before_fail.entry(step.op.to_string()).or_default().entry(tag_base(&tag)).or_insert(0) += 1;
            }
            e.clone_from(&snap);
        }
        if tag.starts_with("panic") {
            *st.panics.entry(format!("{}: {}", step.op, tag)).or_insert(0) += 1;
        }
        *st.outcomes.entry(step.op.to_string()).or_default().entry(tag.clone()).or_insert(0) += 1;
        if step.op == "execute_trade" {
            let fk = step.args.rsplit("\"fill_kind\":").next().unwrap_or("").trim_matches(|ch| ch == '"' || ch == '}').to_string();
            *st.fill_kinds.entry(fk).or_default().entry(tag.clone()).or_insert(0) += 1;
        }
        st.steps += 1;
        let mut line = format!("{{\"step\":\"{n}\",\"op\":\"{}\",\"args\":{},\"out\":{out}", step.op, step.args);
        if let Some(cl) = called {
            line.push_str(&format!(",\"matcher_called\":{cl}"));
        }
        if is_view {
            line.push('}');
        } else {
            line.push_str(&format!(",\"rolled_back_state_differed\":{differed},\"state\":{}}}", state_json(&e)));
        }
        writeln!(w, "{line}").unwrap();
        if let Some(s) = sample.as_deref_mut() {
            let key = format!("{}|{}", step.op, tag);
            if s.len() < 30 && !is_view && seen_tags.insert(key) {
                s.push(line.clone());
            }
        }
        if !failed && !is_view {
            let inv: BTreeSet<&'static str> = invariants(&e).into_iter().collect();
            for v in inv.difference(&prev_inv) {
                let ent = st.inv_breaks.entry(format!("{}: {v}", step.op)).or_insert((0, String::new()));
                ent.0 += 1;
                if ent.1.is_empty() {
                    ent.1 = format!("{}#{n} args={}", path.file_name().unwrap().to_string_lossy(), step.args);
                }
            }
            prev_inv = inv;
            let cons = e.check_conservation(c.px);
            if prev_cons && !cons && prev_inv.is_empty() {
                let ent = st.conservation_breaks.entry(step.op.to_string()).or_insert((0, String::new()));
                ent.0 += 1;
                if ent.1.is_empty() {
                    ent.1 = format!("{}#{n} px={} args={}", path.file_name().unwrap().to_string_lossy(), c.px, step.args);
                }
            }
            prev_cons = cons;
        }
    }
    w.flush().unwrap();
}

pub fn run(args: &Args, report: &mut String) {
    let mut st = Stats {
        outcomes: BTreeMap::new(),
        mutate_before_fail: BTreeMap::new(),
        panics: BTreeMap::new(),
        inv_breaks: BTreeMap::new(),
        conservation_breaks: BTreeMap::new(),
        fill_kinds: BTreeMap::new(),
        steps: 0,
    };
    let plan = [(Mix::Uniform, 30usize, 2_000usize), (Mix::Realistic, 35, 2_000), (Mix::Stress, 15, 1_000), (Mix::Directed, 20, 2_000)];
    let mut ntraces = 0;
    for (mix, pct, len) in plan {
        if let Some(o) = &args.only {
            if !mix.name().contains(o.as_str()) && !"trace".contains(o.as_str()) {
                continue;
            }
        }
        let budget = args.steps * pct / 100;
        let ntr = budget.div_ceil(len).max(1);
        let per = budget / ntr;
        for k in 0..ntr {
            let seed = fnv1a(&format!("percolator.trace.{}.{k}", mix.name()));
            let path = args.out.join(format!("percolator.trace.{seed}.jsonl"));
            let mut smp = Vec::new();
            let want = k == 0 && args.sample.is_some();
            run_trace(seed, mix, per.max(1), &path, &mut st, if want { Some(&mut smp) } else { None });
            if want {
                let s = args.sample.as_ref().unwrap();
                fs::write(s.join(format!("percolator.trace.{}.jsonl", mix.name())), smp.join("\n") + "\n").unwrap();
            }
            ntraces += 1;
        }
    }
    // report
    let mut total_possible = 0;
    let mut total_hit = 0;
    let mut missing_all = Vec::new();
    report.push_str(&format!("{ntraces} traces, {} steps.\n\n| op | outcomes hit (count) | error variants hit / possible | missing |\n|---|---|---|---|\n", st.steps));
    let mut names: Vec<&str> = mutating_names();
    names.extend(VIEWS.iter());
    for n in names {
        let errs: Vec<&str> = if n == "execute_trade" {
            ALL_RISK_ERRORS.to_vec()
        } else if n.starts_with("view.require") {
            vec!["Unauthorized"]
        } else {
            OPS.iter().find(|o| o.0 == n).map(|o| o.1.to_vec()).unwrap_or_default()
        };
        let empty = BTreeMap::new();
        let h = st.outcomes.get(n).unwrap_or(&empty);
        let hit: Vec<&str> = errs.iter().copied().filter(|x| h.keys().any(|k| k.starts_with(&format!("err:{x}")))).collect();
        let miss: Vec<&str> = errs.iter().copied().filter(|x| !hit.contains(x)).collect();
        if !n.starts_with("view.") {
            total_possible += errs.len();
            total_hit += hit.len();
            missing_all.extend(miss.iter().map(|m| format!("{n}:{m}")));
        }
        let outs: Vec<String> = h.iter().map(|(k, v)| format!("`{k}` ({v})")).collect();
        report.push_str(&format!("| {n} | {} | {}/{} | {} |\n", outs.join(", "), hit.len(), errs.len(), if miss.is_empty() { "-".into() } else { miss.join(", ") }));
    }
    report.push_str(&format!("\nMutating ops: error variants hit {total_hit}/{total_possible}; missing: {}\n", if missing_all.is_empty() { "none".into() } else { missing_all.join(", ") }));
    report.push_str("\n### Mutation before failure (rolled_back_state_differed = true)\n\n");
    for (k, v) in &st.mutate_before_fail {
        report.push_str(&format!("- {k}: {}\n", v.iter().map(|(a, b)| format!("{a} ({b})")).collect::<Vec<_>>().join(", ")));
    }
    report.push_str("\n### Panics\n\n");
    for (k, v) in &st.panics {
        report.push_str(&format!("- {k}: {v}\n"));
    }
    report.push_str("\n### execute_trade outcome by scripted fill\n\n");
    for (k, v) in &st.fill_kinds {
        report.push_str(&format!("- {k}: {}\n", v.iter().map(|(a, b)| format!("{a} ({b})")).collect::<Vec<_>>().join(", ")));
    }
    report.push_str("\n### Harness invariant breaks after a successful step (op: invariant: count, first)\n\n");
    for (k, v) in &st.inv_breaks {
        report.push_str(&format!("- {k}: {} first {}\n", v.0, v.1));
    }
    report.push_str("\n### check_conservation turning false after a successful step with aggregates intact\n\n");
    for (k, v) in &st.conservation_breaks {
        report.push_str(&format!("- {k}: {} first {}\n", v.0, v.1));
    }
    let mbf: Vec<String> = st.mutate_before_fail.keys().cloned().collect();
    println!(
        "traces={ntraces} steps={} error_variants_hit={total_hit}/{total_possible} missing={} mutate_before_fail={} panics={}",
        st.steps,
        if missing_all.is_empty() { "none".into() } else { missing_all.join(",") },
        mbf.join(","),
        st.panics.values().sum::<u64>()
    );
}
