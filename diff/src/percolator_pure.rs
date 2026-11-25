//! Vectors for the associated functions and `&self` readers of `RiskEngine` and `Account`
//! (`percolator/src/colada.rs`). Each input lists only the fields the function reads.

use crate::{arr, catch, obj, q, res, row, val, Entry, Rng, Row};
use colada::{Account, AccountKind, RiskEngine, RiskParams, I128, MAX_ORACLE_PRICE, MAX_POSITION_ABS, U128};
use std::cell::RefCell;

thread_local! {
    static ENG: RefCell<Box<RiskEngine>> = RefCell::new(Box::new(RiskEngine::new(default_params())));
}

pub fn default_params() -> RiskParams {
    RiskParams {
        warmup_period_slots: 100,
        maintenance_margin_bps: 500,
        initial_margin_bps: 1000,
        trading_fee_bps: 10,
        max_accounts: 64,
        max_exec_deviation_bps: 500,
        new_account_fee: U128::new(1_000),
        risk_reduction_threshold: U128::new(0),
        maintenance_fee_per_slot: U128::new(1),
        max_crank_staleness_slots: 50,
        max_funding_rate_bps_per_slot: 5,
        liquidation_fee_bps: 50,
        liquidation_fee_cap: U128::new(1_000_000_000),
        liquidation_buffer_bps: 100,
        min_liquidation_abs: U128::new(1_000),
    }
}

pub fn params_json(p: &RiskParams) -> String {
    obj(&[
        ("warmup_period_slots", q(p.warmup_period_slots)),
        ("maintenance_margin_bps", q(p.maintenance_margin_bps)),
        ("initial_margin_bps", q(p.initial_margin_bps)),
        ("trading_fee_bps", q(p.trading_fee_bps)),
        ("max_accounts", q(p.max_accounts)),
        ("max_exec_deviation_bps", q(p.max_exec_deviation_bps)),
        ("new_account_fee", q(p.new_account_fee.get())),
        ("risk_reduction_threshold", q(p.risk_reduction_threshold.get())),
        ("maintenance_fee_per_slot", q(p.maintenance_fee_per_slot.get())),
        ("max_crank_staleness_slots", q(p.max_crank_staleness_slots)),
        ("max_funding_rate_bps_per_slot", q(p.max_funding_rate_bps_per_slot)),
        ("liquidation_fee_bps", q(p.liquidation_fee_bps)),
        ("liquidation_fee_cap", q(p.liquidation_fee_cap.get())),
        ("liquidation_buffer_bps", q(p.liquidation_buffer_bps)),
        ("min_liquidation_abs", q(p.min_liquidation_abs.get())),
    ])
}

/// Random parameters. `valid` keeps the `new` assertions satisfied.
pub fn gen_params(r: &mut Rng, valid: bool) -> RiskParams {
    let mut p = default_params();
    let small = |r: &mut Rng, hi: u64| if r.pct(10) { r.edge_u64() } else { r.below(hi + 1) };
    p.warmup_period_slots = if r.pct(10) { r.pick(&[0, 1, 2, u64::MAX]) } else { 1 + r.below(2_000) };
    p.maintenance_margin_bps = small(r, 2_000);
    p.initial_margin_bps = small(r, 4_000);
    p.trading_fee_bps = small(r, 200);
    p.max_accounts = if r.pct(20) { r.edge_u64() } else { r.below(80) };
    p.max_exec_deviation_bps = small(r, 3_000);
    p.new_account_fee = U128::new(if r.pct(10) { r.edge_u128() } else { r.below128(10_000) });
    p.risk_reduction_threshold = U128::new(if r.pct(10) { r.edge_u128() } else { r.below128(100_000) });
    p.maintenance_fee_per_slot = U128::new(if r.pct(10) { r.edge_u128() } else { r.below128(20) });
    p.max_crank_staleness_slots = if r.pct(15) { r.edge_u64() } else { r.below(3_000) };
    p.max_funding_rate_bps_per_slot = small(r, 200);
    p.liquidation_fee_bps = small(r, 300);
    p.liquidation_fee_cap = U128::new(if r.pct(10) { r.edge_u128() } else { r.below128(1 << 40) });
    p.liquidation_buffer_bps = small(r, 500);
    p.min_liquidation_abs = U128::new(if r.pct(10) { r.edge_u128() } else { r.below128(1 << 24) });
    if valid {
        if p.maintenance_margin_bps > p.initial_margin_bps {
            core::mem::swap(&mut p.maintenance_margin_bps, &mut p.initial_margin_bps);
        }
        p.trading_fee_bps = p.trading_fee_bps.min(10_000);
        p.liquidation_fee_bps = p.liquidation_fee_bps.min(10_000);
    }
    p
}

pub fn price(r: &mut Rng) -> u64 {
    match r.below(10) {
        0 => r.pick(&[0, 1, 2, MAX_ORACLE_PRICE, MAX_ORACLE_PRICE + 1, MAX_ORACLE_PRICE - 1, u64::MAX]),
        1 => r.edge_u64(),
        2..=4 => 1 + r.below(MAX_ORACLE_PRICE),
        _ => 1_000_000 + r.below(200_000_000),
    }
}
pub fn position(r: &mut Rng) -> i128 {
    let m = match r.below(10) {
        0 => return r.edge_i128(),
        1 => r.pick(&[MAX_POSITION_ABS, MAX_POSITION_ABS + 1, MAX_POSITION_ABS - 1, 0, 1]) as i128,
        2..=4 => r.below128(MAX_POSITION_ABS + 1) as i128,
        _ => r.below128(1 << 40) as i128,
    };
    if r.bool() {
        -m
    } else {
        m
    }
}
fn amount(r: &mut Rng) -> u128 {
    match r.below(10) {
        0..=1 => r.edge_u128(),
        2..=4 => r.below128(1 << 64),
        _ => r.below128(1 << 40),
    }
}
fn signed(r: &mut Rng) -> i128 {
    match r.below(10) {
        0..=1 => r.edge_i128(),
        _ => {
            let m = r.below128(1 << 40) as i128;
            if r.bool() {
                -m
            } else {
                m
            }
        }
    }
}
fn slot(r: &mut Rng) -> u64 {
    if r.pct(15) {
        r.edge_u64()
    } else {
        r.below(100_000)
    }
}

fn gen_account(r: &mut Rng) -> Account {
    let mut a = empty_account();
    a.capital = U128::new(amount(r));
    a.pnl = I128::new(signed(r));
    a.reserved_pnl = if r.pct(60) { 0 } else { r.bits64() };
    a.warmup_started_at_slot = slot(r);
    a.warmup_slope_per_step = U128::new(if r.pct(20) { r.edge_u128() } else { r.below128(1 << 32) });
    a.position_size = I128::new(position(r));
    a.entry_price = price(r);
    a.fee_credits = I128::new(if r.pct(50) { 0 } else { signed(r) });
    a.kind = r.pick(&[0, 1, 0, 1, 2, 255]);
    a
}

fn account_json(a: &Account, fields: &[&str]) -> String {
    let mut v: Vec<(&str, String)> = Vec::new();
    for f in fields {
        let s = match *f {
            "capital" => q(a.capital.get()),
            "pnl" => q(a.pnl.get()),
            "reserved_pnl" => q(a.reserved_pnl),
            "warmup_started_at_slot" => q(a.warmup_started_at_slot),
            "warmup_slope_per_step" => q(a.warmup_slope_per_step.get()),
            "position_size" => q(a.position_size.get()),
            "entry_price" => q(a.entry_price),
            "fee_credits" => q(a.fee_credits.get()),
            "kind" => q(a.kind),
            _ => unreachable!(),
        };
        v.push((f, s));
    }
    obj(&v)
}

/// Sets the four fields that `haircut_ratio` reads; returns their JSON entries.
fn haircut_state(r: &mut Rng, e: &mut RiskEngine) -> Vec<(&'static str, String)> {
    let c_tot = amount(r);
    let ins = amount(r);
    let vault = match r.below(5) {
        0 => amount(r),
        1 => c_tot.saturating_add(ins).saturating_sub(r.below128(1000)),
        _ => c_tot.saturating_add(ins).saturating_add(r.below128(1 << 40)),
    };
    let ppt = if r.pct(15) { 0 } else { amount(r) };
    e.vault = U128::new(vault);
    e.c_tot = U128::new(c_tot);
    e.insurance_fund.balance = U128::new(ins);
    e.pnl_pos_tot = U128::new(ppt);
    vec![
        ("vault", q(vault)),
        ("c_tot", q(c_tot)),
        ("insurance_fund.balance", q(ins)),
        ("pnl_pos_tot", q(ppt)),
    ]
}

const ACC_MTM: [&str; 5] = ["capital", "pnl", "position_size", "entry_price", "fee_credits"];

fn with<T>(f: impl FnOnce(&mut RiskEngine) -> T) -> T {
    ENG.with(|e| f(&mut e.borrow_mut()))
}

fn g_mark_pnl(r: &mut Rng) -> Row {
    let (p, en, o) = (position(r), price(r), price(r));
    let input = obj(&[("pos", q(p)), ("entry", q(en)), ("oracle", q(o))]);
    row(input, res(catch(|| RiskEngine::mark_pnl_for_position(p, en, o)), |v| q(v)), "")
}
fn g_signed_residual(r: &mut Rng) -> Row {
    let (v, c, i) = (amount(r), amount(r), amount(r));
    let input = obj(&[("vault", q(v)), ("c_tot", q(c)), ("insurance", q(i))]);
    let out = val(catch(|| RiskEngine::signed_residual(v, c, i)), |(s, x)| arr(&[s.to_string(), q(x)]));
    let br = if c.checked_add(i).is_none() { "obligations_saturate" } else { "" };
    row(input, out, br)
}
fn g_haircut(r: &mut Rng) -> Row {
    with(|e| {
        let s = haircut_state(r, e);
        let out = val(catch(|| e.haircut_ratio()), |(a, b)| arr(&[q(a), q(b)]));
        row(obj(&[("self", obj(&s))]), out, "")
    })
}
fn g_eff_pos(r: &mut Rng) -> Row {
    with(|e| {
        let s = haircut_state(r, e);
        let p = signed(r);
        let out = val(catch(|| e.effective_pos_pnl(p)), |v| q(v));
        row(obj(&[("self", obj(&s)), ("pnl", q(p))]), out, "")
    })
}
fn g_eff_eq(r: &mut Rng) -> Row {
    with(|e| {
        let s = haircut_state(r, e);
        let a = gen_account(r);
        let out = val(catch(|| e.effective_equity(&a)), |v| q(v));
        row(obj(&[("self", obj(&s)), ("account", account_json(&a, &["capital", "pnl"]))]), out, "")
    })
}
fn g_withdrawable(r: &mut Rng) -> Row {
    with(|e| {
        e.current_slot = slot(r);
        e.params.warmup_period_slots = if r.pct(10) { r.pick(&[0, 1, u64::MAX]) } else { 1 + r.below(2000) };
        let a = gen_account(r);
        let s = vec![("current_slot", q(e.current_slot)), ("params.warmup_period_slots", q(e.params.warmup_period_slots))];
        let out = val(catch(|| e.withdrawable_pnl(&a)), |v| q(v));
        let fields = ["pnl", "reserved_pnl", "warmup_started_at_slot", "warmup_slope_per_step"];
        row(obj(&[("self", obj(&s)), ("account", account_json(&a, &fields))]), out, "")
    })
}
fn margin_params(r: &mut Rng, e: &mut RiskEngine, s: &mut Vec<(&'static str, String)>) {
    e.params.maintenance_margin_bps = if r.pct(10) { r.edge_u64() } else { r.below(2000) };
    e.params.liquidation_buffer_bps = if r.pct(10) { r.edge_u64() } else { r.below(500) };
    e.params.min_liquidation_abs = U128::new(if r.pct(10) { r.edge_u128() } else { r.below128(1 << 24) });
    s.push(("params.maintenance_margin_bps", q(e.params.maintenance_margin_bps)));
    s.push(("params.liquidation_buffer_bps", q(e.params.liquidation_buffer_bps)));
    s.push(("params.min_liquidation_abs", q(e.params.min_liquidation_abs.get())));
}
fn g_liq_close(r: &mut Rng) -> Row {
    with(|e| {
        let mut s = haircut_state(r, e);
        margin_params(r, e, &mut s);
        let a = gen_account(r);
        let o = price(r);
        let out = val(catch(|| e.compute_liquidation_close_amount(&a, o)), |(c, f)| arr(&[q(c), f.to_string()]));
        row(obj(&[("self", obj(&s)), ("account", account_json(&a, &ACC_MTM)), ("oracle_price", q(o))]), out, "")
    })
}
fn g_acc_eq(r: &mut Rng) -> Row {
    with(|e| {
        let a = gen_account(r);
        let out = val(catch(|| e.account_equity(&a)), |v| q(v));
        row(obj(&[("account", account_json(&a, &["capital", "pnl"]))]), out, "")
    })
}
fn g_eq_mtm(r: &mut Rng) -> Row {
    with(|e| {
        let s = haircut_state(r, e);
        let a = gen_account(r);
        let o = price(r);
        let out = val(catch(|| e.account_equity_mtm_at_oracle(&a, o)), |v| q(v));
        row(obj(&[("self", obj(&s)), ("account", account_json(&a, &ACC_MTM)), ("oracle_price", q(o))]), out, "")
    })
}
fn g_above_bps(r: &mut Rng) -> Row {
    with(|e| {
        let s = haircut_state(r, e);
        let a = gen_account(r);
        let o = price(r);
        let bps = if r.pct(10) { r.edge_u64() } else { r.below(3000) };
        let out = val(catch(|| e.is_above_margin_bps_mtm(&a, o, bps)), |v| v.to_string());
        let input = obj(&[("self", obj(&s)), ("account", account_json(&a, &ACC_MTM)), ("oracle_price", q(o)), ("bps", q(bps))]);
        let t = if out.0.contains("true") { "true" } else { "false" };
        row(input, out, t)
    })
}
fn g_above_mm(r: &mut Rng) -> Row {
    with(|e| {
        let mut s = haircut_state(r, e);
        e.params.maintenance_margin_bps = if r.pct(10) { r.edge_u64() } else { r.below(2000) };
        s.push(("params.maintenance_margin_bps", q(e.params.maintenance_margin_bps)));
        let a = gen_account(r);
        let o = price(r);
        let out = val(catch(|| e.is_above_maintenance_margin_mtm(&a, o)), |v| v.to_string());
        let t = if out.0.contains("true") { "true" } else { "false" };
        row(obj(&[("self", obj(&s)), ("account", account_json(&a, &ACC_MTM)), ("oracle_price", q(o))]), out, t)
    })
}
fn g_fresh(r: &mut Rng) -> Row {
    with(|e| {
        e.last_crank_slot = slot(r);
        e.max_crank_staleness_slots = if r.pct(20) { r.edge_u64() } else { r.below(200) };
        let now = if r.pct(50) { e.last_crank_slot.saturating_add(r.below(300)) } else { slot(r) };
        let s = obj(&[("last_crank_slot", q(e.last_crank_slot)), ("max_crank_staleness_slots", q(e.max_crank_staleness_slots))]);
        row(obj(&[("self", s), ("now_slot", q(now))]), res(catch(|| e.require_fresh_crank(now)), |_| "null".into()), "")
    })
}
fn g_sweep(r: &mut Rng) -> Row {
    with(|e| {
        e.last_full_sweep_start_slot = slot(r);
        e.max_crank_staleness_slots = if r.pct(20) { r.edge_u64() } else { r.below(200) };
        let now = if r.pct(50) { e.last_full_sweep_start_slot.saturating_add(r.below(300)) } else { slot(r) };
        let s = obj(&[
            ("last_full_sweep_start_slot", q(e.last_full_sweep_start_slot)),
            ("max_crank_staleness_slots", q(e.max_crank_staleness_slots)),
        ]);
        row(obj(&[("self", s), ("now_slot", q(now))]), res(catch(|| e.require_recent_full_sweep(now)), |_| "null".into()), "")
    })
}
fn g_rrt(r: &mut Rng) -> Row {
    with(|e| {
        let t = r.edge_u128();
        e.params.risk_reduction_threshold = U128::new(t);
        let s = obj(&[("params.risk_reduction_threshold", q(t))]);
        row(obj(&[("self", s)]), val(catch(|| e.risk_reduction_threshold()), |v| q(v)), "")
    })
}
fn g_is_used(r: &mut Rng) -> Row {
    with(|e| {
        for w in e.used.iter_mut() {
            *w = if r.pct(30) { r.edge_u64() } else { r.u64() };
        }
        let idx = if r.pct(80) { r.below(crate::MAX_ACCOUNTS as u64) as usize } else { r.edge_u64() as usize };
        let words: Vec<String> = e.used.iter().map(|w| q(w)).collect();
        let out = val(catch(|| e.is_used(idx)), |v| v.to_string());
        let t = if out.0.contains("true") { "true" } else { "false" };
        row(obj(&[("self", obj(&[("used", arr(&words))])), ("idx", q(idx))]), out, t)
    })
}
fn g_new(r: &mut Rng) -> Row {
    let ok = r.pct(70);
    let p = gen_params(r, ok);
    let out = val(catch(|| Box::new(RiskEngine::new(p))), |e| {
        obj(&[("params", params_json(&e.params)), ("max_crank_staleness_slots", q(e.max_crank_staleness_slots))])
    });
    row(obj(&[("params", params_json(&p))]), out, "")
}

/// Every field of the engine set to its zero bit pattern (fresh zeroed account data).
pub fn empty_account() -> Account {
    Account {
        account_id: 0,
        capital: U128::ZERO,
        kind: 0,
        pnl: I128::ZERO,
        reserved_pnl: 0,
        warmup_started_at_slot: 0,
        warmup_slope_per_step: U128::ZERO,
        position_size: I128::ZERO,
        entry_price: 0,
        funding_index: I128::ZERO,
        matcher_program: [0; 32],
        matcher_context: [0; 32],
        owner: [0; 32],
        fee_credits: I128::ZERO,
        last_fee_slot: 0,
    }
}

pub fn zero_engine(e: &mut RiskEngine) {
    let empty = empty_account();
    let z = U128::ZERO;
    e.vault = z;
    e.insurance_fund.balance = z;
    e.insurance_fund.fee_revenue = z;
    e.params = RiskParams {
        warmup_period_slots: 0,
        maintenance_margin_bps: 0,
        initial_margin_bps: 0,
        trading_fee_bps: 0,
        max_accounts: 0,
        max_exec_deviation_bps: 0,
        new_account_fee: z,
        risk_reduction_threshold: z,
        maintenance_fee_per_slot: z,
        max_crank_staleness_slots: 0,
        max_funding_rate_bps_per_slot: 0,
        liquidation_fee_bps: 0,
        liquidation_fee_cap: z,
        liquidation_buffer_bps: 0,
        min_liquidation_abs: z,
    };
    e.current_slot = 0;
    e.funding_index_qpb_e6 = I128::ZERO;
    e.last_funding_slot = 0;
    e.funding_rate_bps_per_slot_last = 0;
    e.last_crank_slot = 0;
    e.max_crank_staleness_slots = 0;
    e.total_open_interest = z;
    e.c_tot = z;
    e.pnl_pos_tot = z;
    e.liq_cursor = 0;
    e.gc_cursor = 0;
    e.last_full_sweep_start_slot = 0;
    e.last_full_sweep_completed_slot = 0;
    e.crank_cursor = 0;
    e.sweep_start_idx = 0;
    e.lifetime_liquidations = 0;
    e.lifetime_force_realize_closes = 0;
    e.net_lp_pos = I128::ZERO;
    e.lp_sum_abs = z;
    e.lp_max_abs = z;
    e.lp_max_abs_sweep = z;
    e.used.iter_mut().for_each(|w| *w = 0);
    e.num_used_accounts = 0;
    e.next_account_id = 0;
    e.free_head = 0;
    e.next_free.iter_mut().for_each(|w| *w = 0);
    e.accounts.iter_mut().for_each(|a| *a = empty);
}

/// The 16 fields `init_in_place` requires to be zero, in the order it checks them.
pub const INIT_CHECKED: [&str; 16] = [
    "vault",
    "insurance_fund.balance",
    "insurance_fund.fee_revenue",
    "current_slot",
    "funding_index_qpb_e6",
    "last_funding_slot",
    "funding_rate_bps_per_slot_last",
    "last_crank_slot",
    "total_open_interest",
    "c_tot",
    "pnl_pos_tot",
    "num_used_accounts",
    "next_account_id",
    "free_head",
    "used",
    "next_free",
];

pub fn dirty(e: &mut RiskEngine, f: &str, idx: usize) {
    match f {
        "vault" => e.vault = U128::new(1),
        "insurance_fund.balance" => e.insurance_fund.balance = U128::new(1),
        "insurance_fund.fee_revenue" => e.insurance_fund.fee_revenue = U128::new(1),
        "current_slot" => e.current_slot = 1,
        "funding_index_qpb_e6" => e.funding_index_qpb_e6 = I128::new(-1),
        "last_funding_slot" => e.last_funding_slot = 1,
        "funding_rate_bps_per_slot_last" => e.funding_rate_bps_per_slot_last = -1,
        "last_crank_slot" => e.last_crank_slot = 1,
        "total_open_interest" => e.total_open_interest = U128::new(1),
        "c_tot" => e.c_tot = U128::new(1),
        "pnl_pos_tot" => e.pnl_pos_tot = U128::new(1),
        "num_used_accounts" => e.num_used_accounts = 1,
        "next_account_id" => e.next_account_id = 1,
        "free_head" => e.free_head = 1,
        "used" => e.used[idx % e.used.len()] = 1 << (idx % 64),
        "next_free" => e.next_free[idx % crate::MAX_ACCOUNTS] = 1,
        _ => unreachable!(),
    }
}

fn g_init(r: &mut Rng) -> Row {
    with(|e| {
        zero_engine(e);
        let ok = r.pct(60);
        let p = gen_params(r, ok);
        let d = if r.pct(60) { None } else { Some(r.pick(&INIT_CHECKED)) };
        let di = r.below(crate::MAX_ACCOUNTS as u64) as usize;
        if let Some(f) = d {
            dirty(e, f, di);
        }
        let out = res(catch(|| e.init_in_place(p)), |_| {
            obj(&[
                ("params", params_json(&e.params)),
                ("max_crank_staleness_slots", q(e.max_crank_staleness_slots)),
            ])
        });
        let dj = match d {
            None => "null".to_string(),
            Some(f) => obj(&[("field", q(f)), ("index", q(di))]),
        };
        row(obj(&[("params", params_json(&p)), ("nonzero", dj)]), out, "")
    })
}
fn g_kind(r: &mut Rng, which: u8) -> Row {
    let k: u8 = if r.pct(60) { r.pick(&[0, 1]) } else { r.u64() as u8 };
    let a = Account { kind: k, ..empty_account() };
    let v = match which {
        0 => a.is_lp(),
        1 => a.is_user(),
        _ => a.has_valid_kind(),
    };
    row(obj(&[("kind", q(k))]), val(Ok::<bool, String>(v), |v| v.to_string()), if v { "true" } else { "false" })
}
fn g_is_lp(r: &mut Rng) -> Row {
    g_kind(r, 0)
}
fn g_is_user(r: &mut Rng) -> Row {
    g_kind(r, 1)
}
fn g_valid_kind(r: &mut Rng) -> Row {
    g_kind(r, 2)
}
fn g_as_u8(r: &mut Rng) -> Row {
    let k = if r.bool() { AccountKind::User } else { AccountKind::LP };
    row(obj(&[("self", q(format!("{k:?}")))]), val(Ok::<u8, String>(k.as_u8()), |v| q(v)), "")
}

macro_rules! e {
    ($n:expr, $g:ident, $errs:expr) => {
        Entry { name: $n, gen: $g, errors: $errs }
    };
}

pub fn entries() -> Vec<Entry> {
    vec![
        e!("RiskEngine.mark_pnl_for_position", g_mark_pnl, &["Overflow"]),
        e!("RiskEngine.signed_residual", g_signed_residual, &[]),
        e!("RiskEngine.haircut_ratio", g_haircut, &[]),
        e!("RiskEngine.effective_pos_pnl", g_eff_pos, &[]),
        e!("RiskEngine.effective_equity", g_eff_eq, &[]),
        e!("RiskEngine.withdrawable_pnl", g_withdrawable, &[]),
        e!("RiskEngine.compute_liquidation_close_amount", g_liq_close, &[]),
        e!("RiskEngine.account_equity", g_acc_eq, &[]),
        e!("RiskEngine.account_equity_mtm_at_oracle", g_eq_mtm, &[]),
        e!("RiskEngine.is_above_margin_bps_mtm", g_above_bps, &[]),
        e!("RiskEngine.is_above_maintenance_margin_mtm", g_above_mm, &[]),
        e!("RiskEngine.require_fresh_crank", g_fresh, &["Unauthorized"]),
        e!("RiskEngine.require_recent_full_sweep", g_sweep, &["Unauthorized"]),
        e!("RiskEngine.risk_reduction_threshold", g_rrt, &[]),
        e!("RiskEngine.is_used", g_is_used, &[]),
        e!("RiskEngine.new", g_new, &[]),
        e!("RiskEngine.init_in_place", g_init, &["Unauthorized", "Overflow"]),
        e!("Account.is_lp", g_is_lp, &[]),
        e!("Account.is_user", g_is_user, &[]),
        e!("Account.has_valid_kind", g_valid_kind, &[]),
        e!("AccountKind.as_u8", g_as_u8, &[]),
    ]
}
