//! Input generators, one per public function, and the JSON encoding of results.

use crate::{Entry, Rng, Row};
use colada_engine::discovery::{self as d, Support};
use colada_engine::funding as f;
use colada_engine::margin as m;
use colada_engine::math::{self as mt, AuthenticatedQuoteCap, PriceBoundsQ64, SecureReferenceVNext, SecureStepMode, U256};
use colada_engine::solvency::LedgerView;
use std::fmt::{Debug, Display};
use std::panic::{catch_unwind, AssertUnwindSafe};

// ---------- JSON ----------

fn q(x: impl Display) -> String {
    format!("\"{x}\"")
}
fn b(x: bool) -> String {
    x.to_string()
}
fn obj(fields: &[(&str, String)]) -> String {
    let parts: Vec<String> = fields.iter().map(|(k, v)| format!("\"{k}\":{v}")).collect();
    format!("{{{}}}", parts.join(","))
}
fn arr(items: &[String]) -> String {
    format!("[{}]", items.join(","))
}
fn jstr(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

fn nums_after(s: &str, start: char) -> Vec<u128> {
    let tail = &s[s.find(start).unwrap() + 1..];
    tail.split(|c: char| !c.is_ascii_digit())
        .filter(|t| !t.is_empty())
        .map(|t| t.parse().unwrap())
        .collect()
}

pub type L = [u64; 4];

fn limbs(v: U256) -> L {
    let n = nums_after(&format!("{v:?}"), '(');
    [n[0] as u64, n[1] as u64, n[2] as u64, n[3] as u64]
}

fn l_dec(l: L) -> String {
    let mut x = l;
    if x == [0; 4] {
        return "0".into();
    }
    let mut chunks = Vec::new();
    while x != [0; 4] {
        let (qq, r) = l_divmod_small(x, 10_000_000_000_000_000_000);
        chunks.push(r);
        x = qq;
    }
    let mut s = chunks.pop().unwrap().to_string();
    while let Some(c) = chunks.pop() {
        s.push_str(&format!("{c:019}"));
    }
    s
}
fn u256j(v: U256) -> String {
    q(l_dec(limbs(v)))
}
fn lj(l: L) -> String {
    q(l_dec(l))
}
fn pricesj(p: PriceBoundsQ64) -> String {
    let n = nums_after(&format!("{p:?}"), '{');
    obj(&[("p_lo", q(n[0])), ("p_hi", q(n[1]))])
}

// ---------- results ----------

fn catch<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    catch_unwind(AssertUnwindSafe(f)).map_err(|p| {
        p.downcast_ref::<&str>()
            .map(|s| s.to_string())
            .or_else(|| p.downcast_ref::<String>().cloned())
            .unwrap_or_else(|| "panic".into())
            .split('.')
            .next()
            .unwrap()
            .to_string()
    })
}

/// Fallible function: `{"ok": …}` | `{"err": "Variant"}` | `{"panic": "message"}`.
fn res<T, E: Debug>(r: Result<Result<T, E>, String>, enc: impl Fn(&T) -> String) -> (String, String) {
    match r {
        Err(p) => (obj(&[("panic", jstr(&p))]), "panic".into()),
        Ok(Ok(v)) => (obj(&[("ok", enc(&v))]), "ok".into()),
        Ok(Err(e)) => {
            let n = format!("{e:?}");
            (obj(&[("err", q(&n))]), format!("err:{n}"))
        }
    }
}
/// Infallible function: `{"ok": …}` | `{"panic": "message"}`.
fn val<T>(r: Result<T, String>, enc: impl Fn(&T) -> String) -> (String, String) {
    match r {
        Err(p) => (obj(&[("panic", jstr(&p))]), "panic".into()),
        Ok(v) => (obj(&[("ok", enc(&v))]), "ok".into()),
    }
}
fn row(input: String, (out, tag): (String, String), branch: &str) -> Row {
    let tag = if branch.is_empty() { tag } else { format!("{tag}/{branch}") };
    Row { input, out, tag }
}

// ---------- wide helpers (harness only) ----------

fn l_divmod_small(l: L, d: u64) -> (L, u64) {
    let mut out = [0u64; 4];
    let mut rem = 0u128;
    for i in (0..4).rev() {
        let v = (rem << 64) | u128::from(l[i]);
        out[i] = (v / u128::from(d)) as u64;
        rem = v % u128::from(d);
    }
    (out, rem as u64)
}
fn l_add_i(l: L, d: i64) -> L {
    // wrapping add of a small signed delta
    let mut out = l;
    if d >= 0 {
        let mut carry = d as u128;
        for x in out.iter_mut() {
            let v = u128::from(*x) + carry;
            *x = v as u64;
            carry = v >> 64;
        }
    } else {
        let mut borrow = d.unsigned_abs() as u128;
        for x in out.iter_mut() {
            let v = u128::from(*x);
            if v >= borrow {
                *x = (v - borrow) as u64;
                borrow = 0;
            } else {
                *x = ((1u128 << 64) + v - borrow) as u64;
                borrow = 1;
            }
        }
    }
    out
}
fn l_from(x: u128) -> L {
    [x as u64, (x >> 64) as u64, 0, 0]
}
fn l_pow2(k: u32) -> L {
    let mut l = [0u64; 4];
    if k < 256 {
        l[(k / 64) as usize] = 1 << (k % 64);
    }
    l
}
fn l_max() -> L {
    [u64::MAX; 4]
}
fn l_not(l: L) -> L {
    [!l[0], !l[1], !l[2], !l[3]]
}
fn mk(l: L) -> U256 {
    U256::from_limbs_le(l)
}

// ---------- pickers ----------

fn small_delta(r: &mut Rng) -> i64 {
    r.range(-3, 3)
}

/// Unsigned value of `bits` width mixing boundaries, constants, near-constants, uniform and random bit length.
fn pu(r: &mut Rng, bits: u32, consts: &[u128]) -> u128 {
    let max = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
    match r.below(5) {
        0 => {
            let k = r.below(u64::from(bits) + 1) as u32;
            let base = if k == bits { max } else { 1u128 << k };
            base.wrapping_add(small_delta(r) as u128) & max
        }
        1 if !consts.is_empty() => r.pick(consts).wrapping_add(small_delta(r) as u128) & max,
        2 => r.pick(&[0, 1, 2, max, max - 1]),
        3 => r.u128() & max,
        _ => {
            let k = r.below(u64::from(bits) + 1) as u32;
            if k == 0 {
                0
            } else {
                (r.u128() >> (128 - k)) | (1u128 << (k - 1))
            }
        }
    }
}
fn pu64(r: &mut Rng, consts: &[u128]) -> u64 {
    pu(r, 64, consts) as u64
}
fn pu128(r: &mut Rng, consts: &[u128]) -> u128 {
    pu(r, 128, consts)
}
fn pu16(r: &mut Rng, consts: &[u128]) -> u16 {
    pu(r, 16, consts) as u16
}
/// Signed value of `bits` width.
fn pi(r: &mut Rng, bits: u32, consts: &[i128]) -> i128 {
    let min = if bits == 128 { i128::MIN } else { -(1i128 << (bits - 1)) };
    let max = if bits == 128 { i128::MAX } else { (1i128 << (bits - 1)) - 1 };
    let sat = |v: i128| v.clamp(min, max);
    match r.below(5) {
        0 => {
            let k = r.below(u64::from(bits)) as u32;
            let base = if k == bits - 1 { max } else { 1i128 << k };
            let v = sat(base.saturating_add(i128::from(small_delta(r))));
            if r.bool() { sat(-v) } else { v }
        }
        1 if !consts.is_empty() => sat(r.pick(consts).saturating_add(i128::from(small_delta(r)))),
        2 => r.pick(&[0, 1, -1, 2, -2, min, max, min + 1, max - 1]),
        3 => {
            let u = r.u128();
            if bits == 128 { u as i128 } else { ((u << (128 - bits)) as i128) >> (128 - bits) }
        }
        _ => {
            let k = r.below(u64::from(bits)) as u32;
            let mag = if k == 0 { 0 } else { ((r.u128() >> (128 - k)) | (1u128 << (k - 1))) as i128 };
            if r.bool() { -mag } else { mag }
        }
    }
}
fn pi64(r: &mut Rng, consts: &[i128]) -> i64 {
    pi(r, 64, consts) as i64
}
fn pi128(r: &mut Rng, consts: &[i128]) -> i128 {
    pi(r, 128, consts)
}
fn pl(r: &mut Rng) -> L {
    match r.below(6) {
        0 => {
            let k = r.below(257) as u32;
            let base = if k == 256 { l_max() } else { l_pow2(k) };
            l_add_i(base, small_delta(r))
        }
        1 => r.pick(&[[0; 4], [1, 0, 0, 0], l_max(), l_add_i(l_max(), -1), l_pow2(255), l_pow2(128), l_pow2(64), l_pow2(192)]),
        2 => [r.u64(), r.u64(), r.u64(), r.u64()],
        3 => {
            let mut l = [0u64; 4];
            for x in l.iter_mut() {
                let y = r.u64();
                *x = r.pick(&[0, u64::MAX, 1, y]);
            }
            l
        }
        _ => {
            let k = r.below(257) as u32;
            let mut l = [r.u64(), r.u64(), r.u64(), r.u64()];
            for (i, x) in l.iter_mut().enumerate() {
                let lo = i as u32 * 64;
                if k <= lo {
                    *x = 0;
                } else if k < lo + 64 {
                    *x &= (1u64 << (k - lo)) - 1;
                    *x |= 1u64 << (k - lo - 1);
                }
            }
            l
        }
    }
}
fn pdec(r: &mut Rng) -> u8 {
    if r.pct(75) {
        r.range(6, 9) as u8
    } else {
        { let x = r.u64() as u8; r.pick(&[0, 1, 5, 10, 18, 255, x]) }
    }
}

fn dtag(dd: u8) -> String {
    if (6..=9).contains(&dd) { format!("dec{dd}") } else { "dec_other".into() }
}

const SCALES: [u128; 4] = [1_000_000, 10_000_000, 100_000_000, 1_000_000_000];
const Q64: u128 = 1 << 64;
const PMAX: u128 = (u64::MAX as u128) << 32;
const PRICE_C: &[u128] = &[Q64, Q64 - 1, Q64 + 1, 1 << 32, 1 << 96, PMAX, 150 * Q64, Q64 / 1000];
const U64_C: &[u128] = &[1_000_000, 10_000, 5_000, 9_999, 10_001, 1 << 44, 1_000_000_000, 100_000_000, 10_000_000];

fn pprice(r: &mut Rng) -> u128 {
    pu128(r, PRICE_C)
}
fn pprices(r: &mut Rng) -> (u128, u128) {
    let mut lo = pprice(r);
    if lo == 0 {
        lo = 1;
    }
    let hi = match r.below(4) {
        0 => lo,
        1 => lo.saturating_add(r.below(1000) as u128 + 1),
        2 => lo.max(pprice(r)),
        _ => lo.saturating_add(lo / u128::from(r.below(1000) + 1)),
    };
    (lo, hi)
}
fn bounds(p: (u128, u128)) -> PriceBoundsQ64 {
    mt::checked_price_bounds(p.0, p.1).unwrap()
}
fn pricesin(p: (u128, u128)) -> String {
    obj(&[("p_lo", q(p.0)), ("p_hi", q(p.1))])
}

// ---------- math: U256 ----------

fn g_u256_from_u64(r: &mut Rng) -> Row {
    let v = pu64(r, U64_C);
    row(obj(&[("value", q(v))]), val(catch(|| U256::from_u64(v)), |x| u256j(*x)), "")
}
fn g_u256_from_u128(r: &mut Rng) -> Row {
    let v = pu128(r, PRICE_C);
    row(obj(&[("value", q(v))]), val(catch(|| U256::from_u128(v)), |x| u256j(*x)), "")
}
fn g_u256_from_limbs_le(r: &mut Rng) -> Row {
    let l = pl(r);
    let input = obj(&[("value", arr(&l.map(q)))]);
    row(input, val(catch(|| U256::from_limbs_le(l)), |x| u256j(*x)), "")
}
fn g_u256_checked_add(r: &mut Rng) -> Row {
    let a = pl(r);
    let c = if r.pct(30) { l_add_i(l_not(a), small_delta(r)) } else { pl(r) };
    let input = obj(&[("self", lj(a)), ("rhs", lj(c))]);
    row(input, res(catch(|| mk(a).checked_add(mk(c))), |x| u256j(*x)), "")
}
fn g_u256_checked_mul_u64(r: &mut Rng) -> Row {
    let (a, c) = if r.pct(30) {
        let c = pu64(r, U64_C).max(1);
        (l_add_i(l_divmod_small(l_max(), c).0, r.range(-1, 2)), c)
    } else {
        (pl(r), pu64(r, U64_C))
    };
    let input = obj(&[("self", lj(a)), ("rhs", q(c))]);
    row(input, res(catch(|| mk(a).checked_mul_u64(c)), |x| u256j(*x)), "")
}
fn g_u256_div_ceil_bounded(r: &mut Rng) -> Row {
    let a = pl(r);
    let dn = match r.below(5) {
        0 => [0; 4],
        1 => l_add_i(l_pow2(255), small_delta(r)),
        2 => l_from(u128::from(r.u64().max(1))),
        3 => l_add_i(a, small_delta(r)),
        _ => pl(r),
    };
    let fast = a[2] == 0 && a[3] == 0 && dn[2] == 0 && dn[3] == 0;
    let input = obj(&[("self", lj(a)), ("denominator", lj(dn))]);
    let mut br = String::from(if fast { "fast128" } else { "long" });
    let out = res(catch(|| mk(a).div_ceil_bounded(mk(dn))), |x| u256j(*x));
    if dn[3] >> 63 == 1 {
        br.push_str("+den_top_bit");
    }
    row(input, out, &br)
}
fn g_u256_try_u64(r: &mut Rng) -> Row {
    let a = if r.pct(30) { l_add_i(l_pow2(64), small_delta(r)) } else { pl(r) };
    row(obj(&[("self", lj(a))]), res(catch(|| mk(a).try_u64()), |x| q(x)), "")
}

// ---------- math: free functions ----------

fn near_2_192(r: &mut Rng) -> (u128, u128) {
    let a = r.range(64, 128) as u32;
    let lo = if a == 128 { u128::MAX } else { 1u128 << a };
    let left = lo.wrapping_sub(r.below(4) as u128).max(1);
    let e = 192 - a;
    let hi = if e == 128 { u128::MAX } else { 1u128 << e };
    let right = hi.wrapping_add(r.range(-3, 3) as u128).max(1);
    if r.bool() { (left, right) } else { (right, left) }
}
fn mulq_inputs(r: &mut Rng) -> (u128, u128) {
    match r.below(4) {
        0 => near_2_192(r),
        1 => {
            let a = (1u128 << 96).wrapping_add(r.range(-2, 2) as u128);
            let c = (1u128 << 96).wrapping_add(r.range(-2, 2) as u128);
            (a, c)
        }
        _ => (pprice(r), pprice(r)),
    }
}
fn g_mul_q64_floor(r: &mut Rng) -> Row {
    let (a, c) = mulq_inputs(r);
    row(obj(&[("left", q(a)), ("right", q(c))]), res(catch(|| mt::mul_q64_floor(a, c)), |x| q(x)), "")
}
fn g_mul_q64_ceil(r: &mut Rng) -> Row {
    let (a, c) = mulq_inputs(r);
    let exact = a.wrapping_mul(c) as u64 == 0;
    row(
        obj(&[("left", q(a)), ("right", q(c))]),
        res(catch(|| mt::mul_q64_ceil(a, c)), |x| q(x)),
        if exact { "low_limb_zero" } else { "rounded_up" },
    )
}
fn g_compose_confidence_bps(r: &mut Rng) -> Row {
    let (p, lo, hi) = match r.below(4) {
        0 => (pprice(r), pprice(r), pprice(r)),
        1 => {
            // deviation targeted at the u16 envelope edge or the u64 narrowing edge
            let p = if r.bool() { pprice(r).max(1) } else { r.below(100_000) as u128 + 1 };
            let k: u128 = if r.bool() { 65_535 } else { u128::from(u64::MAX) };
            let k = k.wrapping_add(r.range(-2, 2) as u128);
            let dev = p.checked_mul(k).map(|v| v / 10_000).unwrap_or(u128::MAX);
            let dev = dev.wrapping_add(r.range(-2, 2) as u128);
            if r.bool() {
                (p, p.saturating_sub(dev).max(1), p.saturating_add(r.below(3) as u128))
            } else {
                (p, p.saturating_sub(r.below(3) as u128).max(1), p.saturating_add(dev))
            }
        }
        2 => {
            let p = pprice(r).max(1);
            let dev = p / u128::from(r.below(100_000) + 1);
            (p, p - dev.min(p - 1), p.saturating_add(p / u128::from(r.below(100_000) + 1)))
        }
        _ => {
            let p = pprice(r);
            (p, r.pick(&[0, 1, p, p.wrapping_add(1), p.wrapping_sub(1)]), r.pick(&[p, p.wrapping_sub(1), p.wrapping_add(1), u128::MAX]))
        }
    };
    let side = if p >= lo && hi >= p {
        if p - lo >= hi - p { "lower_side" } else { "upper_side" }
    } else {
        ""
    };
    row(
        obj(&[("point", q(p)), ("lower", q(lo)), ("upper", q(hi))]),
        res(catch(|| mt::compose_confidence_bps(p, lo, hi)), |x| q(x)),
        side,
    )
}
fn g_compose_dispersion_bps(r: &mut Rng) -> Row {
    let c: &[u128] = &[0, 1, 5_000, 9_999, 10_000, 10_001, 4_000];
    let (a, c2) = if r.pct(50) {
        let a = r.below(10_001) as i64;
        let est = (10_000 - a) * 10_000 / (10_000 + a);
        (a as u16, (est + small_delta(r)).clamp(0, 65_535) as u16)
    } else {
        (pu16(r, c), pu16(r, c))
    };
    row(obj(&[("left", q(a)), ("right", q(c2))]), res(catch(|| mt::compose_dispersion_bps(a, c2)), |x| q(x)), "")
}
fn g_checked_price_bounds(r: &mut Rng) -> Row {
    let lo = pprice(r);
    let hi = if r.bool() { lo.wrapping_add(r.range(-2, 2) as u128) } else { pprice(r) };
    row(obj(&[("p_lo", q(lo)), ("p_hi", q(hi))]), res(catch(|| mt::checked_price_bounds(lo, hi)), |x| pricesj(*x)), "")
}
fn g_quote_e6_floor_wide(r: &mut Rng) -> Row {
    let (a, p, dd) = (pu64(r, U64_C), pprice(r), pdec(r));
    row(
        obj(&[("atoms", q(a)), ("price_q64", q(p)), ("collateral_decimals", q(dd))]),
        res(catch(|| mt::quote_e6_floor_wide(a, p, dd)), |x| u256j(*x)),
        &dtag(dd),
    )
}
fn ratio_quote(r: &mut Rng, dd: u8) -> L {
    if r.pct(35) && (6..=9).contains(&dd) {
        let scale = SCALES[(dd - 6) as usize] as u64;
        let edge = l_divmod_small([u64::MAX, u64::MAX, u64::MAX, 0], scale).0;
        l_add_i(edge, small_delta(r))
    } else if r.pct(50) {
        l_from(pu128(r, U64_C))
    } else {
        pl(r)
    }
}
fn ratio_input(r: &mut Rng) -> (L, u128, u8) {
    let dd = pdec(r);
    (ratio_quote(r, dd), pprice(r), dd)
}
fn g_atoms_debit_ceil_wide(r: &mut Rng) -> Row {
    let (qq, p, dd) = ratio_input(r);
    row(
        obj(&[("quote_e6_wide", lj(qq)), ("price_q64", q(p)), ("collateral_decimals", q(dd))]),
        res(catch(|| mt::atoms_debit_ceil_wide(mk(qq), p, dd)), |x| u256j(*x)),
        &dtag(dd),
    )
}
fn g_atoms_payout_floor_wide(r: &mut Rng) -> Row {
    let (qq, p, dd) = ratio_input(r);
    row(
        obj(&[("quote_e6_wide", lj(qq)), ("price_q64", q(p)), ("collateral_decimals", q(dd))]),
        res(catch(|| mt::atoms_payout_floor_wide(mk(qq), p, dd)), |x| u256j(*x)),
        &dtag(dd),
    )
}
fn g_credited_quote_e6_wide(r: &mut Rng) -> Row {
    let (a, p, dd) = (pu64(r, U64_C), pprice(r), pdec(r));
    row(
        obj(&[("atoms", q(a)), ("p_lo_q64", q(p)), ("collateral_decimals", q(dd))]),
        res(catch(|| mt::credited_quote_e6_wide(a, p, dd)), |x| u256j(*x)),
        &dtag(dd),
    )
}
fn g_cap_quote_wide(r: &mut Rng) -> Row {
    let cap = pu64(r, U64_C);
    let v = if r.pct(40) { l_add_i(l_from(u128::from(cap)), small_delta(r)) } else { pl(r) };
    let capped = v[1] != 0 || v[2] != 0 || v[3] != 0 || v[0] > cap;
    row(
        obj(&[("value", lj(v)), ("authenticated_cap", q(cap))]),
        val(catch(|| mt::cap_quote_wide(mk(v), AuthenticatedQuoteCap::from_authenticated_parent(cap))), |x| q(x)),
        if capped { "capped" } else { "passthrough" },
    )
}
fn g_open_pre_haircut_requirement(r: &mut Rng) -> Row {
    let im = pu64(r, U64_C);
    let pr = pprices(r);
    let dd = pdec(r);
    let free = if r.pct(60) {
        match mt::open_pre_haircut_requirement(im, bounds(pr), dd, u64::MAX) {
            Ok(o) => o.required_allocation_atoms.saturating_add_signed(small_delta(r)),
            Err(_) => pu64(r, U64_C),
        }
    } else {
        pu64(r, U64_C)
    };
    row(
        obj(&[
            ("initial_margin_quote_e6", q(im)),
            ("prices", pricesin(pr)),
            ("collateral_decimals", q(dd)),
            ("free_atoms", q(free)),
        ]),
        res(catch(|| mt::open_pre_haircut_requirement(im, bounds(pr), dd, free)), |o| {
            obj(&[
                ("required_pre_haircut_quote_e6_wide", u256j(o.required_pre_haircut_quote_e6_wide)),
                ("required_allocation_atoms", q(o.required_allocation_atoms)),
            ])
        }),
        "",
    )
}
fn g_final_debit_partition(r: &mut Rng) -> Row {
    let loss = pu64(r, U64_C);
    let pr = pprices(r);
    let dd = pdec(r);
    let theo = mt::atoms_debit_ceil_wide(U256::from_u64(loss), pr.0, dd).ok().and_then(|t| t.try_u64().ok());
    let elig = match theo {
        Some(t) if r.pct(60) => t.saturating_add_signed(small_delta(r)),
        _ => pu64(r, U64_C),
    };
    let out = catch(|| mt::final_debit_partition(loss, bounds(pr), dd, elig));
    let br = match &out {
        Ok(Ok(p)) => {
            let full = limbs(p.theoretical_debit_atoms_wide)[1..] == [0, 0, 0]
                && limbs(p.theoretical_debit_atoms_wide)[0] <= elig;
            if full {
                "fully_covered"
            } else if p.covered_loss_quote_e6 == loss {
                "partial_cap_binds"
            } else {
                "partial"
            }
        }
        _ => "",
    };
    row(
        obj(&[("loss_quote_e6", q(loss)), ("prices", pricesin(pr)), ("collateral_decimals", q(dd)), ("eligible_atoms", q(elig))]),
        res(out, |p| {
            obj(&[
                ("theoretical_debit_atoms_wide", u256j(p.theoretical_debit_atoms_wide)),
                ("debited_atoms", q(p.debited_atoms)),
                ("covered_loss_quote_e6", q(p.covered_loss_quote_e6)),
                ("uncovered_loss_quote_e6", q(p.uncovered_loss_quote_e6)),
            ])
        }),
        br,
    )
}
fn g_displayed_subatom(r: &mut Rng) -> Row {
    let pr = pprices(r);
    let dd = pdec(r);
    row(
        obj(&[("prices", pricesin(pr)), ("collateral_decimals", q(dd))]),
        res(catch(|| mt::displayed_subatom_impairment_bound_quote_e6(bounds(pr), dd)), |x| u256j(*x)),
        &dtag(dd),
    )
}
fn mint(r: &mut Rng) -> [u8; 32] {
    let mut m = [0u8; 32];
    match r.below(4) {
        0 => {}
        1 => m[r.below(32) as usize] = (r.u64() as u8).max(1),
        _ => {
            for x in m.iter_mut() {
                *x = r.u64() as u8;
            }
        }
    }
    m
}
fn g_identity_price_bounds(r: &mut Rng) -> Row {
    let a = mint(r);
    let c = match r.below(4) {
        0 | 1 => a,
        2 => {
            let mut c = a;
            let i = r.below(32) as usize;
            c[i] = c[i].wrapping_add(1);
            c
        }
        _ => mint(r),
    };
    let dd = if r.pct(70) { 6 } else { pdec(r) };
    let mj = |m: &[u8; 32]| arr(&m.map(q));
    row(
        obj(&[("collateral_mint", mj(&a)), ("quote_mint", mj(&c)), ("authenticated_mint_decimals", q(dd))]),
        res(catch(|| mt::identity_price_bounds_by_address_equality(&a, &c, dd)), |x| pricesj(*x)),
        "",
    )
}
fn g_funded_net_and_capped(r: &mut Rng) -> Row {
    const N: i128 = 1 << 44;
    let size = if r.pct(30) {
        r.pick(&[0, 1, -1, N, -N, N + 1, -N - 1, N - 1, i64::MIN as i128, i64::MAX as i128]) as i64
    } else if r.pct(60) {
        let m = (r.u64() >> r.below(64)) % (N as u64 + 1);
        if r.bool() { -(m as i64) } else { m as i64 }
    } else {
        pi64(r, &[N, -N])
    };
    let entry = if r.pct(5) { 0 } else { pu64(r, U64_C) };
    let exit = match r.below(4) {
        0 => entry.saturating_add_signed(small_delta(r)),
        1 => entry.saturating_add(entry / (r.below(100) + 1)),
        2 => entry.saturating_sub(entry / (r.below(100) + 1)),
        _ => if r.pct(5) { 0 } else { pu64(r, U64_C) },
    };
    let cp = pi128(r, &[Q64 as i128, -(Q64 as i128)]);
    let cur = match r.below(3) {
        0 => cp.saturating_add(pi(r, 70, &[])),
        1 => cp.saturating_add(r.range(-5, 5) as i128 * Q64 as i128 + r.range(-2, 2) as i128),
        _ => pi128(r, &[]),
    };
    let alloc = pu64(r, U64_C);
    let credit = r.bool();
    let out = catch(|| mt::funded_net_and_capped(size, entry, exit, cp, cur, alloc, credit));
    let br = match &out {
        Ok(Ok((raw, _))) => {
            if *raw < -(alloc as i128) {
                "clamp_low"
            } else if *raw > i128::from(size.unsigned_abs()) {
                "clamp_high"
            } else {
                "inside"
            }
        }
        _ => "",
    };
    let br = format!("{br}{}", if credit { "+credit" } else { "+debit_only" });
    row(
        obj(&[
            ("size", q(size)),
            ("entry", q(entry)),
            ("exit", q(exit)),
            ("checkpoint", q(cp)),
            ("current", q(cur)),
            ("allocated_quote_e6", q(alloc)),
            ("credit_funding", b(credit)),
        ]),
        res(out, |(a, c)| arr(&[q(a), q(c)])),
        &br,
    )
}
fn refj(x: &SecureReferenceVNext) -> String {
    obj(&[("lifted", b(x.lifted)), ("ref_q32", q(x.ref_q32)), ("slot", q(x.slot)), ("unix", q(x.unix))])
}
fn g_secure_reference_step(r: &mut Rng) -> Row {
    let ref_q32 = if r.pct(85) {
        let p0 = pu64(r, U64_C) as u128;
        (p0 << 32) | if r.bool() { 0 } else { u128::from(r.u64() as u32) }
    } else {
        pu128(r, &[PMAX, PMAX + 1, u128::MAX / 360_000_000])
    };
    let rs = pu64(r, &[]);
    let ru = pi64(r, &[]);
    let st = SecureReferenceVNext { lifted: r.bool(), ref_q32, slot: rs, unix: ru };
    let slot = match r.below(3) {
        0 => rs.saturating_add(r.below(20_000)),
        1 => rs.saturating_sub(r.below(100)),
        _ => pu64(r, &[]),
    };
    let unix = match r.below(3) {
        0 => ru.saturating_add(r.below(8_000) as i64),
        1 => ru.saturating_sub(r.below(100) as i64),
        _ => pi64(r, &[]),
    };
    let base = (ref_q32 >> 32) as u64;
    let p = match r.below(4) {
        0 => base.saturating_add_signed(small_delta(r)),
        1 => base.saturating_add(base / (r.below(200) + 1)),
        2 => base.saturating_sub(base / (r.below(200) + 1)),
        _ => pu64(r, U64_C),
    };
    let mode = r.pick(&[SecureStepMode::Fresh, SecureStepMode::Open, SecureStepMode::Frozen]);
    let out = catch(|| mt::secure_reference_step(st, p, slot, unix, mode));
    let pq = u128::from(p) << 32;
    let br = match (&out, mode) {
        (_, SecureStepMode::Frozen) => "frozen",
        (Err(_), _) => "",
        (Ok(o), _) if o.ref_q32 == pq => "to_price",
        (Ok(o), _) if *o == st => "hold",
        (Ok(o), _) if o.ref_q32 < pq => "clamp_high",
        _ => "clamp_low",
    };
    row(
        obj(&[("r", refj(&st)), ("p", q(p)), ("slot", q(slot)), ("unix", q(unix)), ("mode", q(format!("{mode:?}")))]),
        val(out, refj),
        &format!("{br}/{mode:?}"),
    )
}
fn fill_inputs(r: &mut Rng) -> (u64, u64, u128, bool) {
    let ref_q32 = if r.pct(80) {
        ((pu64(r, U64_C) as u128) << 32) | u128::from(r.u64() as u32 * r.below(2) as u32)
    } else {
        pu128(r, &[PMAX, PMAX + 1])
    };
    let base = (ref_q32 >> 32) as u64;
    let p = match r.below(3) {
        0 => base.saturating_add_signed(small_delta(r)),
        1 => base.saturating_add_signed((base / (r.below(50) + 1)) as i64 * if r.bool() { 1 } else { -1 }),
        _ => pu64(r, U64_C),
    };
    (pu64(r, U64_C), p, ref_q32, r.bool())
}
fn g_secure_fill(r: &mut Rng) -> Row {
    let (x, p, rf, buy) = fill_inputs(r);
    row(
        obj(&[("x", q(x)), ("p", q(p)), ("ref_q32", q(rf)), ("buy", b(buy))]),
        val(catch(|| mt::secure_fill(x, p, rf, buy)), |v| q(v)),
        if buy { "buy" } else { "sell" },
    )
}
fn g_checked_secure_fill(r: &mut Rng) -> Row {
    let (x, p, rf, buy) = fill_inputs(r);
    row(
        obj(&[("x", q(x)), ("p", q(p)), ("ref_q32", q(rf)), ("buy", b(buy))]),
        res(catch(|| mt::checked_secure_fill(x, p, rf, buy)), |v| q(v)),
        if buy { "buy" } else { "sell" },
    )
}
fn g_secure_breaker(r: &mut Rng) -> Row {
    let rf = if r.pct(85) { (pu64(r, U64_C) as u128) << 32 | u128::from(r.u64() as u32) } else { pu128(r, &[PMAX]) };
    let edge = rf / 20;
    let pq = match r.below(3) {
        0 => rf.saturating_add(edge),
        1 => rf.saturating_sub(edge),
        _ => u128::from(pu64(r, U64_C)) << 32,
    };
    let p = ((pq >> 32) as u64).saturating_add_signed(small_delta(r));
    let buy = r.bool();
    let out = catch(|| mt::secure_breaker_allows_open(p, rf, buy));
    let br = match &out {
        Ok(true) => "allows",
        Ok(false) => "blocks",
        _ => "",
    };
    row(obj(&[("p", q(p)), ("ref_q32", q(rf)), ("buy", b(buy))]), val(out, |v| b(*v)), br)
}
fn g_from_authenticated_parent(r: &mut Rng) -> Row {
    let v = pu64(r, U64_C);
    row(
        obj(&[("value", q(v))]),
        val(catch(|| AuthenticatedQuoteCap::from_authenticated_parent(v)), |c| q(nums_after(&format!("{c:?}"), '(')[0])),
        "",
    )
}

// ---------- funding ----------

const DEADBAND: i128 = 429_496 * 5;
const MAXPREM: i128 = 429_496 * 300;
const RATECAP: i128 = ((1i128 << 64) / 10_000) * 10;
const PREM_C: &[i128] = &[DEADBAND, -DEADBAND, MAXPREM, -MAXPREM, 34_359_738, -34_359_738, 34_359_739, -34_359_739];

fn g_clamp_premium(r: &mut Rng) -> Row {
    let p = pi64(r, PREM_C);
    let br = if p.saturating_abs() < DEADBAND as i64 {
        "deadband"
    } else if p.saturating_abs() > MAXPREM as i64 || p == i64::MIN {
        "clamped"
    } else {
        "passthrough"
    };
    row(obj(&[("premium_q32", q(p))]), val(catch(|| f::clamp_funding_premium_q32(p)), |v| q(v)), br)
}
fn div_inputs(r: &mut Rng) -> (i128, i128) {
    let n = pi128(r, &[]);
    let d = match r.below(5) {
        0 => r.pick(&[0, -1, 1, i128::MIN, i128::MAX, 9_000, 1 << 64]),
        1 => r.range(-20, 20) as i128,
        _ => pi128(r, &[9_000, 1 << 64]),
    };
    (if r.pct(10) { i128::MIN } else { n }, d)
}
fn g_div_trunc(r: &mut Rng) -> Row {
    let (n, dn) = div_inputs(r);
    row(obj(&[("numerator", q(n)), ("denominator", q(dn))]), res(catch(|| f::div_i128_trunc_toward_zero(n, dn)), |v| q(v)), "")
}
fn g_div_floor(r: &mut Rng) -> Row {
    let (n, dn) = div_inputs(r);
    let br = match (n.checked_rem(dn), n.checked_div(dn)) {
        (Some(0), _) => "exact",
        (Some(rm), Some(_)) if (rm > 0) != (dn > 0) => "adjusted",
        (Some(_), _) => "truncated",
        _ => "",
    };
    row(obj(&[("numerator", q(n)), ("denominator", q(dn))]), res(catch(|| f::div_i128_floor(n, dn)), |v| q(v)), br)
}
fn g_rate_from_premium(r: &mut Rng) -> Row {
    let p = pi64(r, PREM_C);
    let out = catch(|| f::funding_rate_q64_64_from_premium_q32(p));
    let br = match &out {
        Ok(Ok(v)) if *v == RATECAP || *v == -RATECAP => "at_cap",
        Ok(Ok(0)) => "zero",
        _ => "inside",
    };
    row(obj(&[("premium_q32", q(p))]), res(out, |v| q(v)), br)
}
fn g_funding_index_step(r: &mut Rng) -> Row {
    let rate = if r.pct(60) { r.range(-1 << 40, 1 << 40) as i128 * (RATECAP >> 40) + r.range(-5, 5) as i128 } else { pi128(r, &[RATECAP, -RATECAP]) };
    let rem = if r.pct(70) { r.range(-8_999, 8_999) as i128 } else { pi128(r, &[9_000, -9_000]) };
    let cum = pi128(r, &[]);
    let last = pu64(r, &[]);
    let acc = match r.below(4) {
        0 => r.pick(&[0, 1, 9_000, 8_999, 9_001]),
        1 => r.below(100_000),
        _ => pu64(r, &[9_000]),
    };
    let br = if acc == 0 {
        "noop"
    } else {
        match rate.checked_mul(i128::from(acc)) {
            None => "ovf_mul",
            Some(n) => match n.checked_add(rem) {
                None => "ovf_add_remainder",
                Some(n) => {
                    if cum.checked_add(n / 9_000).is_none() {
                        "ovf_index"
                    } else if last.checked_add(acc).is_none() {
                        "ovf_slot"
                    } else {
                        "step"
                    }
                }
            },
        }
    };
    row(
        obj(&[
            ("cumulative_funding_index_q64_64", q(cum)),
            ("funding_index_pre_division_remainder", q(rem)),
            ("last_funding_accrual_slot", q(last)),
            ("accrued_slots", q(acc)),
            ("funding_rate_q64_64_per_9000_slots", q(rate)),
        ]),
        res(catch(|| f::funding_index_step_q64_64(cum, rem, last, acc, rate)), |s| {
            obj(&[
                ("cumulative_funding_index_q64_64", q(s.cumulative_funding_index_q64_64)),
                ("funding_rate_q64_64_per_9000_slots", q(s.funding_rate_q64_64_per_9000_slots)),
                ("funding_index_pre_division_remainder", q(s.funding_index_pre_division_remainder)),
                ("last_funding_accrual_slot", q(s.last_funding_accrual_slot)),
                ("changed", b(s.changed)),
            ])
        }),
        br,
    )
}
fn g_funding_pnl(r: &mut Rng) -> Row {
    let size = if r.pct(60) { r.range(-1 << 44, 1 << 44) } else { pi64(r, &[]) };
    let entry = pi128(r, &[]);
    let cur = match r.below(3) {
        0 => entry.saturating_add(pi(r, 80, &[])),
        1 => entry.saturating_add(r.range(-1 << 30, 1 << 30) as i128 * (1 << 40)),
        _ => pi128(r, &[]),
    };
    let carry = pu64(r, &[]);
    let br = if size == 0 {
        "size_zero"
    } else {
        match cur.checked_sub(entry) {
            None => "ovf_delta",
            Some(dl) => match i128::from(size).checked_mul(dl) {
                None => "ovf_mul",
                Some(n) => match n.checked_neg() {
                    None => "ovf_neg",
                    Some(n) => match n.checked_add(i128::from(carry)) {
                        None => "ovf_carry",
                        Some(c) => {
                            let fl = c.div_euclid(1i128 << 64);
                            if fl > i128::from(i64::MAX) || fl < i128::from(i64::MIN) {
                                "ovf_range"
                            } else {
                                "realized"
                            }
                        }
                    },
                },
            },
        }
    };
    row(
        obj(&[
            ("signed_size", q(size)),
            ("entry_funding_index_q64_64", q(entry)),
            ("current_funding_index_q64_64", q(cur)),
            ("carried_remainder_quote_q64_64", q(carry)),
        ]),
        res(catch(|| f::funding_pnl_for_signed_size_values(size, entry, cur, carry)), |(a, c)| arr(&[q(a), q(c)])),
        br,
    )
}
fn g_price_pnl(r: &mut Rng) -> Row {
    let pos = if r.pct(10) { 0 } else { pi64(r, &[]) };
    let close = if r.pct(10) { 0 } else { pu64(r, U64_C) };
    let entry = if r.pct(10) { 0 } else { pu64(r, U64_C) };
    let exec = match r.below(3) {
        0 => entry.saturating_add_signed(small_delta(r)),
        1 => if r.pct(10) { 0 } else { pu64(r, U64_C) },
        _ => {
            let d = entry / (r.below(100) + 1);
            if r.bool() { entry.saturating_add(d) } else { entry - d }
        }
    };
    let br = if pos == 0 || close == 0 || entry == 0 || exec == 0 {
        ""
    } else {
        let s = if pos > 0 { close as i128 } else { -(close as i128) };
        match (exec as i128 - entry as i128).checked_mul(s) {
            None => "ovf_mul",
            Some(n) => {
                let p = n.div_euclid(entry as i128);
                if p > i64::MAX as i128 {
                    "saturated_high"
                } else if p < i64::MIN as i128 {
                    "ovf_low"
                } else {
                    "in_range"
                }
            }
        }
    };
    row(
        obj(&[("position_size", q(pos)), ("close_abs_size", q(close)), ("entry_price", q(entry)), ("execution_price", q(exec))]),
        res(catch(|| f::price_pnl_for_quote_notional(pos, close, entry, exec)), |v| q(v)),
        br,
    )
}

// ---------- margin ----------

const BPS_C: &[u128] = &[500, 250, 200, 100, 10_000, 10_001, 5_000, 5_001, 9_999];
fn margin_inputs(r: &mut Rng) -> (u64, u16) {
    let bps = pu16(r, BPS_C);
    let n = if r.pct(30) && bps > 0 {
        let edge = (u128::from(u64::MAX) * 10_000 / u128::from(bps)).min(u128::from(u64::MAX)) as u64;
        edge.saturating_add_signed(small_delta(r))
    } else {
        pu64(r, U64_C)
    };
    (n, bps)
}
fn g_initial_margin_requirement(r: &mut Rng) -> Row {
    let (n, bps) = margin_inputs(r);
    row(obj(&[("notional", q(n)), ("initial_margin_bps", q(bps))]), res(catch(|| m::initial_margin_requirement(n, bps)), |v| q(v)), "")
}
fn g_margin_requirement_ceil(r: &mut Rng) -> Row {
    let (n, bps) = margin_inputs(r);
    row(obj(&[("notional", q(n)), ("margin_bps", q(bps))]), res(catch(|| m::margin_requirement_ceil(n, bps)), |v| q(v)), "")
}
fn g_validate_requested(r: &mut Rng) -> Row {
    let mk_ = pu16(r, BPS_C);
    let rq = if r.bool() { mk_.saturating_add_signed(small_delta(r) as i16) } else { pu16(r, BPS_C) };
    let br = if rq < mk_ { "below_market" } else if rq > 5_000 && rq != mk_ { "above_5000" } else { "admitted" };
    row(obj(&[("requested", q(rq)), ("market", q(mk_))]), res(catch(|| m::validate_requested_initial_margin(rq, mk_)), |_| "null".into()), br)
}
fn pair_inputs(r: &mut Rng) -> (u16, u16, i64, u16) {
    let (im, mm) = match r.below(4) {
        0 => (500, 250),
        1 => (200, 100),
        2 => (r.pick(&[500, 200, 499, 501, 199, 201]), r.pick(&[250, 100, 249, 251, 99, 101])),
        _ => (pu16(r, BPS_C), pu16(r, BPS_C)),
    };
    let st = if r.pct(80) { r.range(-1, 3) } else { pi64(r, &[]) };
    let cf = if r.pct(80) { r.pick(&[0, 1, 50, 99, 100, 101]) } else { pu16(r, BPS_C) };
    (im, mm, st, cf)
}
fn g_margin_pair_admissible(r: &mut Rng) -> Row {
    let (im, mm, st, cf) = pair_inputs(r);
    let br = if im == 500 && mm == 250 { "tier0_pair" } else if im == 200 && mm == 100 { "tier1_pair" } else { "other_pair" };
    row(
        obj(&[("initial_margin_bps", q(im)), ("maintenance_margin_bps", q(mm)), ("max_staleness_secs", q(st)), ("max_confidence_bps", q(cf))]),
        val(catch(|| m::margin_pair_admissible(im, mm, st, cf)), |v| b(*v)),
        br,
    )
}
fn g_is_margin_pair_admissible(r: &mut Rng) -> Row {
    let (im, mm, st, cf) = pair_inputs(r);
    let (im, mm) = if r.pct(10) { (r.pick(&[10_000, 10_001, 65_535]), mm) } else if r.pct(5) { (im, im) } else { (im, mm) };
    let oe = r.pct(80);
    let tv = if r.pct(80) { r.pick(&[0, 1, 2]) } else { pu16(r, &[]) };
    let out = catch(|| m::is_margin_pair_admissible(im, mm, oe, st, cf, tv));
    let br = if im > 10_000 || mm >= im {
        "range_reject"
    } else if im == 500 && mm == 250 {
        "tier0"
    } else if im == 200 && mm == 100 {
        "tier1_pair"
    } else {
        "other"
    };
    let v = matches!(out, Ok(true));
    row(
        obj(&[
            ("initial_margin_bps", q(im)),
            ("maintenance_margin_bps", q(mm)),
            ("oracle_enabled", b(oe)),
            ("max_staleness_secs", q(st)),
            ("max_confidence_bps", q(cf)),
            ("template_version", q(tv)),
        ]),
        val(out, |v| b(*v)),
        &format!("{br}={v}"),
    )
}

// ---------- solvency ----------

fn g_free_user_atoms_total(r: &mut Rng) -> Row {
    let mut parts = [0u64; 4];
    let big = r.pct(20);
    for x in parts.iter_mut() {
        *x = if big { pu64(r, &[]) } else { r.u64() >> r.range(3, 63) };
    }
    let sum = parts.iter().try_fold(0u64, |a, x| a.checked_add(*x));
    let rec = match (sum, r.below(3)) {
        (Some(s), 0 | 1) => s.saturating_add_signed(small_delta(r)),
        _ => pu64(r, &[]),
    };
    let vault = if r.pct(70) { rec.saturating_add_signed(small_delta(r)) } else { pu64(r, &[]) };
    let lv = LedgerView {
        recognized_raw_atoms: rec,
        seed_atoms: parts[0],
        allocated_user_atoms_total: parts[1],
        backing_atoms: parts[2],
        atom_claims_payable_total: parts[3],
        vault_raw_atoms: vault,
    };
    let br = if vault < rec {
        "vault_below_recognized"
    } else if sum.is_none() {
        "nonfree_overflow"
    } else if rec < sum.unwrap() {
        "recognized_below_nonfree"
    } else {
        "free"
    };
    row(
        obj(&[(
            "self",
            obj(&[
                ("recognized_raw_atoms", q(rec)),
                ("seed_atoms", q(parts[0])),
                ("allocated_user_atoms_total", q(parts[1])),
                ("backing_atoms", q(parts[2])),
                ("atom_claims_payable_total", q(parts[3])),
                ("vault_raw_atoms", q(vault)),
            ]),
        )]),
        res(catch(|| lv.free_user_atoms_total()), |v| q(v)),
        br,
    )
}

// ---------- discovery ----------

fn pair(a: u128, c: u128) -> String {
    arr(&[q(a), q(c)])
}
fn sat_in(r: &mut Rng, k: u128) -> u128 {
    if r.pct(30) {
        (u128::MAX / k).wrapping_add(small_delta(r) as u128)
    } else {
        pu128(r, &[d::DEPTH_BUDGET_CAP, 1_000_000])
    }
}
fn g_live_point_cap(r: &mut Rng) -> Row {
    let x = sat_in(r, 3);
    let br = if x.checked_mul(3).is_none() { "saturated" } else { "exact" };
    row(obj(&[("depth_usdc", q(x))]), val(catch(|| d::live_point_cap(x)), |v| q(v)), br)
}
fn g_live_point_market_cap(r: &mut Rng) -> Row {
    let x = sat_in(r, 10);
    let br = if x.checked_mul(10).is_none() { "saturated" } else { "exact" };
    row(obj(&[("depth_usdc", q(x))]), val(catch(|| d::live_point_market_cap(x)), |v| q(v)), br)
}
fn g_sampled_caps(r: &mut Rng) -> Row {
    let x = if r.bool() { sat_in(r, 1_000) } else { sat_in(r, 2_500) };
    let br = if x.checked_mul(2_500).is_none() { "saturated" } else { "exact" };
    row(obj(&[("floor_usdc", q(x))]), val(catch(|| d::sampled_caps(x)), |(a, c)| pair(*a, *c)), br)
}
fn g_secure_caps(r: &mut Rng) -> Row {
    let x = if r.bool() { sat_in(r, 25) } else { sat_in(r, 35) };
    let br = if x.checked_mul(35).is_none() { "saturated" } else { "exact" };
    row(obj(&[("floor_usdc", q(x))]), val(catch(|| d::secure_caps(x)), |(a, c)| pair(*a, *c)), br)
}
fn g_point_caps(r: &mut Rng) -> Row {
    let lift = r.bool();
    let x = sat_in(r, if lift { 35 } else { 2_500 });
    row(
        obj(&[("floor_usdc", q(x)), ("secure_lift", b(lift))]),
        val(catch(|| d::point_caps(x, lift)), |(a, c)| pair(*a, *c)),
        if lift { "secure" } else { "sampled" },
    )
}
fn rand_bits(r: &mut Rng, k: u32) -> u128 {
    if k == 0 {
        0
    } else {
        (r.u128() >> (128 - k)) | (1u128 << (k - 1))
    }
}
fn g_sampled_floor_usdc(r: &mut Rng) -> Row {
    let dd: u8 = if r.pct(85) { r.below(19) as u8 } else { r.pick(&[19, 20, 255]) };
    let (fl, lo) = match r.below(3) {
        0 => {
            // around the u128 result edge (a + b ≈ 192 − 19.93 + 3.32 d) or the 256-bit product edge (a + b ≈ 236)
            let target = if r.bool() { 172 + (f64::from(dd) * 3.3219) as i64 } else { 236 };
            let a = r.range(1, 128);
            let bb = (target - a + r.range(-2, 2)).clamp(1, 128);
            (rand_bits(r, a as u32), rand_bits(r, bb as u32))
        }
        1 => (pu128(r, &[1_000_000, Q64]), r.pick(&[Q64, 0, 1, Q64 - 1, Q64 + 1])),
        _ => (pu128(r, &[1_000_000]), pprice(r)),
    };
    let br = if dd > 18 || lo == 0 { "bad_args" } else { "" };
    let out = catch(|| d::sampled_floor_usdc(fl, lo, dd));
    let br = match (&out, br) {
        (_, "bad_args") => "bad_args".to_string(),
        (Ok(Err(_)), _) => "too_wide".to_string(),
        _ => "ok_range".to_string(),
    };
    row(obj(&[("floor", q(fl)), ("lower_x64", q(lo)), ("quote_decimals", q(dd))]), res(out, |v| q(v)), &br)
}
fn supj(s: Support) -> String {
    match s {
        None => "null".into(),
        Some((a, c)) => pair(u128::from(a), u128::from(c)),
    }
}
fn psup(r: &mut Rng, base: u32) -> Support {
    match r.below(10) {
        0 | 1 => d::POINT,
        2 => None,
        3 => Some((r.u64() as u32, r.u64() as u32)),
        _ => {
            let s = base.saturating_add(r.below(200) as u32);
            Some((s, s.saturating_add(r.range(100, 400) as u32)))
        }
    }
}
fn g_span(r: &mut Rng) -> Row {
    let c: &[i128] = &[u32::MAX as i128, u32::MAX as i128 + 1, 0, -1];
    let (s, e) = (pi64(r, c), pi64(r, c));
    row(obj(&[("start", q(s)), ("end", q(e))]), res(catch(|| d::span(s, e)), |(a, c)| pair(u128::from(*a), u128::from(*c))), "")
}
fn g_meet(r: &mut Rng) -> Row {
    let base = r.u64() as u32;
    let (a, c) = (psup(r, base), psup(r, base));
    let br = match (a, c) {
        (Some(_), Some(_)) => "both",
        (None, None) => "none_none",
        _ => "one_none",
    };
    row(obj(&[("a", supj(a)), ("b", supj(c))]), val(catch(|| d::meet(a, c)), |v| supj(*v)), br)
}
fn g_overlap(r: &mut Rng) -> Row {
    let n = r.below(6) as usize;
    let base = if r.pct(80) { r.below(1 << 30) as u32 } else { r.u64() as u32 };
    let legs: Vec<(Support, bool)> = (0..n).map(|_| (psup(r, base), r.pct(35))).collect();
    let out = catch(|| d::overlap(&legs));
    let real = legs.iter().filter(|(s, _)| *s != d::POINT).count();
    let sampled = (real > 1 || real < legs.len()) && legs.iter().any(|(s, sm)| *s != d::POINT && *sm);
    let br = if legs.is_empty() {
        "empty"
    } else if real == 0 {
        "all_point"
    } else if legs.iter().any(|(s, _)| s.is_none()) {
        if sampled { "unsupported_sampled" } else { "unsupported_unsampled" }
    } else if sampled {
        "sampled_window"
    } else {
        "unsampled"
    };
    let lj_: Vec<String> = legs.iter().map(|(s, sm)| arr(&[supj(*s), b(*sm)])).collect();
    row(obj(&[("legs", arr(&lj_))]), res(out, |v| supj(*v)), br)
}
fn g_depth_multiple_bps(r: &mut Rng) -> Row {
    let rows = pu64(r, &[1, 2, 0]) as usize;
    row(obj(&[("rows", q(rows))]), val(catch(|| d::depth_multiple_bps(rows)), |v| q(v)), if rows == 1 { "single_row" } else { "many_rows" })
}
fn g_depth_budget(r: &mut Rng) -> Row {
    let mult = if r.pct(60) { r.pick(&[d::DEPTH_MULTIPLE_BPS, d::SINGLE_ROW_MULTIPLE_BPS]) } else { pu128(r, &[10_000]) };
    let dep = if r.pct(30) && mult > 0 {
        let e = if r.bool() { u128::MAX / mult } else { d::DEPTH_BUDGET_CAP * 10_000 / mult };
        e.wrapping_add(small_delta(r) as u128)
    } else {
        pu128(r, &[d::DEPTH_BUDGET_CAP, 1_000_000])
    };
    let br = match dep.checked_mul(mult) {
        None => "overflow",
        Some(v) if v / 10_000 > d::DEPTH_BUDGET_CAP => "capped",
        _ => "under_cap",
    };
    row(obj(&[("depth_usd_e6", q(dep)), ("multiple_bps", q(mult))]), res(catch(|| d::depth_budget(dep, mult)), |v| q(v)), br)
}
fn g_floor_cap(r: &mut Rng) -> Row {
    let fl = if r.pct(25) { (u128::MAX / 10_000).wrapping_add(small_delta(r) as u128) } else { pu128(r, &[1_000_000]) };
    let dv = pu16(r, BPS_C);
    let sf = pu16(r, &[1, 2, 3, 10]);
    row(
        obj(&[("floor", q(fl)), ("max_oracle_deviation_bps", q(dv)), ("cap_safety_factor", q(sf))]),
        res(catch(|| d::floor_cap(fl, dv, sf)), |v| q(v)),
        "",
    )
}
fn closeout_inputs(r: &mut Rng) -> (u16, u64) {
    let bps = pu16(r, BPS_C);
    let basis = if r.pct(40) && bps > 0 {
        let e = if r.bool() {
            (u128::from(u64::MAX) * 10_000 + 9_999) / u128::from(bps)
        } else {
            (10_000 + u128::from(bps) - 1) / u128::from(bps)
        };
        (e.min(u128::from(u64::MAX)) as u64).saturating_add_signed(small_delta(r))
    } else {
        pu64(r, U64_C)
    };
    (bps, basis)
}
fn g_closeout_notional_cap(r: &mut Rng) -> Row {
    let (bps, basis) = closeout_inputs(r);
    row(
        obj(&[("max_trader_open_interest_bps", q(bps)), ("liquidity_basis", q(basis))]),
        res(catch(|| d::closeout_notional_cap(bps, basis)), |v| q(v)),
        "",
    )
}
fn g_validate_live_notional(r: &mut Rng) -> Row {
    let (bps, free) = closeout_inputs(r);
    let kappa = pu16(r, BPS_C);
    let pol = pu128(r, &[1 << 44, 0, 1_000_000]);
    let rv = u128::from(free) * u128::from(kappa) / 10_000;
    let cc = u128::from(free) * u128::from(bps) / 10_000;
    let cap = (1u128 << 44).min(pol).min(rv.min(cc));
    let post = if r.pct(50) { (cap.min(u128::from(u64::MAX)) as u64).saturating_add_signed(small_delta(r)) } else { pu64(r, U64_C) };
    let br = if cc == 0 {
        ""
    } else if cap == 0 {
        "zero_cap"
    } else if u128::from(post) > cap {
        "above_cap"
    } else {
        "within_cap"
    };
    row(
        obj(&[
            ("max_trader_open_interest_bps", q(bps)),
            ("free_equity", q(free)),
            ("kappa_vault_bps", q(kappa)),
            ("max_notional_policy", q(pol)),
            ("post_abs_notional", q(post)),
        ]),
        res(catch(|| d::validate_live_notional(bps, free, kappa, pol, post)), |_| "null".into()),
        br,
    )
}

// ---------- registry ----------

macro_rules! e {
    ($m:expr, $n:expr, $g:expr, [$($err:expr),*]) => {
        Entry { module: $m, name: $n, gen: $g, errors: &[$($err),*] }
    };
}

pub fn entries() -> Vec<Entry> {
    vec![
        e!("math", "U256.from_u64", g_u256_from_u64, []),
        e!("math", "U256.from_u128", g_u256_from_u128, []),
        e!("math", "U256.from_limbs_le", g_u256_from_limbs_le, []),
        e!("math", "U256.checked_add", g_u256_checked_add, ["U256Overflow"]),
        e!("math", "U256.checked_mul_u64", g_u256_checked_mul_u64, ["U256Overflow"]),
        e!("math", "U256.div_ceil_bounded", g_u256_div_ceil_bounded, ["ZeroDenominator"]),
        e!("math", "U256.try_u64", g_u256_try_u64, ["InvalidNarrowing"]),
        e!("math", "mul_q64_floor", g_mul_q64_floor, ["ZeroPrice", "InvalidNarrowing"]),
        e!("math", "mul_q64_ceil", g_mul_q64_ceil, ["ZeroPrice", "InvalidNarrowing"]),
        e!("math", "compose_confidence_bps", g_compose_confidence_bps, ["InvertedPriceBounds", "InvalidNarrowing", "OutOfEnvelope"]),
        e!("math", "compose_dispersion_bps", g_compose_dispersion_bps, ["OutOfEnvelope"]),
        e!("math", "AuthenticatedQuoteCap.from_authenticated_parent", g_from_authenticated_parent, []),
        e!("math", "checked_price_bounds", g_checked_price_bounds, ["ZeroPrice", "InvertedPriceBounds"]),
        e!("math", "quote_e6_floor_wide", g_quote_e6_floor_wide, ["InvalidDecimals", "ZeroPrice"]),
        e!("math", "atoms_debit_ceil_wide", g_atoms_debit_ceil_wide, ["InvalidDecimals", "ZeroPrice", "OutOfEnvelope"]),
        e!("math", "atoms_payout_floor_wide", g_atoms_payout_floor_wide, ["InvalidDecimals", "ZeroPrice", "OutOfEnvelope"]),
        e!("math", "credited_quote_e6_wide", g_credited_quote_e6_wide, ["InvalidDecimals", "ZeroPrice"]),
        e!("math", "cap_quote_wide", g_cap_quote_wide, []),
        e!("math", "open_pre_haircut_requirement", g_open_pre_haircut_requirement, ["InvalidDecimals", "InvalidNarrowing", "InsufficientFreeAtoms"]),
        e!("math", "final_debit_partition", g_final_debit_partition, ["InvalidDecimals"]),
        e!("math", "displayed_subatom_impairment_bound_quote_e6", g_displayed_subatom, ["InvalidDecimals"]),
        e!("math", "identity_price_bounds_by_address_equality", g_identity_price_bounds, ["DefaultValueRejected", "IdentityAddressMismatch", "InvalidDecimals"]),
        e!("math", "funded_net_and_capped", g_funded_net_and_capped, ["OutOfEnvelope"]),
        e!("math", "secure_reference_step", g_secure_reference_step, []),
        e!("math", "secure_fill", g_secure_fill, []),
        e!("math", "checked_secure_fill", g_checked_secure_fill, ["InvalidNarrowing"]),
        e!("math", "secure_breaker_allows_open", g_secure_breaker, []),
        e!("funding", "clamp_funding_premium_q32", g_clamp_premium, []),
        e!("funding", "div_i128_trunc_toward_zero", g_div_trunc, ["Overflow"]),
        e!("funding", "funding_rate_q64_64_from_premium_q32", g_rate_from_premium, []),
        e!("funding", "funding_index_step_q64_64", g_funding_index_step, ["Overflow"]),
        e!("funding", "funding_pnl_for_signed_size_values", g_funding_pnl, ["Overflow"]),
        e!("funding", "div_i128_floor", g_div_floor, ["Overflow"]),
        e!("funding", "price_pnl_for_quote_notional", g_price_pnl, ["InvalidInput", "Overflow"]),
        e!("margin", "initial_margin_requirement", g_initial_margin_requirement, ["Overflow"]),
        e!("margin", "margin_requirement_ceil", g_margin_requirement_ceil, ["Overflow"]),
        e!("margin", "validate_requested_initial_margin", g_validate_requested, ["InitialMarginOutOfRange"]),
        e!("margin", "margin_pair_admissible", g_margin_pair_admissible, []),
        e!("margin", "is_margin_pair_admissible", g_is_margin_pair_admissible, []),
        e!("solvency", "LedgerView.free_user_atoms_total", g_free_user_atoms_total, ["InvalidAccountData", "ArithmeticOverflow"]),
        e!("discovery", "live_point_cap", g_live_point_cap, []),
        e!("discovery", "live_point_market_cap", g_live_point_market_cap, []),
        e!("discovery", "sampled_caps", g_sampled_caps, []),
        e!("discovery", "secure_caps", g_secure_caps, []),
        e!("discovery", "point_caps", g_point_caps, []),
        e!("discovery", "sampled_floor_usdc", g_sampled_floor_usdc, ["InvalidInput"]),
        e!("discovery", "span", g_span, ["InvalidInput"]),
        e!("discovery", "meet", g_meet, []),
        e!("discovery", "overlap", g_overlap, ["InvalidInput"]),
        e!("discovery", "depth_multiple_bps", g_depth_multiple_bps, []),
        e!("discovery", "depth_budget", g_depth_budget, ["InvalidInput"]),
        e!("discovery", "floor_cap", g_floor_cap, ["InvalidInput", "Overflow"]),
        e!("discovery", "closeout_notional_cap", g_closeout_notional_cap, ["InvalidConfig", "Overflow"]),
        e!("discovery", "validate_live_notional", g_validate_live_notional, ["InvalidConfig", "Overflow", "BoundsExceeded"]),
    ]
}
