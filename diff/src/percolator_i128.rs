//! Vectors for every public function and trait method of `I128` and `U128` (`percolator/src/i128.rs`).

use crate::{catch, obj, q, row, val, Entry, Rng, Row};
use colada::{I128, U128};
use core::cmp::Ordering;

fn ord(o: Ordering) -> String {
    q(format!("{o:?}"))
}
fn opt<T: std::fmt::Display>(o: &Option<T>) -> String {
    match o {
        None => "null".into(),
        Some(v) => q(v),
    }
}

/// Pair whose sum / difference / product often lands on the overflow boundary.
fn pair_i(r: &mut Rng) -> (i128, i128) {
    let a = r.edge_i128();
    let b = match r.below(6) {
        0 => i128::MAX.wrapping_sub(a).wrapping_add(r.below(5) as i128 - 2),
        1 => i128::MIN.wrapping_sub(a).wrapping_add(r.below(5) as i128 - 2),
        2 => {
            // product near the boundary
            let ab = a.unsigned_abs().max(1);
            let m = ((i128::MAX as u128 / ab) as i128).wrapping_add(r.below(3) as i128 - 1);
            if r.bool() {
                m
            } else {
                m.wrapping_neg()
            }
        }
        3 => r.pick(&[0, 1, -1, 2, -2]),
        _ => r.edge_i128(),
    };
    (a, b)
}
fn pair_u(r: &mut Rng) -> (u128, u128) {
    let a = r.edge_u128();
    let b = match r.below(6) {
        0 => u128::MAX.wrapping_sub(a).wrapping_add(r.below(5) as u128).wrapping_sub(2),
        1 => a.wrapping_add(r.below(5) as u128).wrapping_sub(2),
        2 => (u128::MAX / a.max(1)).wrapping_add(r.below(3) as u128).wrapping_sub(1),
        3 => r.pick(&[0, 1, 2]),
        _ => r.edge_u128(),
    };
    (a, b)
}

fn tag_i(v: i128) -> &'static str {
    match v {
        0 => "zero",
        i128::MIN => "min",
        i128::MAX => "max",
        x if x < 0 => "neg",
        _ => "pos",
    }
}
fn tag_u(v: u128) -> &'static str {
    match v {
        0 => "zero",
        u128::MAX => "max",
        _ => "mid",
    }
}

macro_rules! i_un {
    ($fname:ident, $body:expr, $enc:expr) => {
        fn $fname(r: &mut Rng) -> Row {
            let a = r.edge_i128();
            let x = I128::new(a);
            let res = catch(|| ($body)(x));
            row(obj(&[("self", q(a))]), val(res, $enc), tag_i(a))
        }
    };
}
macro_rules! i_bin {
    ($fname:ident, $body:expr, $enc:expr) => {
        fn $fname(r: &mut Rng) -> Row {
            let (a, b) = pair_i(r);
            let x = I128::new(a);
            let res = catch(|| ($body)(x, b));
            let t = val(res, $enc);
            let branch = if t.0.contains("null") { "none" } else { "" };
            row(obj(&[("self", q(a)), ("rhs", q(b))]), t, branch)
        }
    };
}
macro_rules! u_un {
    ($fname:ident, $body:expr, $enc:expr) => {
        fn $fname(r: &mut Rng) -> Row {
            let a = r.edge_u128();
            let x = U128::new(a);
            let res = catch(|| ($body)(x));
            row(obj(&[("self", q(a))]), val(res, $enc), tag_u(a))
        }
    };
}
macro_rules! u_bin {
    ($fname:ident, $body:expr, $enc:expr) => {
        fn $fname(r: &mut Rng) -> Row {
            let (a, b) = pair_u(r);
            let x = U128::new(a);
            let res = catch(|| ($body)(x, b));
            let t = val(res, $enc);
            let branch = if t.0.contains("null") { "none" } else { "" };
            row(obj(&[("self", q(a)), ("rhs", q(b))]), t, branch)
        }
    };
}

fn iv(v: &I128) -> String {
    q(v.get())
}
fn uv(v: &U128) -> String {
    q(v.get())
}
fn ivo(v: &Option<I128>) -> String {
    opt(&v.map(|x| x.get()))
}
fn uvo(v: &Option<U128>) -> String {
    opt(&v.map(|x| x.get()))
}
fn bo(v: &bool) -> String {
    v.to_string()
}
fn so(v: &String) -> String {
    crate::jstr(v)
}

// ----- I128 -----
fn i_consts(_r: &mut Rng) -> Row {
    let out = obj(&[("ZERO", q(I128::ZERO.get())), ("MIN", q(I128::MIN.get())), ("MAX", q(I128::MAX.get()))]);
    Row { input: "{}".into(), out: obj(&[("ok", out)]), tag: "ok".into() }
}
fn i_default(_r: &mut Rng) -> Row {
    Row { input: "{}".into(), out: obj(&[("ok", q(I128::default().get()))]), tag: "ok".into() }
}
fn i_new(r: &mut Rng) -> Row {
    let a = r.edge_i128();
    row(obj(&[("val", q(a))]), val(catch(|| I128::new(a)), iv), tag_i(a))
}
fn i_from_i128(r: &mut Rng) -> Row {
    let a = r.edge_i128();
    row(obj(&[("val", q(a))]), val(catch(|| I128::from(a)), iv), tag_i(a))
}
fn i_from_i64(r: &mut Rng) -> Row {
    let a = r.edge_i64();
    row(obj(&[("val", q(a))]), val(catch(|| I128::from(a)), iv), tag_i(a as i128))
}
fn i_set(r: &mut Rng) -> Row {
    let (a, b) = pair_i(r);
    let res = catch(|| {
        let mut x = I128::new(a);
        x.set(b);
        x
    });
    row(obj(&[("self", q(a)), ("val", q(b))]), val(res, iv), tag_i(b))
}
i_un!(i_get, |x: I128| x.get(), |v: &i128| q(v));
i_un!(i_into_i128, |x: I128| i128::from(x), |v: &i128| q(v));
i_un!(i_abs, |x: I128| x.abs(), iv);
i_un!(i_unsigned_abs, |x: I128| x.unsigned_abs(), |v: &u128| q(v));
i_un!(i_is_zero, |x: I128| x.is_zero(), bo);
i_un!(i_is_negative, |x: I128| x.is_negative(), bo);
i_un!(i_is_positive, |x: I128| x.is_positive(), bo);
i_un!(i_neg, |x: I128| -x, iv);
i_un!(i_fmt_debug, |x: I128| format!("{x:?}"), so);
i_un!(i_fmt_display, |x: I128| format!("{x}"), so);
i_bin!(i_checked_add, |x: I128, b| x.checked_add(b), ivo);
i_bin!(i_checked_sub, |x: I128, b| x.checked_sub(b), ivo);
i_bin!(i_checked_mul, |x: I128, b| x.checked_mul(b), ivo);
i_bin!(i_checked_div, |x: I128, b| x.checked_div(b), ivo);
i_bin!(i_saturating_add, |x: I128, b| x.saturating_add(b), iv);
i_bin!(i_saturating_add_i128, |x: I128, b| x.saturating_add_i128(I128::new(b)), iv);
i_bin!(i_saturating_sub, |x: I128, b| x.saturating_sub(b), iv);
i_bin!(i_saturating_sub_i128, |x: I128, b| x.saturating_sub_i128(I128::new(b)), iv);
i_bin!(i_wrapping_add, |x: I128, b| x.wrapping_add(b), iv);
i_bin!(i_add_i128, |x: I128, b: i128| x + b, iv);
i_bin!(i_add_self, |x: I128, b| x + I128::new(b), iv);
i_bin!(i_sub_i128, |x: I128, b: i128| x - b, iv);
i_bin!(i_sub_self, |x: I128, b| x - I128::new(b), iv);
i_bin!(i_mul_i128, |x: I128, b: i128| x * b, iv);
i_bin!(i_add_assign, |mut x: I128, b: i128| { x += b; x }, iv);
i_bin!(i_sub_assign, |mut x: I128, b: i128| { x -= b; x }, iv);
i_bin!(i_eq, |x: I128, b| x == I128::new(b), bo);
i_bin!(i_partial_cmp, |x: I128, b| x.partial_cmp(&I128::new(b)).unwrap(), |o: &Ordering| ord(*o));
i_bin!(i_cmp, |x: I128, b| x.cmp(&I128::new(b)), |o: &Ordering| ord(*o));

// ----- U128 -----
fn u_consts(_r: &mut Rng) -> Row {
    let out = obj(&[("ZERO", q(U128::ZERO.get())), ("MAX", q(U128::MAX.get()))]);
    Row { input: "{}".into(), out: obj(&[("ok", out)]), tag: "ok".into() }
}
fn u_default(_r: &mut Rng) -> Row {
    Row { input: "{}".into(), out: obj(&[("ok", q(U128::default().get()))]), tag: "ok".into() }
}
fn u_new(r: &mut Rng) -> Row {
    let a = r.edge_u128();
    row(obj(&[("val", q(a))]), val(catch(|| U128::new(a)), uv), tag_u(a))
}
fn u_from_u128(r: &mut Rng) -> Row {
    let a = r.edge_u128();
    row(obj(&[("val", q(a))]), val(catch(|| U128::from(a)), uv), tag_u(a))
}
fn u_from_u64(r: &mut Rng) -> Row {
    let a = r.edge_u64();
    row(obj(&[("val", q(a))]), val(catch(|| U128::from(a)), uv), tag_u(a as u128))
}
fn u_set(r: &mut Rng) -> Row {
    let (a, b) = pair_u(r);
    let res = catch(|| {
        let mut x = U128::new(a);
        x.set(b);
        x
    });
    row(obj(&[("self", q(a)), ("val", q(b))]), val(res, uv), tag_u(b))
}
u_un!(u_get, |x: U128| x.get(), |v: &u128| q(v));
u_un!(u_into_u128, |x: U128| u128::from(x), |v: &u128| q(v));
u_un!(u_is_zero, |x: U128| x.is_zero(), bo);
u_un!(u_fmt_debug, |x: U128| format!("{x:?}"), so);
u_un!(u_fmt_display, |x: U128| format!("{x}"), so);
u_bin!(u_checked_add, |x: U128, b| x.checked_add(b), uvo);
u_bin!(u_checked_sub, |x: U128, b| x.checked_sub(b), uvo);
u_bin!(u_checked_mul, |x: U128, b| x.checked_mul(b), uvo);
u_bin!(u_checked_div, |x: U128, b| x.checked_div(b), uvo);
u_bin!(u_saturating_add, |x: U128, b| x.saturating_add(b), uv);
u_bin!(u_saturating_add_u128, |x: U128, b| x.saturating_add_u128(U128::new(b)), uv);
u_bin!(u_saturating_sub, |x: U128, b| x.saturating_sub(b), uv);
u_bin!(u_saturating_sub_u128, |x: U128, b| x.saturating_sub_u128(U128::new(b)), uv);
u_bin!(u_saturating_mul, |x: U128, b| x.saturating_mul(b), uv);
u_bin!(u_wrapping_add, |x: U128, b| x.wrapping_add(b), uv);
u_bin!(u_max, |x: U128, b| x.max(U128::new(b)), uv);
u_bin!(u_min, |x: U128, b| x.min(U128::new(b)), uv);
u_bin!(u_add_u128, |x: U128, b: u128| x + b, uv);
u_bin!(u_add_self, |x: U128, b| x + U128::new(b), uv);
u_bin!(u_sub_u128, |x: U128, b: u128| x - b, uv);
u_bin!(u_sub_self, |x: U128, b| x - U128::new(b), uv);
u_bin!(u_mul_u128, |x: U128, b: u128| x * b, uv);
u_bin!(u_mul_self, |x: U128, b| x * U128::new(b), uv);
u_bin!(u_div_u128, |x: U128, b: u128| x / b, uv);
u_bin!(u_div_self, |x: U128, b| x / U128::new(b), uv);
u_bin!(u_add_assign, |mut x: U128, b: u128| { x += b; x }, uv);
u_bin!(u_sub_assign, |mut x: U128, b: u128| { x -= b; x }, uv);
u_bin!(u_eq, |x: U128, b| x == U128::new(b), bo);
u_bin!(u_partial_cmp, |x: U128, b| x.partial_cmp(&U128::new(b)).unwrap(), |o: &Ordering| ord(*o));
u_bin!(u_cmp, |x: U128, b| x.cmp(&U128::new(b)), |o: &Ordering| ord(*o));

macro_rules! e {
    ($n:expr, $g:ident) => {
        Entry { name: $n, gen: $g, errors: &[] }
    };
}

pub fn entries() -> Vec<Entry> {
    vec![
        e!("I128.consts", i_consts),
        e!("I128.default", i_default),
        e!("I128.new", i_new),
        e!("I128.get", i_get),
        e!("I128.set", i_set),
        e!("I128.checked_add", i_checked_add),
        e!("I128.checked_sub", i_checked_sub),
        e!("I128.checked_mul", i_checked_mul),
        e!("I128.checked_div", i_checked_div),
        e!("I128.saturating_add", i_saturating_add),
        e!("I128.saturating_add_i128", i_saturating_add_i128),
        e!("I128.saturating_sub", i_saturating_sub),
        e!("I128.saturating_sub_i128", i_saturating_sub_i128),
        e!("I128.wrapping_add", i_wrapping_add),
        e!("I128.abs", i_abs),
        e!("I128.unsigned_abs", i_unsigned_abs),
        e!("I128.is_zero", i_is_zero),
        e!("I128.is_negative", i_is_negative),
        e!("I128.is_positive", i_is_positive),
        e!("I128.fmt_debug", i_fmt_debug),
        e!("I128.fmt_display", i_fmt_display),
        e!("I128.from_i128", i_from_i128),
        e!("I128.from_i64", i_from_i64),
        e!("I128.into_i128", i_into_i128),
        e!("I128.eq", i_eq),
        e!("I128.partial_cmp", i_partial_cmp),
        e!("I128.cmp", i_cmp),
        e!("I128.add_i128", i_add_i128),
        e!("I128.add_I128", i_add_self),
        e!("I128.sub_i128", i_sub_i128),
        e!("I128.sub_I128", i_sub_self),
        e!("I128.mul_i128", i_mul_i128),
        e!("I128.neg", i_neg),
        e!("I128.add_assign_i128", i_add_assign),
        e!("I128.sub_assign_i128", i_sub_assign),
        e!("U128.consts", u_consts),
        e!("U128.default", u_default),
        e!("U128.new", u_new),
        e!("U128.get", u_get),
        e!("U128.set", u_set),
        e!("U128.checked_add", u_checked_add),
        e!("U128.checked_sub", u_checked_sub),
        e!("U128.checked_mul", u_checked_mul),
        e!("U128.checked_div", u_checked_div),
        e!("U128.saturating_add", u_saturating_add),
        e!("U128.saturating_add_u128", u_saturating_add_u128),
        e!("U128.saturating_sub", u_saturating_sub),
        e!("U128.saturating_sub_u128", u_saturating_sub_u128),
        e!("U128.saturating_mul", u_saturating_mul),
        e!("U128.wrapping_add", u_wrapping_add),
        e!("U128.max", u_max),
        e!("U128.min", u_min),
        e!("U128.is_zero", u_is_zero),
        e!("U128.fmt_debug", u_fmt_debug),
        e!("U128.fmt_display", u_fmt_display),
        e!("U128.from_u128", u_from_u128),
        e!("U128.from_u64", u_from_u64),
        e!("U128.into_u128", u_into_u128),
        e!("U128.eq", u_eq),
        e!("U128.partial_cmp", u_partial_cmp),
        e!("U128.cmp", u_cmp),
        e!("U128.add_u128", u_add_u128),
        e!("U128.add_U128", u_add_self),
        e!("U128.sub_u128", u_sub_u128),
        e!("U128.sub_U128", u_sub_self),
        e!("U128.mul_u128", u_mul_u128),
        e!("U128.mul_U128", u_mul_self),
        e!("U128.div_u128", u_div_u128),
        e!("U128.div_U128", u_div_self),
        e!("U128.add_assign_u128", u_add_assign),
        e!("U128.sub_assign_u128", u_sub_assign),
    ]
}
