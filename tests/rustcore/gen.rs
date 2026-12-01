// Copyright (c) 2026 QuantuLabs. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Lean Colada Engine Contributors
//
// Test vectors for the shared models of Rust `core` (`Shared/RustCore`): for each modelled
// integer function, the edge inputs (0, ±1, MIN, MAX, MAX - 1, powers of two ±1, the exact
// failure boundaries) and 200 inputs of a fixed linear congruential generator, with the result
// the standard library returns. Standard library only, built with overflow checks on so that an
// overflow panics as in the program's release profile.
// The committed file was produced by rustc 1.98.0 (88d9e12ae 2026-08-18), host
// aarch64-apple-darwin, with the commands below, and these commands reproduce it byte for byte
// (its digest is in scripts/expected/vectors.sha256, which scripts/check.sh checks):
//
//   rustc --version | grep -q '^rustc 1\.98\.0 (88d9e12ae ' || echo 'not rustc 1.98.0 (88d9e12ae)'
//   rustc -O -C overflow-checks=on tests/rustcore/gen.rs -o .lake/rustcore-gen
//   .lake/rustcore-gen > tests/rustcore/vectors.tsv
//   shasum -a 256 -c scripts/expected/vectors.sha256
//
// One line per call: `function<TAB>input<TAB>...<TAB>result`, where the result is `ok v` (a
// value, `true` or `false` included), `some v`, `none`, `err` (`Err` of a conversion) or
// `panic`. Regenerating the file is optional: the comparison reads the committed vectors.
// The models that take closures or instances have their vectors in `gen_adt.rs`.
//
// The sign of a random signed input is the low bit of the generator's next value, which
// alternates; a sample takes four values, so the 200 random inputs of `unsigned_abs`,
// `saturating_abs`, `signum`, `i128::checked_neg`, `i128::checked_shl` and the conversions from
// `i128` are all negative. The nonnegative inputs of these functions are the edge inputs.

use std::convert::TryFrom;
use std::panic;

struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    // a value of `bits` bits whose magnitude is itself drawn at random
    fn wide(&mut self, bits: u32) -> u128 {
        let v = ((self.next() as u128) << 64) | self.next() as u128;
        let keep = (self.next() % bits as u64) as u32 + 1;
        if keep >= 128 { v } else { v & ((1u128 << keep) - 1) }
    }
}

const N_RANDOM: usize = 200;

fn edges_u(bits: u32) -> Vec<u128> {
    let max: u128 = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
    let mut v = vec![0, 1, 2, max, max - 1];
    for k in 1..bits {
        let p = 1u128 << k;
        v.push(p - 1);
        v.push(p);
        v.push(p + 1);
    }
    v.sort();
    v.dedup();
    v
}

fn edges_i(bits: u32) -> Vec<i128> {
    let max: i128 = if bits == 128 { i128::MAX } else { (1i128 << (bits - 1)) - 1 };
    let min: i128 = if bits == 128 { i128::MIN } else { -(1i128 << (bits - 1)) };
    let mut v = vec![0, 1, -1, 2, -2, max, max - 1, min, min + 1];
    for k in 1..(bits - 1) {
        let p = 1i128 << k;
        for d in [-1i128, 0, 1] {
            v.push(p + d);
            v.push(-(p + d));
        }
    }
    v.sort();
    v.dedup();
    v
}

// a few edges for the binary functions (their square is printed)
fn few_u(bits: u32) -> Vec<u128> {
    let max: u128 = if bits == 128 { u128::MAX } else { (1u128 << bits) - 1 };
    let h = 1u128 << (bits / 2);
    vec![0, 1, 2, 3, h - 1, h, h + 1, max / 2, max - 1, max]
}

fn few_i(bits: u32) -> Vec<i128> {
    let max: i128 = if bits == 128 { i128::MAX } else { (1i128 << (bits - 1)) - 1 };
    let min: i128 = if bits == 128 { i128::MIN } else { -(1i128 << (bits - 1)) };
    vec![0, 1, -1, 2, -2, 3, -3, max, max - 1, min, min + 1]
}

fn rnd_u(g: &mut Lcg, bits: u32) -> u128 {
    g.wide(bits)
}

fn rnd_i(g: &mut Lcg, bits: u32) -> i128 {
    let m = g.wide(bits - 1) as i128;
    if g.next() & 1 == 0 { m } else { -m - 1 }
}

fn opt<T: std::fmt::Display>(o: Option<T>) -> String {
    match o {
        Some(v) => format!("some {}", v),
        None => "none".to_string(),
    }
}

fn res<T: std::fmt::Display, E>(r: Result<T, E>) -> String {
    match r {
        Ok(v) => format!("ok {}", v),
        Err(_) => "err".to_string(),
    }
}

fn caught<F: FnOnce() -> String + panic::UnwindSafe>(f: F) -> String {
    match panic::catch_unwind(f) {
        Ok(s) => s,
        Err(_) => "panic".to_string(),
    }
}

fn main() {
    panic::set_hook(Box::new(|_| {}));
    let mut g = Lcg(0x5EED_C01A_DA00_0001);
    let mut out = String::new();
    let mut line = |f: &str, args: &[String], r: String| {
        out.push_str(f);
        for a in args {
            out.push('\t');
            out.push_str(a);
        }
        out.push('\t');
        out.push_str(&r);
        out.push('\n');
    };

    // ---- unary functions on signed inputs
    for &(bits, name) in &[(64u32, "i64"), (128, "i128"), (32, "i32"), (16, "i16")] {
        let mut xs = edges_i(bits);
        for _ in 0..N_RANDOM {
            xs.push(rnd_i(&mut g, bits));
        }
        for &x in &xs {
            let a = vec![x.to_string()];
            match name {
                "i64" => {
                    let x = x as i64;
                    line("i64.unsigned_abs", &a, format!("ok {}", x.unsigned_abs()));
                    line("i64.saturating_abs", &a, format!("ok {}", x.saturating_abs()));
                    line("i64.signum", &a, format!("ok {}", x.signum()));
                    line("u32.try_from.i64", &a, res(u32::try_from(x)));
                }
                "i128" => {
                    line("i128.unsigned_abs", &a, format!("ok {}", x.unsigned_abs()));
                    line("i128.checked_neg", &a, opt(x.checked_neg()));
                    line("i16.try_from.i128", &a, res(i16::try_from(x)));
                    line("i64.try_from.i128", &a, res(i64::try_from(x)));
                    line("u128.try_from.i128", &a, res(u128::try_from(x)));
                    line("u64.try_from.i128", &a, res(u64::try_from(x)));
                }
                "i32" => {
                    let x = x as i32;
                    line("i32.unsigned_abs", &a, format!("ok {}", x.unsigned_abs()));
                }
                _ => {}
            }
        }
    }

    // ---- unary functions on unsigned inputs
    for &(bits, name) in &[(64u32, "u64"), (128, "u128"), (16, "u16"), (8, "u8")] {
        let mut xs = edges_u(bits);
        for _ in 0..N_RANDOM {
            xs.push(rnd_u(&mut g, bits));
        }
        if bits == 8 {
            xs = (0u128..256).collect();
        }
        for &x in &xs {
            let a = vec![x.to_string()];
            match name {
                "u64" => {
                    let x = x as u64;
                    line("u64.count_ones", &a, format!("ok {}", x.count_ones()));
                    line("i128.from.u64", &a, format!("ok {}", i128::from(x)));
                    line("i64.try_from.u64", &a, res(i64::try_from(x)));
                    line("u16.try_from.u64", &a, res(u16::try_from(x)));
                }
                "u128" => {
                    line("i64.try_from.u128", &a, res(i64::try_from(x)));
                    line("u16.try_from.u128", &a, res(u16::try_from(x)));
                    line("u64.try_from.u128", &a, res(u64::try_from(x)));
                }
                "u16" => {
                    let x = x as u16;
                    line("i64.from.u16", &a, format!("ok {}", i64::from(x)));
                }
                "u8" => {
                    let x = x as u8;
                    line("u8.is_ascii_digit", &a, format!("ok {}", x.is_ascii_digit()));
                    line("u8.is_ascii_uppercase", &a, format!("ok {}", x.is_ascii_uppercase()));
                }
                _ => {}
            }
        }
    }

    // ---- binary functions on unsigned inputs
    for &bits in &[64u32, 128, 16] {
        let mut ps: Vec<(u128, u128)> = Vec::new();
        for &x in &few_u(bits) {
            for &y in &few_u(bits) {
                ps.push((x, y));
            }
        }
        for _ in 0..N_RANDOM {
            ps.push((rnd_u(&mut g, bits), rnd_u(&mut g, bits)));
        }
        for &(x, y) in &ps {
            let a = vec![x.to_string(), y.to_string()];
            match bits {
                64 => {
                    let (x, y) = (x as u64, y as u64);
                    line("u64.abs_diff", &a, format!("ok {}", x.abs_diff(y)));
                }
                128 => {
                    line("u128.abs_diff", &a, format!("ok {}", x.abs_diff(y)));
                    line("u128.saturating_mul", &a, format!("ok {}", x.saturating_mul(y)));
                }
                _ => {
                    let (x, y) = (x as u16, y as u16);
                    line("u16.saturating_mul", &a, format!("ok {}", x.saturating_mul(y)));
                }
            }
        }
    }

    // ---- binary functions on i128
    let mut ps: Vec<(i128, i128)> = Vec::new();
    for &x in &few_i(128) {
        for &y in &few_i(128) {
            ps.push((x, y));
        }
    }
    for _ in 0..N_RANDOM {
        let x = rnd_i(&mut g, 128);
        let y = if g.next() % 4 == 0 { rnd_i(&mut g, 8) } else { rnd_i(&mut g, 128) };
        ps.push((x, y));
    }
    for &(x, y) in &ps {
        let a = vec![x.to_string(), y.to_string()];
        line("i128.abs_diff", &a, format!("ok {}", x.abs_diff(y)));
        line("i128.checked_div_euclid", &a, opt(x.checked_div_euclid(y)));
        line("i128.checked_rem_euclid", &a, opt(x.checked_rem_euclid(y)));
    }

    // ---- shifts: value and shift amount (u32)
    let shifts: Vec<u32> = vec![0, 1, 2, 31, 32, 33, 62, 63, 64, 65, 126, 127, 128, 129, 200,
                                u32::MAX - 1, u32::MAX];
    for &(bits, name) in &[(64u32, "u64"), (128, "u128"), (128, "i128")] {
        let mut ps: Vec<(i128, u128, u32)> = Vec::new();
        let vals_u = few_u(bits);
        let vals_i = few_i(bits);
        for &s in &shifts {
            if name == "i128" {
                for &x in &vals_i { ps.push((x, 0, s)); }
            } else {
                for &x in &vals_u { ps.push((0, x, s)); }
            }
        }
        for _ in 0..N_RANDOM {
            let s = if g.next() % 8 == 0 { g.next() as u32 } else { (g.next() % 160) as u32 };
            if name == "i128" {
                ps.push((rnd_i(&mut g, 128), 0, s));
            } else {
                ps.push((0, rnd_u(&mut g, bits), s));
            }
        }
        for &(xi, xu, s) in &ps {
            match name {
                "u64" => {
                    let x = xu as u64;
                    line("u64.checked_shl", &[x.to_string(), s.to_string()], opt(x.checked_shl(s)));
                }
                "u128" => {
                    line("u128.checked_shl", &[xu.to_string(), s.to_string()],
                         opt(xu.checked_shl(s)));
                }
                _ => {
                    line("i128.checked_shl", &[xi.to_string(), s.to_string()],
                         opt(xi.checked_shl(s)));
                }
            }
        }
    }

    // ---- powers: base and exponent (u32), exponents kept below 200
    let exps: Vec<u32> = vec![0, 1, 2, 3, 31, 32, 63, 64, 65, 127, 128, 129, 199];
    let bases_u64: Vec<u64> = vec![0, 1, 2, 3, 10, 255, 256, 65535, 4294967295, 4294967296,
                                   u64::MAX - 1, u64::MAX];
    let mut pp: Vec<(u128, u32)> = Vec::new();
    for &b in &bases_u64 {
        for &e in &exps {
            pp.push((b as u128, e));
        }
    }
    for _ in 0..N_RANDOM {
        let b = if g.next() % 2 == 0 { (g.next() % 20) as u128 } else { rnd_u(&mut g, 64) };
        pp.push((b, (g.next() % 200) as u32));
    }
    for &(b, e) in &pp {
        let b64 = b as u64;
        line("u64.checked_pow", &[b64.to_string(), e.to_string()], opt(b64.checked_pow(e)));
    }
    let mut pq: Vec<(u128, u32)> = Vec::new();
    for &b in &few_u(128) {
        for &e in &exps {
            pq.push((b, e));
        }
    }
    for _ in 0..N_RANDOM {
        let b = if g.next() % 2 == 0 { (g.next() % 20) as u128 } else { rnd_u(&mut g, 128) };
        pq.push((b, (g.next() % 200) as u32));
    }
    for &(b, e) in &pq {
        line("u128.pow", &[b.to_string(), e.to_string()],
             caught(move || format!("ok {}", b.pow(e))));
    }

    print!("{}", out);
}
