// Copyright (c) 2026 QuantuLabs. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Lean Colada Engine Contributors
//
// Test vectors for the shared models of Rust `core` that take closures or trait instances
// (`Option`, `Result`, `bool::then_some`, comparisons, iterators, `Into` as a closure, and the
// write-back through `Option<&mut T>` and `Result<&mut T, E>`): elements are `u64`, and the
// closures are the fixed functions below, written the same way in `tests/rustcore/CompareAdt.lean`.
// Each function is called on edge inputs (0, small values, 2^32, the three largest values, every
// constructor, every combination over small alphabets) and, unless its inputs are finite and all
// listed, on 200 inputs of the linear congruential generator of `gen.rs` with another seed.
// Standard library only.
// The committed file was produced by rustc 1.98.0 (88d9e12ae 2026-08-18), host
// aarch64-apple-darwin, with the commands below, and these commands reproduce it byte for byte
// (its digest is in scripts/expected/vectors.sha256, which scripts/check.sh checks):
//
//   rustc --version | grep -q '^rustc 1\.98\.0 (88d9e12ae ' || echo 'not rustc 1.98.0 (88d9e12ae)'
//   rustc --edition 2021 -O -C overflow-checks=on tests/rustcore/gen_adt.rs \
//     -o .lake/rustcore-gen-adt
//   .lake/rustcore-gen-adt > tests/rustcore/vectors_adt.tsv
//   shasum -a 256 -c scripts/expected/vectors.sha256
//
// A key's line count is the count of its scenario, not of each function it calls: of the 218
// `option.question` lines, the one `none` line reaches `from_residual`. The flag `exhausted` of
// `range_inclusive.contains` is read from the `{:?}` text of the range.
//
// One line per call: `function<TAB>input<TAB>...<TAB>ok <result>`, the result printed with
// `{:?}`. Inputs: a number; `none` or a number for an `Option<u64>`; `ok:n` or `err:n` for a
// `Result<u64, u64>`; `-` (empty) or `a,b,c` for a slice, an array or a tuple; `true`, `false`;
// `Less`, `Equal`, `Greater`. Regenerating the file is optional: the comparison reads the
// committed vectors.

use std::cmp::Ordering;

fn half_unless3(x: u64) -> Option<u64> {
    if x % 3 == 0 { None } else { Some(x / 2) }
}
fn even(x: u64) -> bool {
    x % 2 == 0
}
fn third(x: u64) -> u64 {
    x / 3
}
fn res_half(x: u64) -> Result<u64, u64> {
    if x % 3 == 0 { Err(x) } else { Ok(x / 2) }
}

fn opt_in(o: Option<u64>) -> String {
    match o {
        Some(v) => v.to_string(),
        None => "none".to_string(),
    }
}
fn res_in(r: Result<u64, u64>) -> String {
    match r {
        Ok(v) => format!("ok:{}", v),
        Err(e) => format!("err:{}", e),
    }
}
fn list_in(l: &[u64]) -> String {
    if l.is_empty() {
        "-".to_string()
    } else {
        l.iter().map(|v| v.to_string()).collect::<Vec<_>>().join(",")
    }
}
fn ord_in(o: Ordering) -> String {
    format!("{:?}", o)
}

// every list of length at most `n` over the alphabet `a`
fn lists(a: &[u64], n: usize) -> Vec<Vec<u64>> {
    let mut out: Vec<Vec<u64>> = vec![vec![]];
    let mut last: Vec<Vec<u64>> = vec![vec![]];
    for _ in 0..n {
        let mut next = Vec::new();
        for l in &last {
            for &x in a {
                let mut m = l.clone();
                m.push(x);
                next.push(m);
            }
        }
        out.extend(next.iter().cloned());
        last = next;
    }
    out
}

fn arr3(l: &[u64]) -> [u64; 3] {
    [l[0], l[1], l[2]]
}

// the linear congruential generator of `gen.rs` with another seed; outputs are taken from the high
// half of the state, whose low bits do not alternate
struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        (self.next() >> 32) % n
    }
    // a value whose number of bits is itself drawn at random
    fn val(&mut self) -> u64 {
        let v = ((self.next() >> 32) << 32) | (self.next() >> 32);
        let keep = (self.next() >> 58) as u32 + 1;
        if keep >= 64 { v } else { v & ((1u64 << keep) - 1) }
    }
    fn vals(&mut self, n: usize) -> Vec<u64> {
        (0..n).map(|_| self.val()).collect()
    }
    // `x` itself, `x` with one element replaced, or another list of the same length
    fn near(&mut self, x: &[u64]) -> Vec<u64> {
        let mut y = x.to_vec();
        match self.below(3) {
            0 => {}
            1 if !y.is_empty() => {
                let i = self.below(y.len() as u64) as usize;
                y[i] = self.val();
            }
            _ => y = self.vals(x.len()),
        }
        y
    }
    fn opt(&mut self) -> Option<u64> {
        if self.below(8) == 0 { None } else { Some(self.val()) }
    }
    fn res(&mut self) -> Result<u64, u64> {
        if self.below(2) == 0 { Ok(self.val()) } else { Err(self.val()) }
    }
}

// pseudo-random inputs per function, besides the edge inputs
const RANDOM: usize = 200;

fn main() {
    let mut out = String::new();
    let mut line = |f: &str, args: &[String], r: String| {
        out.push_str(f);
        for a in args {
            out.push('\t');
            out.push_str(a);
        }
        out.push_str("\tok ");
        out.push_str(&r);
        out.push('\n');
    };

    let vals: Vec<u64> = vec![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 1 << 32, u64::MAX - 2,
                              u64::MAX - 1, u64::MAX];
    let few: Vec<u64> = vec![0, 1, 2, 3, 6, 7, u64::MAX - 1, u64::MAX];
    let mut opts: Vec<Option<u64>> = vec![None];
    opts.extend(vals.iter().map(|&v| Some(v)));
    let mut few_opts: Vec<Option<u64>> = vec![None];
    few_opts.extend(few.iter().map(|&v| Some(v)));
    let mut ress: Vec<Result<u64, u64>> = Vec::new();
    for &v in &vals {
        ress.push(Ok(v));
        ress.push(Err(v));
    }
    let mut few_ress: Vec<Result<u64, u64>> = Vec::new();
    for &v in &few {
        few_ress.push(Ok(v));
        few_ress.push(Err(v));
    }
    let mut g = Lcg(0x5EED_C01A_DA00_0002);
    opts.extend(g.vals(RANDOM).into_iter().map(Some));
    ress.extend((0..RANDOM).map(|_| g.res()));

    // ---- Option
    for &o in &opts {
        let a = [opt_in(o)];
        line("option.and_then", &a, format!("{:?}", o.and_then(half_unless3)));
        line("option.filter", &a, format!("{:?}", o.filter(|x| even(*x))));
        line("option.is_none_or", &a, format!("{:?}", o.is_none_or(even)));
        line("option.ok_or_else", &a, format!("{:?}", o.ok_or_else(|| 9u64)));
        line("option.or_else", &a, format!("{:?}", o.or_else(|| Some(42))));
        line("option.copied", &a, format!("{:?}", o.as_ref().copied()));
        line("option.clone", &a, format!("{:?}", o.clone()));
        let mut m = o;
        if let Some(r) = m.as_mut() {
            *r = 7;
        }
        line("option.as_mut.write7", &a, format!("{:?}", m));
        let q = |o: Option<u64>| -> Option<u64> {
            let v = o?;
            Some(v / 2)
        };
        line("option.question", &a, format!("{:?}", q(o)));
        let mut w = o;
        let r = w.as_mut().ok_or(9u64);
        let fwd = format!("{:?}", r);
        if let Ok(m) = r {
            *m = 7;
        }
        line("option.as_mut.ok_or.write7", &a, format!("({}, {:?})", fwd, w));
        for d in [0u64, 7] {
            line("option.map_or", &[opt_in(o), d.to_string()], format!("{:?}", o.map_or(d, third)));
        }
    }
    for &a in &few_opts {
        for &b in &few_opts {
            line("option.eq", &[opt_in(a), opt_in(b)], format!("{:?}", a == b));
        }
    }
    for _ in 0..RANDOM {
        let a = g.opt();
        let b = match g.below(3) {
            0 => a,
            1 => g.opt(),
            _ => a.map(|_| g.val()),
        };
        line("option.eq", &[opt_in(a), opt_in(b)], format!("{:?}", a == b));
    }
    let mut ors: Vec<Option<Result<u64, u64>>> = vec![None];
    ors.extend(ress.iter().map(|&r| Some(r)));
    for &o in &ors {
        let a = match o {
            None => "none".to_string(),
            Some(r) => res_in(r),
        };
        line("option.transpose", &[a], format!("{:?}", o.transpose()));
    }
    for b in [false, true] {
        for &v in &few {
            line("bool.then_some", &[b.to_string(), v.to_string()],
                 format!("{:?}", b.then_some(v)));
        }
    }
    for _ in 0..RANDOM {
        let (b, v) = (g.below(2) == 1, g.val());
        line("bool.then_some", &[b.to_string(), v.to_string()], format!("{:?}", b.then_some(v)));
    }

    // ---- Result
    for &r in &ress {
        let a = [res_in(r)];
        line("result.and_then", &a, format!("{:?}", r.and_then(res_half)));
        line("result.is_err", &a, format!("{:?}", r.is_err()));
        line("result.is_ok_and", &a, format!("{:?}", r.is_ok_and(even)));
        line("result.ok", &a, format!("{:?}", r.ok()));
        line("result.unwrap_or_else", &a, format!("{:?}", r.unwrap_or_else(|e| e / 2)));
        for d in [0u64, 7] {
            line("result.map_or", &[res_in(r), d.to_string()], format!("{:?}", r.map_or(d, third)));
        }
        let mut x = 0u64;
        let had = r.is_ok();
        let rm: Result<&mut u64, u64> = match r {
            Ok(v) => {
                x = v;
                Ok(&mut x)
            }
            Err(e) => Err(e),
        };
        let res: Result<(), u64> = (|| {
            let m = rm?;
            *m = 7;
            Ok(())
        })();
        let back = if had { x.to_string() } else { "-".to_string() };
        line("result.as_mut.question.write7", &a, format!("({:?}, {})", res, back));
    }
    for &a in &few_ress {
        for &b in &few_ress {
            line("result.or", &[res_in(a), res_in(b)], format!("{:?}", a.or(b)));
        }
    }
    for _ in 0..RANDOM {
        let (a, b) = (g.res(), g.res());
        line("result.or", &[res_in(a), res_in(b)], format!("{:?}", a.or(b)));
    }

    // ---- comparisons
    let ords = [Ordering::Less, Ordering::Equal, Ordering::Greater];
    for &a in &ords {
        for &b in &ords {
            line("ordering.eq", &[ord_in(a), ord_in(b)], format!("{:?}", a == b));
        }
    }
    let l2: Vec<Vec<u64>> = lists(&[1, 2, 3], 2).into_iter().filter(|l| l.len() == 2).collect();
    for a in &l2 {
        for b in &l2 {
            let (x, y) = ((a[0], a[1]), (b[0], b[1]));
            line("pair.eq", &[list_in(a), list_in(b)], format!("{:?}", x == y));
            line("pair.ne", &[list_in(a), list_in(b)], format!("{:?}", x != y));
        }
    }
    for _ in 0..RANDOM {
        let a = g.vals(2);
        let b = g.near(&a);
        let (x, y) = ((a[0], a[1]), (b[0], b[1]));
        line("pair.eq", &[list_in(&a), list_in(&b)], format!("{:?}", x == y));
        line("pair.ne", &[list_in(&a), list_in(&b)], format!("{:?}", x != y));
    }
    let l3: Vec<Vec<u64>> = lists(&[1, 2], 3).into_iter().filter(|l| l.len() == 3).collect();
    for a in &l3 {
        for b in &l3 {
            let (x, y) = ((a[0], a[1], a[2]), (b[0], b[1], b[2]));
            line("triple.ne", &[list_in(a), list_in(b)], format!("{:?}", x != y));
        }
    }
    for _ in 0..RANDOM {
        let a = g.vals(3);
        let b = g.near(&a);
        let (x, y) = ((a[0], a[1], a[2]), (b[0], b[1], b[2]));
        line("triple.ne", &[list_in(&a), list_in(&b)], format!("{:?}", x != y));
    }
    let l4: Vec<Vec<u64>> = lists(&[1, 2], 4).into_iter().filter(|l| l.len() == 4).collect();
    for a in &l4 {
        for b in &l4 {
            let (x, y) = ((a[0], a[1], a[2], a[3]), (b[0], b[1], b[2], b[3]));
            line("quad.cmp", &[list_in(a), list_in(b)], format!("{:?}", x.cmp(&y)));
        }
    }
    for _ in 0..RANDOM {
        let a = g.vals(4);
        let b = g.near(&a);
        let (x, y) = ((a[0], a[1], a[2], a[3]), (b[0], b[1], b[2], b[3]));
        line("quad.cmp", &[list_in(&a), list_in(&b)], format!("{:?}", x.cmp(&y)));
    }
    let a3: Vec<Vec<u64>> = lists(&[1, 2, 3], 3).into_iter().filter(|l| l.len() == 3).collect();
    for a in &a3 {
        for b in &a3 {
            line("array3.cmp", &[list_in(a), list_in(b)], format!("{:?}", arr3(a).cmp(&arr3(b))));
        }
    }
    for _ in 0..RANDOM {
        let a = g.vals(3);
        let b = g.near(&a);
        line("array3.cmp", &[list_in(&a), list_in(&b)], format!("{:?}", arr3(&a).cmp(&arr3(&b))));
    }
    let s12: Vec<Vec<u64>> = lists(&[1, 2], 4);
    let a12: Vec<Vec<u64>> = lists(&[1, 2], 3).into_iter().filter(|l| l.len() == 3).collect();
    for s in &s12 {
        for a in &a12 {
            let (sl, ar) = (&s[..], arr3(a));
            let args = [list_in(s), list_in(a)];
            line("slice.eq.array3", &args, format!("{:?}", *sl == ar));
            line("slice.ne.array3", &args, format!("{:?}", *sl != ar));
            line("ref_slice.eq.array3", &args, format!("{:?}", sl == ar));
        }
    }
    for _ in 0..RANDOM {
        let a = g.vals(3);
        let s = if g.below(3) == 0 {
            let n = g.below(6) as usize;
            g.vals(n)
        } else {
            g.near(&a)
        };
        let (sl, ar) = (&s[..], arr3(&a));
        let args = [list_in(&s), list_in(&a)];
        line("slice.eq.array3", &args, format!("{:?}", *sl == ar));
        line("slice.ne.array3", &args, format!("{:?}", *sl != ar));
        line("ref_slice.eq.array3", &args, format!("{:?}", sl == ar));
    }
    line("pair.default", &[], format!("{:?}", <(u64, u64)>::default()));

    // ---- ranges and iterators
    let ends: Vec<u64> = vec![0, 1, 2, 5, u64::MAX];
    let items: Vec<u64> = vec![0, 1, 2, 3, 5, 6, u64::MAX - 1, u64::MAX];
    for &s in &ends {
        for &e in &ends {
            let mut rs = vec![s..=e];
            if s <= e && e - s <= 8 {
                let mut ex = s..=e;
                for _ in ex.by_ref() {}
                rs.push(ex);
            }
            for r in &rs {
                let exhausted = format!("{:?}", r).contains("exhausted");
                for &x in &items {
                    line("range_inclusive.contains",
                         &[r.start().to_string(), r.end().to_string(), exhausted.to_string(),
                           x.to_string()],
                         format!("{:?}", r.contains(&x)));
                }
            }
        }
    }
    for _ in 0..RANDOM {
        let s = g.val();
        let e = if g.below(2) == 0 { g.val() } else { s.saturating_add(g.below(9)) };
        let mut r = s..=e;
        if s <= e && e - s <= 8 && g.below(2) == 0 {
            for _ in r.by_ref() {}
        }
        let x = match g.below(3) {
            0 => g.val(),
            1 => s.saturating_add(g.below(10)),
            _ => e.saturating_sub(g.below(10)),
        };
        let exhausted = format!("{:?}", r).contains("exhausted");
        line("range_inclusive.contains",
             &[r.start().to_string(), r.end().to_string(), exhausted.to_string(), x.to_string()],
             format!("{:?}", r.contains(&x)));
    }
    for l in &lists(&[1, 2, 3, 4], 4) {
        let a = [list_in(l)];
        line("slice_iter.all", &a, format!("{:?}", l.iter().all(|x| even(*x))));
        line("slice_iter.any", &a, format!("{:?}", l.iter().any(|x| even(*x))));
        line("slice_iter.rposition", &a, format!("{:?}", l.iter().rposition(|x| even(*x))));
    }
    for _ in 0..RANDOM {
        let n = g.below(9) as usize;
        let l = g.vals(n);
        let a = [list_in(&l)];
        line("slice_iter.all", &a, format!("{:?}", l.iter().all(|x| even(*x))));
        line("slice_iter.any", &a, format!("{:?}", l.iter().any(|x| even(*x))));
        line("slice_iter.rposition", &a, format!("{:?}", l.iter().rposition(|x| even(*x))));
    }
    for l in lists(&[1, 2, 3, 4], 3).iter().filter(|l| l.len() == 3) {
        let a = [list_in(l)];
        line("array3.into_iter.all", &a, format!("{:?}", arr3(l).into_iter().all(even)));
        line("array3.into_iter.any", &a, format!("{:?}", arr3(l).into_iter().any(even)));
        let mut it = arr3(l).into_iter();
        let x = it.next();
        line("array3.into_iter.next", &a, format!("({:?}, {:?})", x, it.as_slice()));
    }
    for _ in 0..RANDOM {
        let l = g.vals(3);
        let a = [list_in(&l)];
        line("array3.into_iter.all", &a, format!("{:?}", arr3(&l).into_iter().all(even)));
        line("array3.into_iter.any", &a, format!("{:?}", arr3(&l).into_iter().any(even)));
        let mut it = arr3(&l).into_iter();
        let x = it.next();
        line("array3.into_iter.next", &a, format!("({:?}, {:?})", x, it.as_slice()));
    }
    fn call_once<F: FnOnce(u64) -> i128>(f: F, x: u64) -> i128 {
        f(x)
    }
    for &v in &[0u64, 1, 2, 255, 65535, 1 << 32, u64::MAX] {
        line("into.i128.call_once", &[v.to_string()], format!("{:?}", call_once(Into::into, v)));
    }
    for v in g.vals(RANDOM) {
        line("into.i128.call_once", &[v.to_string()], format!("{:?}", call_once(Into::into, v)));
    }

    print!("{}", out);
}
