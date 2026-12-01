// Copyright (c) 2026 QuantuLabs. All rights reserved.
// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Lean Colada Engine Contributors
//
// Test vectors for the shared models of iteration over mutable borrows
// (`Shared/RustCore/IterMut.lean`): `iter_mut().enumerate()` driven by `next`, each yielded
// element written through its mutable borrow, and `IterMut::all`. Elements are `u64`; the value
// written and the predicate are the fixed functions below, written the same way in
// `tests/rustcore/CompareIterMut.lean`. Inputs: every slice over a small alphabet up to length 3,
// edge values, and 200 slices of the linear congruential generator of `gen.rs` with another seed.
// Standard library only.
// The committed file was produced by rustc 1.98.0 (88d9e12ae 2026-08-18), host
// aarch64-apple-darwin, with the commands below, and these commands reproduce it byte for byte
// (its digest is in scripts/expected/vectors.sha256, which scripts/check.sh checks):
//
//   rustc --version | grep -q '^rustc 1\.98\.0 (88d9e12ae ' || echo 'not rustc 1.98.0 (88d9e12ae)'
//   rustc --edition 2021 -O -C overflow-checks=on tests/rustcore/gen_itermut.rs \
//     -o .lake/rustcore-gen-itermut
//   .lake/rustcore-gen-itermut > tests/rustcore/vectors_itermut.tsv
//   shasum -a 256 -c scripts/expected/vectors.sha256
//
// One line per call: `function<TAB>slice<TAB>k<TAB>ok <result>`, the slice as `-` (empty) or
// `a,b,c`, the result printed with `{:?}`:
// - `enumerate_next`: `k` calls of `next` on `v.iter_mut().enumerate()`; each `Some((i, x))`
//   writes `step(i, *x)` through `x`; the result is the slice afterwards and the indices yielded
//   (`u64::MAX` for a `None`);
// - `all_even`: `k` calls of `next` on `v.iter_mut()`, then `all(|x| *x % 2 == 0)`; the result
//   is the answer, the number of elements left (`len()`), and the slice afterwards.

// the value written at index `i` over `x`
fn step(i: usize, x: u64) -> u64 {
    x.wrapping_add(7 * (i as u64) + 1)
}

fn list_in(l: &[u64]) -> String {
    if l.is_empty() {
        "-".to_string()
    } else {
        l.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
    }
}

fn enumerate_next(s: &[u64], k: usize) {
    let mut v = s.to_vec();
    let mut idx: Vec<u64> = Vec::new();
    {
        let mut it = v.iter_mut().enumerate();
        for _ in 0..k {
            match it.next() {
                Some((i, x)) => {
                    *x = step(i, *x);
                    idx.push(i as u64);
                }
                None => idx.push(u64::MAX),
            }
        }
    }
    println!("enumerate_next\t{}\t{}\tok ({:?}, {:?})", list_in(s), k, v, idx);
}

fn all_even(s: &[u64], k: usize) {
    let mut v = s.to_vec();
    let (b, rest) = {
        let mut it = v.iter_mut();
        for _ in 0..k {
            it.next();
        }
        let b = it.all(|x| *x % 2 == 0);
        (b, it.len())
    };
    println!("all_even\t{}\t{}\tok ({:?}, {:?}, {:?})", list_in(s), k, b, rest, v);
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
}

fn run(s: &[u64]) {
    for k in 0..=s.len() + 2 {
        enumerate_next(s, k);
        all_even(s, k);
    }
}

fn main() {
    let alphabet = [0u64, 1, 2, u64::MAX];
    let mut small: Vec<Vec<u64>> = vec![vec![]];
    let mut last: Vec<Vec<u64>> = vec![vec![]];
    for _ in 0..3 {
        let mut next: Vec<Vec<u64>> = Vec::new();
        for l in &last {
            for a in alphabet {
                let mut m = l.clone();
                m.push(a);
                next.push(m);
            }
        }
        small.extend(next.iter().cloned());
        last = next;
    }
    for s in &small {
        run(s);
    }
    run(&[u64::MAX - 1, u64::MAX - 2, 1 << 32, 4, 6, 8, 9]);
    let mut g = Lcg(0x5eed_1e7a_2026_0001);
    for _ in 0..200 {
        let n = g.below(12) as usize;
        let s: Vec<u64> = (0..n)
            .map(|_| {
                let x = g.next();
                if g.below(4) == 0 { x } else { (x >> 32) % 10 }
            })
            .collect();
        run(&s);
    }
}
