# Scope

One table per area in `docs/scope/`: Rust item, Lean specification, theorems, status, and the
open items of that area. `docs/COVERAGE.md` (generated) lists every Rust item with the Lean
declaration that cites it.

| Area | Rust | Scope file |
|---|---|---|
| U256 and Q64 arithmetic | `src/math.rs` 1–212 | `scope/a.md` |
| Conversions, rounding, final debit partition | `src/math.rs` 257–470 | `scope/b.md`, limb refinement `scope/v.md` |
| Composition of confidence and dispersion, identity bounds | `src/math.rs` 213–256, 264, 460 | `scope/t.md` |
| Funding | `src/funding.rs` | `scope/c.md` |
| Secure reference, fill, breaker | `src/math.rs` 526–640 | `scope/c.md`, `scope/n.md`, limb refinement `scope/v.md` |
| Margin, solvency, discovery | `src/margin.rs`, `src/solvency.rs`, `src/discovery.rs` | `scope/e.md` |
| Type aliases, constants | `src/math.rs`, `src/funding.rs` | `scope/w.md` |
| 128-bit wrapper types | `percolator/src/i128.rs` | `scope/f.md` |
| State machine: state, accounts, fees | `percolator/src/colada.rs` 1–1648 | `scope/g.md` |
| State machine: crank, liquidation, warmup, funding | `percolator/src/colada.rs` 1649–2675 | `scope/h.md` |
| State machine: deposits, withdrawals, trading | `percolator/src/colada.rs` 2676–3692 | `scope/i.md` |
| State machine: integration of the three parts | — | `scope/m.md` |
| Kani harnesses of `src/` (133) | `tests/kani*.rs` | `KANI.md`, `scope/s.md` |
| Kani harnesses of the state machine (147) | `percolator/tests/kani.rs` | `KANI_PERCOLATOR.md`; detail per harness in `scope/{p,p2,p3,q,q2,q3,q4,q5,q6,q7,r,r2,r3,r4,r5,fa,fb,fc,fd,fe,ff,fg,fk,fl,fm,fn,fo}.md`; general invariant theorems in `scope/{fs,ft,fr,fq}.md`, packaging in `scope/{ki,ki2}.md` |
| Written specifications, clause by clause | `spec.md`, `percolator/spec.md` | `SPEC_MAP_SA.md`, `SPEC_MAP_SB.md`, `scope/sa.md`, `scope/sb.md` |
| Rust vectors and the differential check | `diff/` | `VECTORS.md`, `DIFF.md`, `scope/d.md`, `scope/j.md`, `scope/x.md` |
| Rust traces and the replay | `diff/` | `TRACES.md`, `TRACE_CHECK.md`, `scope/k.md`, `scope/l.md` |
| Coverage tool | `scripts/coverage.sh` | `COVERAGE.md`, `scope/o.md` |
