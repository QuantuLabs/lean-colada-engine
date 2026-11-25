# Differential check: the Lean specifications against the Rust

The theorems of this repository are about the executable specifications in `ColadaEngine/Spec/`.
They say something about Colada only if those specifications compute what the Rust computes.
`diffcheck` tests exactly that: it runs each specification on the inputs recorded by the Rust
vector generator (`diff/`, format in [VECTORS.md](VECTORS.md)) and compares its result with the
Rust's, value and error variant.

```
scripts/diff-check.sh              # generates diff/vectors/ if absent (20,000 per function), builds, runs
scripts/diff-check.sh --count N    # N per function, only used when diff/vectors/ is absent
lake build diffcheck && .lake/build/bin/diffcheck [DIR]   # check an existing vector directory
```

The generator needs `../colada-engine` (commit `5a45cbd`) and builds offline. The checker is a
native executable (Lean core and `Lean.Data.Json` only); it streams each file line by line, so
its memory stays flat whatever the vector count (13 s for 1,000,000 rows; 115 s and 40 MB
resident for 10,000,000).

## Output

One line per function, `name rows ok mismatches skipped`, followed by the first three mismatching
rows in full (input, Rust outcome, every Lean result). Then

```
functions=<checked>/<files> rows=<n> mismatches=<n> not_wired=<list>
```

Exit code 1 on any mismatch, undecodable row or bad header; 2 when the directory is missing.
A vector file whose function has no specification yet is listed in `not_wired`; it is never
silently passed.

Last full run (engine `5a45cbd`, 20,000 vectors per function, 56/56 Rust error variants hit):

```
functions=54/54 rows=1080000 mismatches=0 not_wired=none
```

## What "identical" means here

A row is `ok` when every Lean result, written in the JSON shape of the Rust outcome, is equal to
the Rust outcome:

- `{"ok": v}`: same value, every integer compared exactly as a decimal (no width, no rounding);
  structs field by field, tuples element by element, `Option` windows including `None`.
- `{"err": "Variant"}`: the specification returns the error constructor with that Rust name. So
  the order of the checks is tested too: when an input fails two checks, both sides must name
  the same one.
- For the `U256` functions and `mul_q64_floor`/`mul_q64_ceil`, the limb mirror
  (`ColadaEngine/Limbs/U256.lean`, `UInt64` limbs, the Rust loop structure) is run as well, and
  must also agree. Each row then compares two Lean results with the Rust.
- `{"panic": …}` (only `secure_reference_step` and `secure_breaker_allows_open`, both at
  `ref_q32 > SECURE_P_MAX_Q32`): the row is `skipped` when the input violates the specification's
  stated precondition (`ref_q32 ≤ P_MAX_Q32`, `Spec/Secure.lean`) and is a mismatch otherwise.
  The specifications are total functions: outside the precondition they return a value that
  means nothing, and no theorem is stated there.

The table in `ColadaEngine/Diff/Wire.lean` maps each file to its specification; decoding and
the Rust error names are in `ColadaEngine/Diff/Codec.lean`.

## The checker catches mismatches

A mutated copy of four vector files (an `ok` value + 1, an error variant swapped, a `changed`
flag flipped, a `panic` put on a row inside the precondition) gives 142 mismatches out of 142
mutated rows inside the precondition (the one mutated row outside it is skipped, as it should be),
and exit code 1.

## What it does not prove

- It is testing, not proof: agreement on 20,000 (or 200,000) inputs per function, chosen at type
  boundaries, engine constants and every error threshold (`diff/src/gen.rs`,
  `diff/sample/COVERAGE.md` lists the outcome and branch tags hit), not on every input. Where a
  specification is also proven equal to the limb mirror (`Proofs/U256.lean`, `Proofs/Q64.lean`),
  that part is a proof; the mirror's own faithfulness to the Rust is only tested here.
- It checks the specification against the Rust function at commit `5a45cbd`, compiled with
  `overflow-checks = true`. Another commit or profile needs new vectors.
- It says nothing about the callers of these functions (the on-chain program, its account
  layouts), nor that a precondition a theorem assumes is actually guaranteed by a caller.
- The inputs of `PriceBoundsQ64` are always built by `checked_price_bounds`, so `0 < p_lo ≤ p_hi`
  in every vector; the identity bounds (`2^64, 2^64`) are covered only as one such pair.
