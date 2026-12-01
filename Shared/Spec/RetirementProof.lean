/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `retirement_proof::flat`

Hand specification of `retirement_proof::flat` (programs/shared/src/retirement_proof.rs:10) and
of the helper it calls, `zero` (retirement_proof.rs:4), colada-shared at the program candidate
edba36ea, as a Lean `module`. Byte lists, nothing extracted.

A hand-written model: `Shared.Interface.RetirementProof` states the equality of the extracted
functions with it.
-/

@[expose] public section
namespace Shared.Spec.RetirementProof

/-- `zero(data, start, end)` (retirement_proof.rs:4): `true` when `start ≤ end ≤ data.len()` and
    the bytes `data[start..end]` are all zero. -/
def zeroRange (data : List Nat) (start stop : Nat) : Bool :=
  decide (start ≤ stop) && decide (stop ≤ data.length) &&
    ((data.drop start).take (stop - start)).all (fun b => decide (b = 0))

/-- The `u16` read little-endian from the bytes `i` and `i + 1` (0 past the end). -/
def le16 (data : List Nat) (i : Nat) : Nat :=
  data[i]?.getD 0 + 256 * data[i + 1]?.getD 0

/-- The 8 bytes `b"D2Q6S001"`. -/
def d2q6s001 : List Nat := [68, 50, 81, 54, 83, 48, 48, 49]

/-- `(392..584).step_by(24).all(|offset| zero(pool, offset, offset + 8))`
    (retirement_proof.rs:41): the offsets are `392 + 24 * k` for `k < 8`. -/
def poolSlotsZero (pool : List Nat) : Bool :=
  (List.range 8).all (fun k => zeroRange pool (392 + 24 * k) (392 + 24 * k + 8))

/-- `flat` (retirement_proof.rs:10): the tests of the Rust, in its order. -/
def flat (margin solvency pool share wind creator protocol : List Nat) : Bool :=
  decide (margin.length = 256) && decide (solvency.length = 768) && decide (pool.length = 656) &&
    decide (share.length = 240) && decide (wind.length = 176) && decide (creator.length = 96) &&
    decide (protocol.length = 96) &&
    (decide (margin[9]? = some 1) || decide (margin[9]? = some 7)) &&
    zeroRange margin 152 184 && zeroRange margin 192 208 && decide (le16 margin 241 ≤ 2500) &&
    zeroRange margin 243 256 &&
    decide (solvency[9]? = some 1) && decide (solvency[228]? = some 0) &&
    zeroRange solvency 152 228 && zeroRange solvency 544 600 && zeroRange solvency 608 616 &&
    (decide ((solvency.drop 600).take 8 ≠ d2q6s001) || zeroRange solvency 608 632) &&
    decide (pool[9]? = some 4) &&
    zeroRange pool 306 336 && zeroRange pool 352 360 && zeroRange pool 616 624 &&
    poolSlotsZero pool &&
    decide (share[9]? = some 3) && zeroRange share 216 224 &&
    decide (wind[9]? = some 5) && zeroRange wind 112 128 && zeroRange wind 144 160 &&
    zeroRange creator 80 88 && zeroRange protocol 80 88

end Shared.Spec.RetirementProof
