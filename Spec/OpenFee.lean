/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.OpenAllocation
public import Spec.ConvertM
public import Spec.PositionShape

/-!
# Hand specification of the Open fee of `accounting/position.rs`

Hand specification of the Open fee of `accounting/position.rs` (programs/engine at the program
candidate d8a4d29f), on integers; nothing here is extracted. `candidate_open_pool_fee` (:4) charges
an allocation candidate the trader fee and the pool cost in collateral atoms;
`candidate_open_allocation_with_pool_fee` (:103) charges it on the candidate of an Open and
`candidate_increase_allocation_with_pool_fee` (:186) on the candidate of an Increase. A margin and
a bucket are read as in `Spec/OpenAllocation.lean`; a refusal is the code of its error.

A hand-written model: `Interface.OpenFee` states the equality of the extracted functions with it.
-/

@[expose] public section

set_option linter.deprecated false

namespace Spec.OpenFee
open RealSpec.OpenAllocation

/-- `Underflow`. -/
def UNDERFLOW : Nat := 13
/-- `InvalidOraclePrice` (from `MathError::ZeroPrice` and `MathError::InvertedPriceBounds`). -/
def PRICE : Nat := 29
/-- `InvalidCollateralProfile` (from `MathError::InvalidDecimals`). -/
def DECIMALS : Nat := 72
/-- `PoolFeeInvariantViolation`. -/
def POOL_FEE : Nat := 104
/-- `InvalidAccountData`. -/
def INVALID_DATA : Nat := 2 ^ 32 + 2
/-- `ArithmeticOverflow`. -/
def ARITH : Nat := 2 ^ 32 + 3

/-- The trader fee in quote units (six decimals) of a notional `n` at a rate of `tf` centi-bps
    (millionths), rounded down. -/
def traderFee (n tf : Nat) : Nat := n * tf / 1000000

/-- A share of `bps` basis points of a fee, rounded down. -/
def part (fee bps : Nat) : Nat := fee * bps / 10000

/-- The atoms worth `q` quote units at the Q64.64 price `p`, for a collateral of `s` atoms per
    token, rounded up: `⌈q · s · 2^64 / (p · 10^6)⌉`, the least number of atoms whose value at `p`
    covers `q`. -/
def debitAtoms (q p s : Nat) : Nat := ColadaEngineM.ceilDiv (q * s * 2 ^ 64) (p * 1000000)

/-- The atoms worth `q` quote units at the price `p`, rounded down: `⌊q · s · 2^64 / (p · 10^6)⌋`,
    the largest number of atoms whose value at `p` does not exceed `q` (0 for `q = 0`, where the
    Rust skips the conversion). -/
def payoutAtoms (q p s : Nat) : Nat := q * s * 2 ^ 64 / (p * 1000000)

/-- What the fee charges: the charge in quote units (the trader fee plus the pool cost), the atoms
    debited from the trader's free atoms, and the protocol's and the creator's atoms. -/
structure Charge where
  quote : Nat
  debit : Nat
  protocol : Nat
  creator : Nat
  deriving DecidableEq, Repr

/-- `free_user_atoms_total` of a margin at its own recognized raw atoms (state/accounts.rs:393):
    `ArithmeticOverflow` when its seed, allocated user, backing and payable claim atoms do not sum
    below `2^64`; `InvalidAccountData` when they are more than its recognized raw atoms; otherwise
    the recognized raw atoms minus their sum. -/
def freeAtoms (g : Margin) : Except Nat Nat :=
  if U64_MAX < nonfree g then .error ARITH
  else if g.recognized < nonfree g then .error INVALID_DATA
  else .ok (g.recognized - nonfree g)

/-- `candidate_open_pool_fee` on an allocation candidate whose margin reads `g`, with a creator fee
    share of `cs` bps, and whose bucket reads `t`; a notional `n` and a pool cost `c` in quote units,
    a trader fee rate `tf` in centi-bps, a protocol share `ps` in bps, the price bounds `plo` and
    `phi` (Q64.64) and the collateral decimals `dec`.
    Refused, in the order of the Rust: with `InvalidOraclePrice` unless `0 < plo ≤ phi`; with
    `PoolFeeInvariantViolation` when `cs` is above 2,500; with `Overflow` when the charge, the
    trader fee plus the pool cost, is above `2^64 − 1`. A charge of 0 with 6 to 9 decimals keeps the
    candidate and charges nothing, after the free-atoms check of the margin. Otherwise refused: with
    `InvalidCollateralProfile` outside 6 to 9 decimals (scale `s`); with `Overflow` when the debit,
    the charge at `plo` rounded up, the protocol atoms, the protocol's share of the trader fee at
    `phi` rounded down, or the creator atoms, the creator's share at `phi` rounded down, is above
    `2^64 − 1`; with `Underflow` when the protocol and creator atoms exceed the debit; with
    `InsufficientBalance` when the debit exceeds the bucket's free atoms; with `Overflow` when the
    backing or the payable claims leave `u64`; then with the refusal of the free-atoms check of the
    margin after. The debit leaves the bucket's free atoms; the protocol and creator atoms go to the
    payable claims and the rest of the debit to the backing. -/
def poolFee (g : Margin) (t : Bucket) (cs n c tf ps plo phi dec : Nat) :
    Except Nat (Margin × Bucket × Charge) :=
  if plo = 0 ∨ phi = 0 ∨ phi < plo then .error PRICE
  else if 2500 < cs then .error POOL_FEE
  else if U64_MAX < traderFee n tf + c then .error OVERFLOW
  else if traderFee n tf + c = 0 ∧ 6 ≤ dec ∧ dec ≤ 9 then
    match freeAtoms g with
    | .error e => .error e
    | .ok _ => .ok (g, t, ⟨0, 0, 0, 0⟩)
  else match ColadaEngineM.collateralScale dec with
  | .error _ => .error DECIMALS
  | .ok s =>
    let q := traderFee n tf + c
    let d := debitAtoms q plo s
    let pa := payoutAtoms (part (traderFee n tf) ps) phi s
    let ca := payoutAtoms (part (traderFee n tf) cs) phi s
    if U64_MAX < d then .error OVERFLOW
    else if U64_MAX < pa then .error OVERFLOW
    else if U64_MAX < ca then .error OVERFLOW
    else if d < pa + ca then .error UNDERFLOW
    else if t.free < d then .error BALANCE
    else if U64_MAX < g.backing + (d - pa - ca) then .error OVERFLOW
    else if U64_MAX < g.claims + pa + ca then .error OVERFLOW
    else
      let g' := { g with backing := g.backing + (d - pa - ca), claims := g.claims + pa + ca }
      match freeAtoms g' with
      | .error e => .error e
      | .ok _ => .ok (g', { t with free := t.free - d }, ⟨q, d, pa, ca⟩)

/-- `candidate_open_allocation_with_pool_fee`: the Open allocation of `a` atoms
    (`openAllocation`, with its refusals), then the fee on its candidate; the creator fee share
    `cs` is the margin's, which the allocation keeps. -/
def openWithFee (g : Margin) (t : Bucket) (same : Bool) (cs vault a n c tf ps plo phi dec : Nat) :
    Except Nat (Margin × Bucket × Charge) :=
  match openAllocation g t same vault a with
  | .error e => .error e
  | .ok (g', t', _) => poolFee g' t' cs n c tf ps plo phi dec

/-- `candidate_increase_allocation_with_pool_fee` of `a` atoms for a position whose shape check
    answers `shp` and whose allocated atoms are `pa`. Refused, in the order of the Rust: with
    `CollateralProfileMismatch` unless the margin and the bucket name the same market, incarnation,
    collateral descriptor and descriptor hash (`same`); with the refusal of the shape check; with
    the refusal of `validate_vault_ledger` (`marketFree`); with `CollateralAllocationMismatch`
    unless the market is `Active`, the bucket has exactly one open unsettled position, the bucket's
    allocated atoms are the position's, and `a` is at least 1 and at most the bucket's free atoms
    and the market's free atoms; with `MarketBadDebt` when the market has bad debt; with `Overflow`
    when the market's allocated user atoms plus `a`, the bucket's allocated atoms plus `a`, or one
    of the two revisions plus one, is above `2^64 − 1`. Otherwise the fee on the candidate: the
    margin with `a` more allocated user atoms and the next revision, the bucket with `a` fewer free
    atoms, `a` more allocated atoms and the next revision. -/
def increaseWithFee (g : Margin) (t : Bucket) (same : Bool) (shp : Except Nat Unit)
    (pa cs vault a n c tf ps plo phi dec : Nat) : Except Nat (Margin × Bucket × Charge) :=
  if same = false then .error PROFILE
  else match shp with
  | .error e => .error e
  | .ok () =>
    match marketFree g vault with
    | .error e => .error e
    | .ok f =>
      if g.active = false ∨ t.count ≠ 1 ∨ t.allocated ≠ pa ∨ a = 0 ∨ t.free < a ∨ f < a then
        .error ALLOCATION
      else if g.badDebt ≠ 0 then .error BAD_DEBT
      else if U64_MAX < g.alloc + a then .error OVERFLOW
      else if U64_MAX < t.allocated + a then .error OVERFLOW
      else if U64_MAX < g.rev + 1 then .error OVERFLOW
      else if U64_MAX < t.rev + 1 then .error OVERFLOW
      else poolFee { g with alloc := g.alloc + a, rev := g.rev + 1 }
        { t with free := t.free - a, allocated := t.allocated + a, rev := t.rev + 1 }
        cs n c tf ps plo phi dec

end Spec.OpenFee
