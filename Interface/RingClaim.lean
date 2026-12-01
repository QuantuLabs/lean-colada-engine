/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Ring
public import Spec.OpenAllocation

/-!
# Interface of the claim total, the ring plan writer and the claim payout of `accounting::ring`

`accounting::ring::checked_bucket_claim_total` (ring.rs:4), `apply_trader_ring_plan`
(ring.rs:179) and `candidate_trader_claim_payout` (ring.rs:201) at the program candidate
edba36ea (engine tree d8a4d29f): the sum of the two mature amounts and the 100 cells of an owner
bucket, the writer of a ring plan, and the candidate of a claim. What they return on integers,
their signatures as Aeneas gives them, and the statements that the extracted functions return
it. A margin is read through the fields the claim reads or writes (`rdG`) and through the rest
of its fields (`idG`); a bucket through its two sides, its two paid nonces and its revision
(`rdT`) and, for each kind, through the fields a claim of that kind does not write (`idT`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.RingClaim
open Interface.Ring
open RealSpec.OpenAllocation (Margin marketFree OVERFLOW PROFILE SEQUENCE)

/-- `CollateralConservationViolation`. -/
def CONSERVATION : Nat := 77
/-- `NoPnlToClaim`. -/
def NO_PNL : Nat := 42
/-- `NoFeesToClaim`. -/
def NO_FEES : Nat := 4

/-- The sum of the 50 cells of a ring. -/
def cells (ring : Nat → Nat) : Nat := ((List.range 50).map ring).sum

/-- What a side holds: its mature amount plus its 50 cells. -/
def held (s : Side) : Nat := s.mature + cells s.ring

/-- `checked_bucket_claim_total` on a bucket with owner side `o` and fee side `f`: the two mature
    amounts plus the 100 cells, or `Overflow` (12) when that sum is not below `2^64`. -/
def claimTotal (o f : Side) : Except Nat Nat :=
  if held o + held f < 2 ^ 64 then .ok (held o + held f) else .error OVERFLOW

/-- The ring an enabled plan leaves: the issue cell holds the new issue amount, the cells whose
    bit is set in the clear mask are empty, the other cells are unchanged. -/
def applied (ring : Nat → Nat) (p : Plan) (i : Nat) : Nat :=
  if i = p.issueIndex then p.nextIssueCellAmount else if p.clearMask.testBit i then 0 else ring i

/-- `apply_trader_ring_plan` on a ring, a mature amount, a cursor and a maturity slot (a side): a
    disabled plan leaves them; an enabled plan writes the ring `applied`, the next mature amount,
    the next cursor and the next maturity slot. (An enabled plan whose issue index is 50 or more
    makes the Rust panic: the index is outside the ring; `Refines.apply_panics`.) -/
def applyPlan (s : Side) (p : Plan) : Side :=
  if p.enabled then ⟨applied s.ring p, p.nextMatureAmount, p.nextCursor, p.nextMaturitySlot⟩
  else s

/-- The fields of a trader bucket a claim reads or writes: its owner side and its fee side, the
    paid nonces of the two sides and its revision. -/
structure Bucket where
  owner : Side
  fee : Side
  ownerNonce : Nat
  feeNonce : Nat
  rev : Nat

/-- A claim candidate read as its margin, its bucket, its payout and the raw atoms the vault
    holds after the payout. -/
structure Claim where
  margin : Margin
  bucket : Bucket
  payout : Nat
  vaultAfter : Nat

/-- The margin after a payout of `a` atoms: `a` fewer payable claim atoms and recognized raw atoms,
    and the next revision. -/
def payMargin (g : Margin) (a : Nat) : Margin :=
  { g with claims := g.claims - a, recognized := g.recognized - a, rev := g.rev + 1 }

/-- The bucket after a claim on the side that `owner` names: that side as `s` with no mature
    amount, the paid nonce `n` for that side, the other side and the other nonce as they were, and
    the next revision. -/
def payBucket (t : Bucket) (owner : Bool) (s : Side) (n : Nat) : Bucket :=
  if owner then { t with owner := { s with mature := 0 }, ownerNonce := n, rev := t.rev + 1 }
  else { t with fee := { s with mature := 0 }, feeNonce := n, rev := t.rev + 1 }

/-- `candidate_trader_claim_payout` of the side that `owner` names (`true`: the owner side,
    `false`: the fee side), at the slot `now`, with the paid nonce `expected`, on a vault holding
    `vault` raw atoms. Refused with `CollateralProfileMismatch` unless the margin and the bucket
    name the same market, incarnation, collateral descriptor and descriptor hash (`same`); with
    the refusal of `validate_vault_ledger` (`marketFree`); with the refusal of
    `checked_bucket_claim_total`; with `CollateralConservationViolation` when the claim total is
    above the margin's payable claim atoms; with `OperationSequenceMismatch` when the side's paid
    nonce is not `expected`; with the refusal of `advance_trader_ring` on the side; with
    `NoPnlToClaim` (owner) or `NoFeesToClaim` (fee) when the advanced side has no mature amount;
    with `Overflow` when the paid nonce plus one is above `2^64 − 1`; with
    `CollateralConservationViolation` when the payable claim atoms or the recognized raw atoms are
    below that mature amount; with `Overflow` when the margin revision or the bucket revision plus
    one is above `2^64 − 1`; with `CollateralConservationViolation` when the vault holds less than
    the mature amount, or after paying it fewer raw atoms than the market recognizes after it.
    Otherwise the payout is the advanced side's mature amount; the margin pays it out of its
    payable claim atoms and its recognized raw atoms, at the next revision; the bucket holds the
    advanced side with no mature amount, the next paid nonce of that side, the other side as it
    was, and the next revision. -/
def claim (g : Margin) (same : Bool) (t : Bucket) (vault : Nat) (owner : Bool)
    (now expected : Nat) : Except Nat Claim :=
  if same = false then .error PROFILE else
  match marketFree g vault with
  | .error e => .error e
  | .ok _ =>
  match claimTotal t.owner t.fee with
  | .error e => .error e
  | .ok total =>
  if g.claims < total then .error CONSERVATION else
  if (if owner then t.ownerNonce else t.feeNonce) ≠ expected then .error SEQUENCE else
  match advance (if owner then t.owner else t.fee) now with
  | .error e => .error e
  | .ok s =>
  if s.mature = 0 then .error (if owner then NO_PNL else NO_FEES)
  else if 2 ^ 64 ≤ expected + 1 then .error OVERFLOW
  else if g.claims < s.mature then .error CONSERVATION
  else if g.recognized < s.mature then .error CONSERVATION
  else if 2 ^ 64 ≤ g.rev + 1 then .error OVERFLOW
  else if 2 ^ 64 ≤ t.rev + 1 then .error OVERFLOW
  else if vault < s.mature then .error CONSERVATION
  else if vault - s.mature < g.recognized - s.mature then .error CONSERVATION
  else .ok ⟨payMargin g s.mature, payBucket t owner s (expected + 1), s.mature, vault - s.mature⟩

/-- The extracted functions and their readers. `same` is the test that the margin and the bucket
    name the same market, incarnation, collateral descriptor and descriptor hash; `isOwner` tells
    whether a kind names the owner side; `rdP` reads a plan through its seven fields. A candidate
    holds the next margin (`margin`), the next bucket (`bucket`), the payout (`payout`) and the
    vault's raw atoms after the payout (`vaultAfter`). -/
structure Model where
  E : Type
  code : E → Nat
  G : Type
  T : Type
  K : Type
  P : Type
  C : Type
  IdG : Type
  IdT : Type
  rdG : G → Margin
  rdT : T → Bucket
  idG : G → IdG
  idT : K → T → IdT
  same : G → T → Bool
  isOwner : K → Bool
  rdP : P → Plan
  margin : C → G
  bucket : C → T
  payout : C → Std.U64
  vaultAfter : C → Std.U64
  checked_bucket_claim_total : T → Result (core.result.Result Std.U64 E)
  apply_trader_ring_plan : Array Std.U64 50#usize → Std.U64 → Std.U8 → Std.U64 → P →
    Result (Array Std.U64 50#usize × Std.U64 × Std.U8 × Std.U64)
  candidate_trader_claim_payout : G → T → Std.U64 → K → Std.U64 → Std.U64 →
    Result (core.result.Result C E)

/-- A candidate read as its margin, its bucket, its payout and the vault after the payout. -/
def Model.rdC (m : Model) (c : m.C) : Claim :=
  ⟨m.rdG (m.margin c), m.rdT (m.bucket c), (m.payout c).val, (m.vaultAfter c).val⟩

/-- The statements: the claim total returns on every bucket and its answer is `claimTotal` of the
    two sides; the plan writer returns, on every ring and every plan that is disabled or has an
    issue index below 50, the side `applyPlan` gives, and panics on an enabled plan with an issue
    index of 50 or more; the claim returns on every input and its answer is `claim` of the margin
    and the bucket; the margin and the bucket of a candidate keep every field the claim does not
    write. -/
structure Refines (m : Model) : Prop where
  total : ∀ t, Interface.Refines m.code (m.checked_bucket_claim_total t) (fun v => v.val)
    (claimTotal (m.rdT t).owner (m.rdT t).fee)
  apply : ∀ ring mature cursor slot p, (m.rdP p).enabled = false ∨ (m.rdP p).issueIndex < 50 →
    ∃ ring' mature' cursor' slot', m.apply_trader_ring_plan ring mature cursor slot p =
      ok (ring', mature', cursor', slot') ∧
      (⟨cell ring', mature'.val, cursor'.val, slot'.val⟩ : Side) =
        applyPlan ⟨cell ring, mature.val, cursor.val, slot.val⟩ (m.rdP p)
  apply_panics : ∀ ring mature cursor slot p, (m.rdP p).enabled = true →
    50 ≤ (m.rdP p).issueIndex → ∃ e, m.apply_trader_ring_plan ring mature cursor slot p = fail e
  claim : ∀ g t vault k now expected,
    Interface.Refines m.code (m.candidate_trader_claim_payout g t vault k now expected) m.rdC
      (claim (m.rdG g) (m.same g t) (m.rdT t) vault.val (m.isOwner k) now.val expected.val)
  keeps : ∀ g t vault k now expected c,
    m.candidate_trader_claim_payout g t vault k now expected = ok (.Ok c) →
    m.idG (m.margin c) = m.idG g ∧ m.idT k (m.bucket c) = m.idT k t

end Interface.RingClaim
