/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.ByteLayoutM

/-!
# Hand specification of the codec of the margin account `MarketMarginVNext`

Hand specification of the codec of the margin account `MarketMarginVNext` (state/accounts.rs:193)
at the program candidate edba36ea (engine d8a4d29f): `validate_intrinsic` (:409) with
`free_user_atoms_total` (:393), `encode` (:328) and `decode` (:359).
Plain Lean, no extracted code. The account is read as numbers: the lifecycle as its
discriminant, each 32-byte key as its byte values, the two timestamps as integers. The bytes of
the account are byte values (numbers below 256). A refusal is the code of its error.

A hand-written model: `Interface.MarginCodec` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.MarginCodecM
open Spec.ByteLayoutM

/-- `InvalidAccountData`, read as `2^32 + 2`. -/
def IAD : Nat := 2 ^ 32 + 2
/-- `ArithmeticOverflow`, read as `2^32 + 3`. -/
def OVF : Nat := 2 ^ 32 + 3

/-- The fields of a `MarketMarginVNext`, in declaration order. `status` is the discriminant of
    `MarketLifecycleVNext` (0 `Unfunded` … 7 `Closed`). -/
structure Margin where
  status : Nat
  bump : Nat
  market : List Nat
  incarnation : Nat
  descriptor : List Nat
  descriptorHash : List Nat
  vault : List Nat
  seed : Nat
  backing : Nat
  claimsPayable : Nat
  recognized : Nat
  revision : Nat
  allocatedUser : Nat
  badDebt : Nat
  firstSeededSlot : Nat
  firstSeededTs : Int
  incidentSlot : Nat
  incidentTs : Int
  incidentActive : Bool
  creatorFeeBps : Nat
  pendingReward : Nat
  rewardEpoch : Nat
deriving DecidableEq

/-- A list of `32` byte values. -/
def Key (k : List Nat) : Prop := k.length = 32 ∧ ∀ b ∈ k, b < 256

/-- The values a `MarketMarginVNext` can hold: a lifecycle discriminant below 8, a `u8` bump,
    four 32-byte keys, `u64` amounts, slots and revisions, `i64` timestamps, a `u16` fee share and
    a `u32` epoch. -/
def Shaped (s : Margin) : Prop :=
  s.status < 8 ∧ s.bump < 256 ∧ Key s.market ∧ s.incarnation < 2 ^ 64 ∧ Key s.descriptor ∧
  Key s.descriptorHash ∧ Key s.vault ∧ s.seed < 2 ^ 64 ∧ s.backing < 2 ^ 64 ∧
  s.claimsPayable < 2 ^ 64 ∧ s.recognized < 2 ^ 64 ∧ s.revision < 2 ^ 64 ∧
  s.allocatedUser < 2 ^ 64 ∧ s.badDebt < 2 ^ 64 ∧ s.firstSeededSlot < 2 ^ 64 ∧
  -2 ^ 63 ≤ s.firstSeededTs ∧ s.firstSeededTs < 2 ^ 63 ∧ s.incidentSlot < 2 ^ 64 ∧
  -2 ^ 63 ≤ s.incidentTs ∧ s.incidentTs < 2 ^ 63 ∧ s.creatorFeeBps < 2 ^ 16 ∧
  s.pendingReward < 2 ^ 64 ∧ s.rewardEpoch < 2 ^ 32

/-- The atoms the margin holds for something other than the users' free balance: seed, allocated
    user atoms, backing and claims payable. -/
def nonfree (s : Margin) : Nat := s.seed + s.allocatedUser + s.backing + s.claimsPayable

/-- `free_user_atoms_total` (accounts.rs:393) with the vault holding `vault` raw atoms: refused with
    `InvalidAccountData` when the vault holds fewer than the recognized atoms; with
    `ArithmeticOverflow` when the non-free atoms do not fit `u64`; with `InvalidAccountData` when
    they are more than the recognized atoms; otherwise the recognized atoms less the non-free
    atoms. -/
def freeUserAtoms (s : Margin) (vault : Nat) : Except Nat Nat :=
  if vault < s.recognized then .error IAD
  else if 2 ^ 64 ≤ nonfree s then .error OVF
  else if s.recognized < nonfree s then .error IAD
  else .ok (s.recognized - nonfree s)

/-- Both values of a pair are nonzero. -/
def pairSet (slot : Nat) (ts : Int) : Bool := slot ≠ 0 && ts ≠ 0
/-- Both values of a pair are zero. -/
def pairUnset (slot : Nat) (ts : Int) : Bool := slot = 0 && ts = 0

/-- `validate_intrinsic` (accounts.rs:409), in its order: a creator fee share above 2,500 bps or a
    pending settler reward above the claims payable is refused; a `Closed` margin (status 7) with
    seed, backing, allocated user atoms, claims payable or recognized atoms not zero is refused;
    the first-seeded slot and time must be both set or both unset, and the incident slot and time
    both set when the incident is active and both unset when it is not; then
    `free_user_atoms_total` with the vault at the recognized atoms must return. Every refusal is
    `InvalidAccountData`, except the overflow of the non-free atoms (`ArithmeticOverflow`). -/
def validate (s : Margin) : Except Nat Unit :=
  if 2500 < s.creatorFeeBps ∨ s.claimsPayable < s.pendingReward then .error IAD
  else if s.status = 7 ∧ (s.seed ≠ 0 ∨ s.backing ≠ 0 ∨ s.allocatedUser ≠ 0 ∨
      s.claimsPayable ≠ 0 ∨ s.recognized ≠ 0) then .error IAD
  else if (!(pairSet s.firstSeededSlot s.firstSeededTs) &&
        !(pairUnset s.firstSeededSlot s.firstSeededTs)) ||
      (s.incidentActive && !(pairSet s.incidentSlot s.incidentTs)) ||
      (!s.incidentActive && !(pairUnset s.incidentSlot s.incidentTs)) then .error IAD
  else match freeUserAtoms s s.recognized with
    | .ok _ => .ok ()
    | .error c => .error c

/-- The magic `mmclv160`. -/
def MAGIC : List Nat := [109, 109, 99, 108, 118, 49, 54, 48]

/-- The 256 bytes of a margin (accounts.rs:328): bytes 0..8 the magic, 8 the layout version 1,
    9 the status, 10 the bump, 11..16 zero, 16..48 the market, 48..56 the incarnation, 56..88 the
    collateral descriptor, 88..120 its hash, 120..152 the vault, then the `u64` and `i64` fields in
    declaration order at 152, 160, …, 232 (8 bytes each), 240 the incident flag (0 or 1), 241..243
    the creator fee share, 243..251 the pending settler reward, 251..255 the settlement reward
    epoch, and 255 zero. Numbers are little-endian. -/
@[irreducible] def layout (s : Margin) : List Nat :=
  MAGIC ++ [1, s.status, s.bump, 0, 0, 0, 0, 0] ++ s.market ++ le 8 s.incarnation ++
    s.descriptor ++ s.descriptorHash ++ s.vault ++ le 8 s.seed ++ le 8 s.backing ++
    le 8 s.claimsPayable ++ le 8 s.recognized ++ le 8 s.revision ++ le 8 s.allocatedUser ++
    le 8 s.badDebt ++ le 8 s.firstSeededSlot ++ le 8 (i64Bits s.firstSeededTs) ++
    le 8 s.incidentSlot ++ le 8 (i64Bits s.incidentTs) ++ [if s.incidentActive then 1 else 0] ++
    le 2 s.creatorFeeBps ++ le 8 s.pendingReward ++ le 4 s.rewardEpoch ++ [0]

/-- `encode` (accounts.rs:328): `validate_intrinsic` first, whose refusal is returned; then the 256
    bytes of `layout`. -/
def encode (s : Margin) : Except Nat (List Nat) :=
  match validate s with
  | .ok _ => .ok (layout s)
  | .error c => .error c

/-- What `decode` checks of the bytes before reading the fields (accounts.rs:360-363, :365): 256
    bytes, the magic, the layout version 1, bytes 11..16 and 255 zero, an incident flag of 0 or 1,
    and a status below 8. -/
def LayoutOk (b : List Nat) : Prop :=
  b.length = 256 ∧ bytes b 0 8 = MAGIC ∧ byte b 8 = 1 ∧ (∀ x ∈ bytes b 11 16, x = 0) ∧
  byte b 255 = 0 ∧ byte b 240 ≤ 1 ∧ byte b 9 < 8

instance (b : List Nat) : Decidable (LayoutOk b) := by
  unfold LayoutOk; infer_instance

/-- The fields `decode` reads (accounts.rs:364-388), at the offsets of `layout`. -/
def fields (b : List Nat) : Margin where
  status := byte b 9
  bump := byte b 10
  market := bytes b 16 48
  incarnation := leValue (bytes b 48 56)
  descriptor := bytes b 56 88
  descriptorHash := bytes b 88 120
  vault := bytes b 120 152
  seed := leValue (bytes b 152 160)
  backing := leValue (bytes b 160 168)
  claimsPayable := leValue (bytes b 168 176)
  recognized := leValue (bytes b 176 184)
  revision := leValue (bytes b 184 192)
  allocatedUser := leValue (bytes b 192 200)
  badDebt := leValue (bytes b 200 208)
  firstSeededSlot := leValue (bytes b 208 216)
  firstSeededTs := i64Of (leValue (bytes b 216 224))
  incidentSlot := leValue (bytes b 224 232)
  incidentTs := i64Of (leValue (bytes b 232 240))
  incidentActive := byte b 240 = 1
  creatorFeeBps := leValue (bytes b 241 243)
  pendingReward := leValue (bytes b 243 251)
  rewardEpoch := leValue (bytes b 251 255)

/-- `decode` (accounts.rs:359): bytes that fail `LayoutOk` are refused with `InvalidAccountData`;
    otherwise the fields are read and `validate_intrinsic` runs on them, whose refusal is returned.
    -/
def decode (b : List Nat) : Except Nat Margin :=
  if LayoutOk b then
    match validate (fields b) with
    | .ok _ => .ok (fields b)
    | .error c => .error c
  else .error IAD

end RealSpec.MarginCodecM
