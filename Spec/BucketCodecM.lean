/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Spec.ByteLayoutM

/-!
# Hand specification of the codec of the owner bucket `OwnerBucketTraderVNext`

Hand specification of the codec of the owner bucket `OwnerBucketTraderVNext`
(state/accounts.rs:301) at the program candidate edba36ea (engine d8a4d29f):
`encode_with_role` (:1027) with `encode` (role 1) and `encode_cross` (role 2), and
`decode_with_role` (:1087) with `decode` (role 1) and `decode_cross` (role 2); the two rings of
50 `u64` cells are written by `write_u64_array` (:1348) and read by `read_u64_array` (:1268).
Plain Lean, no extracted code. The bucket is read as numbers: each 32-byte key as its byte
values, each ring as its 50 values. The bytes of the account are byte values (numbers below 256).
A refusal is the code of its error.

A hand-written model: `Interface.BucketCodec` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.BucketCodecM
open Spec.ByteLayoutM

/-- `InvalidAccountData`, read as `2^32 + 2`. -/
def IAD : Nat := 2 ^ 32 + 2

/-- The fields of an `OwnerBucketTraderVNext`, in declaration order. -/
structure Bucket where
  bump : Nat
  market : List Nat
  incarnation : Nat
  descriptor : List Nat
  descriptorHash : List Nat
  traderRoot : List Nat
  feeIdentity : List Nat
  free : Nat
  allocated : Nat
  openUnsettled : Nat
  ownerMature : Nat
  feeMature : Nat
  ownerRing : List Nat
  feeRing : List Nat
  ownerCursor : Nat
  feeCursor : Nat
  ownerPaidNonce : Nat
  feePaidNonce : Nat
  revision : Nat
  ownerMaturitySlot : Nat
  feeMaturitySlot : Nat
  lookupTable : List Nat
deriving DecidableEq

/-- A list of `32` byte values. -/
def Key (k : List Nat) : Prop := k.length = 32 ∧ ∀ b ∈ k, b < 256

/-- A ring: `50` values below `2^64`. -/
def Ring (r : List Nat) : Prop := r.length = 50 ∧ ∀ x ∈ r, x < 2 ^ 64

/-- The values an `OwnerBucketTraderVNext` can hold: `u8` bump, count and cursors, 32-byte keys,
    `u64` amounts, nonces, revision and slots, two rings of 50 `u64`. -/
def Shaped (s : Bucket) : Prop :=
  s.bump < 256 ∧ Key s.market ∧ s.incarnation < 2 ^ 64 ∧ Key s.descriptor ∧
  Key s.descriptorHash ∧ Key s.traderRoot ∧ Key s.feeIdentity ∧ s.free < 2 ^ 64 ∧
  s.allocated < 2 ^ 64 ∧ s.openUnsettled < 256 ∧ s.ownerMature < 2 ^ 64 ∧
  s.feeMature < 2 ^ 64 ∧ Ring s.ownerRing ∧ Ring s.feeRing ∧ s.ownerCursor < 256 ∧
  s.feeCursor < 256 ∧ s.ownerPaidNonce < 2 ^ 64 ∧ s.feePaidNonce < 2 ^ 64 ∧
  s.revision < 2 ^ 64 ∧ s.ownerMaturitySlot < 2 ^ 64 ∧ s.feeMaturitySlot < 2 ^ 64 ∧
  Key s.lookupTable

/-- The check of `encode_with_role` (accounts.rs:1028) and `decode_with_role` (:1109): at most one
    open unsettled position, both cursors below 50 and each equal to its maturity slot modulo 50. -/
def Valid (s : Bucket) : Prop :=
  s.openUnsettled ≤ 1 ∧ s.ownerCursor < 50 ∧ s.feeCursor < 50 ∧
  s.ownerCursor = s.ownerMaturitySlot % 50 ∧ s.feeCursor = s.feeMaturitySlot % 50

instance (s : Bucket) : Decidable (Valid s) := by
  unfold Valid; infer_instance

/-- The magic `bkttrv16` of the trader role. -/
def TRADER_MAGIC : List Nat := [98, 107, 116, 116, 114, 118, 49, 54]
/-- The magic `bktcrv16` of the cross role. -/
def CROSS_MAGIC : List Nat := [98, 107, 116, 99, 114, 118, 49, 54]

/-- The magic of a role: role 1 (`OWNER_BUCKET_TRADER_ROLE`) `bkttrv16`, role 2
    (`OWNER_BUCKET_CROSS_ROLE`) `bktcrv16`, no other role. -/
def magicOf : Nat → Option (List Nat)
  | 1 => some TRADER_MAGIC
  | 2 => some CROSS_MAGIC
  | _ => none

/-- The bytes of a ring (`write_u64_array`, accounts.rs:1348): the 8 little-endian bytes of each
    cell in order. -/
def ring : List Nat → List Nat
  | [] => []
  | x :: r => le 8 x ++ ring r

/-- `n` little-endian `u64` read from consecutive 8-byte groups (`read_u64_array`,
    accounts.rs:1268, with `n = 50`). -/
def chunks : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, b => leValue (b.take 8) :: chunks n (b.drop 8)

/-- The 1,136 bytes of a bucket with magic `mg` and role `role` (accounts.rs:1036-1074): bytes 0..8
    the magic, 8 the layout version 1, 9 the role, 10 the bump, 11..16 zero, 16..48 the market,
    48..56 the incarnation, 56..88 the collateral descriptor, 88..120 its hash, 120..152 the trader
    root, 152..184 the fee identity, 184 and 192 the free and allocated atoms, 200 the open
    unsettled count, 201..208 zero, 208 and 216 the owner and fee mature atoms, 224..624 the owner
    ring, 624..1024 the fee ring, 1024 and 1025 the owner and fee cursors, 1026..1032 zero, then
    the owner and fee paid nonces, the bucket revision, the owner and fee maturity slots at 1032,
    1040, …, 1064 (8 bytes each), 1072..1104 the action lookup table and 1104..1136 zero. Numbers
    are little-endian. -/
@[irreducible] def layout (mg : List Nat) (role : Nat) (s : Bucket) : List Nat :=
  mg ++ [1, role, s.bump, 0, 0, 0, 0, 0] ++ s.market ++ le 8 s.incarnation ++ s.descriptor ++
    s.descriptorHash ++ s.traderRoot ++ s.feeIdentity ++ le 8 s.free ++ le 8 s.allocated ++
    [s.openUnsettled, 0, 0, 0, 0, 0, 0, 0] ++ le 8 s.ownerMature ++ le 8 s.feeMature ++
    ring s.ownerRing ++ ring s.feeRing ++ [s.ownerCursor, s.feeCursor, 0, 0, 0, 0, 0, 0] ++
    le 8 s.ownerPaidNonce ++ le 8 s.feePaidNonce ++ le 8 s.revision ++
    le 8 s.ownerMaturitySlot ++ le 8 s.feeMaturitySlot ++ s.lookupTable ++ List.replicate 32 0

/-- `encode_with_role` (accounts.rs:1027): a bucket that fails `Valid` is refused with
    `InvalidAccountData`, then a role other than 1 or 2; otherwise the 1,136 bytes of `layout`
    with the magic of the role. -/
def encode (role : Nat) (s : Bucket) : Except Nat (List Nat) :=
  if Valid s then
    match magicOf role with
    | some mg => .ok (layout mg role s)
    | none => .error IAD
  else .error IAD

/-- What `decode_with_role` checks of the bytes before reading the fields (accounts.rs:1088-1113)
    for magic `mg` and role `role`: 1,136 bytes, the magic, version 1, the role at byte 9, bytes
    11..16, 201..208, 1026..1032 and 1104..1136 zero, an open unsettled count of at most 1, both
    cursors below 50 and each equal to its maturity slot modulo 50. -/
def LayoutOk (mg : List Nat) (role : Nat) (b : List Nat) : Prop :=
  b.length = 1136 ∧ bytes b 0 8 = mg ∧ byte b 8 = 1 ∧ byte b 9 = role ∧
  (∀ x ∈ bytes b 11 16, x = 0) ∧ (∀ x ∈ bytes b 201 208, x = 0) ∧
  (∀ x ∈ bytes b 1026 1032, x = 0) ∧ (∀ x ∈ bytes b 1104 1136, x = 0) ∧
  byte b 200 ≤ 1 ∧ byte b 1024 < 50 ∧ byte b 1025 < 50 ∧
  byte b 1024 = leValue (bytes b 1056 1064) % 50 ∧ byte b 1025 = leValue (bytes b 1064 1072) % 50

instance (mg : List Nat) (role : Nat) (b : List Nat) : Decidable (LayoutOk mg role b) := by
  unfold LayoutOk; infer_instance

/-- The fields `decode_with_role` reads (accounts.rs:1114-1137), at the offsets of `layout`. -/
def fields (b : List Nat) : Bucket where
  bump := byte b 10
  market := bytes b 16 48
  incarnation := leValue (bytes b 48 56)
  descriptor := bytes b 56 88
  descriptorHash := bytes b 88 120
  traderRoot := bytes b 120 152
  feeIdentity := bytes b 152 184
  free := leValue (bytes b 184 192)
  allocated := leValue (bytes b 192 200)
  openUnsettled := byte b 200
  ownerMature := leValue (bytes b 208 216)
  feeMature := leValue (bytes b 216 224)
  ownerRing := chunks 50 (bytes b 224 624)
  feeRing := chunks 50 (bytes b 624 1024)
  ownerCursor := byte b 1024
  feeCursor := byte b 1025
  ownerPaidNonce := leValue (bytes b 1032 1040)
  feePaidNonce := leValue (bytes b 1040 1048)
  revision := leValue (bytes b 1048 1056)
  ownerMaturitySlot := leValue (bytes b 1056 1064)
  feeMaturitySlot := leValue (bytes b 1064 1072)
  lookupTable := bytes b 1072 1104

/-- `decode_with_role` (accounts.rs:1087): a role other than 1 or 2, or bytes that fail
    `LayoutOk` for the magic of the role, are refused with `InvalidAccountData`; otherwise the
    fields. -/
def decode (role : Nat) (b : List Nat) : Except Nat Bucket :=
  match magicOf role with
  | some mg => if LayoutOk mg role b then .ok (fields b) else .error IAD
  | none => .error IAD

end RealSpec.BucketCodecM
