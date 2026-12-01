/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `oracle/evidence.rs`

Hand specification of `oracle/evidence.rs` (programs/engine, program candidate edba36ea, engine
tree d8a4d29f): the classic feed's account layout (rows, membership records, module blocks), the
evidence record of a classic publication (accepted, refused, or a stale band), the snapshot's
agreement with the record, the dual and compact descriptors, the oldest contributor ring slot, the
live depth, and the embedded converter (its block, its degraded publication and its leg). Plain
Lean on natural numbers; a byte string is a list of byte values, `l[i]!` its byte `i`.

A hand-written model: `Interface.OracleEvidence` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.OracleEvidence

/-! ## Codes and readers -/

/-- `InvalidInstructionData`, the refusal of the checked readers, read as `2^32 + 1`. -/
def INVALID_INSTRUCTION_DATA : Nat := 2 ^ 32 + 1
/-- `InvalidAccountData` (`caps::bad`), read as `2^32 + 2`. -/
def INVALID_ACCOUNT_DATA : Nat := 2 ^ 32 + 2
/-- `ColadaError::OrderStalePrice` (error.rs:79), as `EngineError::Custom(111)`. -/
def ORDER_STALE_PRICE : Nat := 111

/-- The little-endian value of a list of byte values, first byte least significant. -/
def leValue : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leValue bs

/-- The little-endian value of the `n` bytes at `off`. -/
def le (l : List Nat) (off n : Nat) : Nat := leValue ((l.drop off).take n)

/-- A 64-bit pattern read as an `i64`. -/
def toI64 (u : Nat) : Int := if u < 2 ^ 63 then (u : Int) else (u : Int) - 2 ^ 64

/-- The `i64` at `off` (`caps::i64a`). -/
def sle (l : List Nat) (off : Nat) : Int := toI64 (le l off 8)

/-- `a - b` does not leave `i64` (`i64::checked_sub` returns `Some`). -/
def subOk (a b : Int) : Bool := decide (-2 ^ 63 ≤ a - b) && decide (a - b < 2 ^ 63)

/-- The number of the 64 low bits of `n` that are 1 (`u64::count_ones`). -/
def ones64 (n : Nat) : Nat := ((List.range 64).filter (fun i => n.testBit i)).length

/-- The bytes `MIMIRRNG` that open a ring. -/
def RING_MAGIC : List Nat := [77, 73, 77, 73, 82, 82, 78, 71]
/-- The bytes `MIMIRSNP` that open a snapshot. -/
def SNAPSHOT_MAGIC : List Nat := [77, 73, 77, 73, 82, 83, 78, 80]

/-! ## Offsets (`a2`, evidence.rs:17) -/

/-- `a2::ROWS`: the first row. -/
def ROWS : Nat := 1558
/-- `a2::ROW_LEN`. -/
def ROW_LEN : Nat := 944
/-- `a2::CONVERTER_FIXED`: the converter block before its rows. -/
def CONVERTER_FIXED : Nat := 1797
/-- `a2::MODULE_LENS`: the module block length of each temporal kind 0 to 6. -/
def MODULE_LENS : List Nat := [0, 192, 256, 320, 1280, 1280, 0]
/-- `a2::H_N`: the header byte holding the count of rows. -/
def H_N : Nat := 649
/-- `a2::H_S`: the header byte holding the count of converter rows. -/
def H_S : Nat := 650
/-- `a2::PROOF + a2::P_CONVERTER + a2::EV_FLAGS`: the flag byte of the converter's evidence record.
    -/
def CONVERTER_EV_FLAGS : Nat := 776

/-- The evidence flag `a2::F_QUIET` (1). -/
def F_QUIET : Nat := 1
/-- The evidence flag `a2::F_SAMPLED` (2). -/
def F_SAMPLED : Nat := 2
/-- The evidence flag `a2::F_POINT` (4). -/
def F_POINT : Nat := 4
/-- The evidence flag `a2::F_SUPPORT` (8). -/
def F_SUPPORT : Nat := 8

/-! ## Descriptors -/

/-- `membership_len` (evidence.rs:222): 4 bytes for a derived binding (bit 1 of byte 15), otherwise
    4 plus 65 per member (`k`, byte 14). -/
def membershipLen (d : List Nat) : Nat :=
  if d[15]! &&& 2 ≠ 0 then 4 else 4 + 65 * d[14]!

/-- The tuple pattern of a dual descriptor (evidence.rs:160): bytes 12, 13, 2 (`D_E`) and 14
    (`D_K`) are `(2,0,7,4)`, `(3,0,7,3)`, `(3,0,9,3)`, `(3,1,8,4)` or `(3,1,10,4)`. -/
def dualShape (a b e k : Nat) : Bool :=
  (a == 2 && b == 0 && e == 7 && k == 4) || (a == 3 && b == 0 && (e == 7 || e == 9) && k == 3) ||
    (a == 3 && b == 1 && (e == 8 || e == 10) && k == 4)

/-- `dual_descriptor` (evidence.rs:156): not dual (`false`) unless byte 3 (`D_TEMPORAL`) is 6;
    then dual (`true`) exactly when the descriptor has 16 bytes, the u16 at 0 is 1, byte 10
    (`D_MODE`) is 2, bytes 11 (`D_SYSVAR`) and 15 (`D_BINDING`) are 1, bytes 4 to 9 are 0 and
    `dualShape` holds; otherwise refused with `InvalidAccountData`. -/
def dualDescriptor (d : List Nat) : Except Nat Bool :=
  if ¬ (3 < d.length ∧ d[3]! = 6) then .ok false
  else if d.length = 16 ∧ le d 0 2 = 1 ∧ d[10]! = 2 ∧ d[11]! = 1 ∧ d[15]! = 1 ∧
      (d.drop 4).take 6 = [0, 0, 0, 0, 0, 0] ∧ dualShape d[12]! d[13]! d[2]! d[14]! = true then
    .ok true
  else .error INVALID_ACCOUNT_DATA

/-- `compact_dlmm_descriptor` (evidence.rs:165): 16 bytes, bytes 0 and 1 zero, byte 3 and byte 10
    are 5, bytes 11 and 15 are 1, and bytes 12, 13, 2, 14 are `(3,0,6,3)` or `(3,1,7,4)`. -/
def compactDlmm (d : List Nat) : Bool :=
  decide (d.length = 16) && decide (d.take 2 = [0, 0]) && d[3]! == 5 &&
      d[10]! == 5 && d[11]! == 1 &&
    d[15]! == 1 &&
    ((d[12]! == 3 && d[13]! == 0 && d[2]! == 6 && d[14]! == 3) ||
      (d[12]! == 3 && d[13]! == 1 && d[2]! == 7 && d[14]! == 4))

/-- The tuple a dual feed's legs must have (evidence.rs:176): a point dual has 4 entries `1, 2, t,
    2` with `t` 1 or 2 (or 3 when byte 12 of the descriptor is 3); a dual without point is
    `1,1,0,1`; a single point is `0,2,0,2`, a single interval `0,3,0,3`. -/
def tupleValid (d tuple : List Nat) (dual point : Bool) : Bool :=
  if dual then
    if point then
      decide (tuple.length = 4) && tuple[0]! == 1 && tuple[1]! == 2 && tuple[3]! == 2 &&
        (tuple[2]! == 1 || tuple[2]! == 2 || (d[12]! == 3 && tuple[2]! == 3))
    else decide (tuple = [1, 1, 0, 1])
  else if point then decide (tuple = [0, 2, 0, 2]) else decide (tuple = [0, 3, 0, 3])

/-- `dual_decision` (evidence.rs:171): the dual descriptor's refusal, if any; then the point flag
    (bit 2 of the record's flag byte 7), refused with `InvalidAccountData` when the tuple is not the
    one of `tupleValid`, or when a dual's flag byte is not exactly `F_POINT` (point) or `F_SUPPORT`.
    -/
def dualDecision (d tuple ev : List Nat) : Except Nat Bool :=
  match dualDescriptor d with
  | .error c => .error c
  | .ok dual =>
    let point := ev[7]! &&& F_POINT ≠ 0
    if ¬ tupleValid d tuple dual point ∨ (dual ∧ ev[7]! ≠ (if point then F_POINT else F_SUPPORT))
    then .error INVALID_ACCOUNT_DATA else .ok point

/-! ## The evidence record (80 bytes) and the snapshot -/

/-- Refusal 1 (evidence.rs:191): a native quiet flag (bits 4 to 7 of the flags) other than
    `F_NATIVE_QUIET`, or without support, or with a quiet age bound of 0 or less, or a support end
    `fin` more than that bound before `now` (or too far from it for `i64`). -/
def nativeQuietBad (flags : Nat) (now fin maxQuiet : Int) : Bool :=
  decide (flags >>> 4 ≠ 0) && (decide (flags >>> 4 ≠ 1) || decide (flags &&& F_SUPPORT = 0) ||
    decide (maxQuiet ≤ 0) || !subOk now fin || decide (now - fin > maxQuiet))

/-- Refusal 9: a point that is also sampled or quiet, whose oldest ring slot is not the current
    slot, or without a floor. -/
def pointBad (flags ring nowSlot floor : Nat) : Bool :=
  decide (flags &&& F_POINT ≠ 0) && (decide (flags &&& (F_SAMPLED ||| F_QUIET) ≠ 0) ||
    decide (ring ≠ nowSlot) || decide (floor = 0))

/-- Refusal 10: a sampled record whose support ended more than 60 s before `now` or after it. -/
def sampledBad (flags : Nat) (now fin : Int) : Bool :=
  decide (flags &&& F_SAMPLED ≠ 0) &&
    (!subOk now fin || !(decide (0 ≤ now - fin) && decide (now - fin ≤ 60)))

/-- Refusal 11: a quiet record whose quiet window ends (i64 at 24) or last moved (i64 at 16) after
    `now`, or whose end slot (u64 at 32) is after the current slot or more than `maxAge` before it.
    -/
def quietBad (ev : List Nat) (flags : Nat) (now : Int) (nowSlot maxAge : Nat) : Bool :=
  decide (flags &&& F_QUIET ≠ 0) && (decide (sle ev 24 > now) || decide (sle ev 16 > now) ||
    decide (le ev 32 8 > nowSlot) || decide (nowSlot - le ev 32 8 > maxAge))

/-- Refusal 12: sampled or point without a floor. -/
def floorMissing (flags floor : Nat) : Bool :=
  decide (flags &&& (F_SAMPLED ||| F_POINT) ≠ 0) && decide (floor = 0)

/-- Refusal 13: a floor without sampled, point or support, unless the flags are 0, the snapshot's
    source (byte 107) is 1 or 2 and its floor (u128 at 456) is this floor. -/
def floorUnbacked (snap : List Nat) (flags floor : Nat) : Bool :=
  decide (floor ≠ 0) && decide (flags &&& (F_SAMPLED ||| F_POINT ||| F_SUPPORT) = 0) &&
    !(decide (flags = 0) && (snap[107]! == 1 || snap[107]! == 2) && decide (floor = le snap 456 16))

/-- Refusal 14: sampled or quiet without support. -/
def bandUnsupported (flags : Nat) : Bool :=
  decide (flags &&& (F_SAMPLED ||| F_QUIET) ≠ 0) && decide (flags &&& F_SUPPORT = 0)

/-- Refusal 15: a support that ends after `now` or lasts less than 120 s (or whose length is too
    large for `i64`). -/
def supportBad (flags : Nat) (start fin now : Int) : Bool :=
  decide (flags &&& F_SUPPORT ≠ 0) &&
    (decide (fin > now) || !subOk fin start || decide (fin - start < 120))

/-- Refusal 16: without support, a start or an end not 0. -/
def spanUnsupported (flags : Nat) (start fin : Int) : Bool :=
  decide (flags &&& F_SUPPORT = 0) && (decide (start ≠ 0) || decide (fin ≠ 0))

/-- The sixteen refusals of `evidence` (evidence.rs:191), in order, on the record `ev` and the
    snapshot `snap`; flags = byte 7, `k` = byte 3, the effective count = byte 4, the configured
    count = byte 2, the oldest ring slot = u64 at 8, the floor = u128 at 64, the support start and
    end = i64 at 48 and 56: 1. `nativeQuietBad`; 2. bytes 46, 47 not zero; 3.–5. the counts are not
    `0 < effective ≤ k ≤ configured`; 6.–8. the oldest ring slot is 0, after the current slot, or
    more than `maxAge` before it; 9.–16. `pointBad`, `sampledBad`, `quietBad`, `floorMissing`,
    `floorUnbacked`, `bandUnsupported`, `supportBad`, `spanUnsupported`. -/
def refusals (ev snap : List Nat) (nowSlot : Nat) (now : Int) (maxAge : Nat) (maxQuiet : Int) :
    List Bool :=
  let flags := ev[7]!; let k := ev[3]!; let eff := ev[4]!
  let ring := le ev 8 8; let floor := le ev 64 16
  let start := sle ev 48; let fin := sle ev 56
  [ nativeQuietBad flags now fin maxQuiet, decide (le ev 46 2 ≠ 0),
    decide (eff = 0), decide (eff > k), decide (k > ev[2]!),
    decide (ring = 0), decide (ring > nowSlot), decide (nowSlot - ring > maxAge),
    pointBad flags ring nowSlot floor, sampledBad flags now fin,
        quietBad ev flags now nowSlot maxAge,
    floorMissing flags floor, floorUnbacked snap flags floor, bandUnsupported flags,
    supportBad flags start fin now, spanUnsupported flags start fin ]

/-- The stale band of `evidence` (evidence.rs:202): a sampled record whose band (u16 at 42) or close
    (u16 at 44) is above `maxConf`, or a quiet record whose quiet band (u16 at 40) is above it. -/
def staleBand (ev : List Nat) (flags maxConf : Nat) : Bool :=
  (decide (flags &&& F_SAMPLED ≠ 0) && decide (max (le ev 42 2) (le ev 44 2) > maxConf)) ||
    (decide (flags &&& F_QUIET ≠ 0) && decide (le ev 40 2 > maxConf))

/-- The support `evidence` returns (`span`, caps.rs:80): the point tag `(2^32-1, 2^32-1)` for a
    point, the support's start and end for a supported record when both fit `u32` (otherwise
    `InvalidAccountData`), and none otherwise. -/
def supportOf (ev : List Nat) : Except Nat (Option (Nat × Nat)) :=
  if ev[7]! &&& F_POINT ≠ 0 then .ok (some (2 ^ 32 - 1, 2 ^ 32 - 1))
  else if ev[7]! &&& F_SUPPORT ≠ 0 then
    if 0 ≤ sle ev 48 ∧ sle ev 48 < 2 ^ 32 ∧ 0 ≤ sle ev 56 ∧ sle ev 56 < 2 ^ 32 then
      .ok (some ((sle ev 48).toNat, (sle ev 56).toNat))
    else .error INVALID_ACCOUNT_DATA
  else .ok none

/-- `evidence` (evidence.rs:186): refused with `InvalidAccountData` when one of the sixteen
    `refusals` holds; otherwise refused with `OrderStalePrice` on a stale band; otherwise the floor
    (none when 0) and `supportOf`. -/
def evidence (ev snap : List Nat) (nowSlot : Nat) (now : Int) (maxAge maxConf : Nat)
    (maxQuiet : Int) : Except Nat (Option Nat × Option (Nat × Nat)) :=
  if (refusals ev snap nowSlot now maxAge maxQuiet).any id then .error INVALID_ACCOUNT_DATA
  else if staleBand ev ev[7]! maxConf then .error ORDER_STALE_PRICE
  else match supportOf ev with
    | .error c => .error c
    | .ok sup => .ok (if le ev 64 16 = 0 then none else some (le ev 64 16), sup)

/-- Refusal 1 of `snapshot_matches`: a converter's snapshot of source kind 7 (point). -/
def converterPoint (src : Nat) (converter : Bool) : Bool := converter && src == 7

/-- Refusal 2: the snapshot's floor `sFloor` (u128 at 456) differs from the record's `evFloor`
    (u128 at 64), checked for a converter, a snapshot of source kind 6 (sampled) or 7 (point), or a
    record with a floor. -/
def floorDiffers (src evFloor sFloor : Nat) (converter : Bool) : Bool :=
  (converter || src == 6 || src == 7 || decide (evFloor ≠ 0)) && decide (sFloor ≠ evFloor)

/-- Refusal 10: outside a converter, a snapshot of source kind 6 without the sampled flag, or the
    flag without kind 6. -/
def sampledDiffers (src flags : Nat) (converter : Bool) : Bool :=
  !converter && (src == 6) != decide (flags &&& F_SAMPLED ≠ 0)

/-- Refusal 11: a snapshot of source kind 7 without the point flag, or the flag without kind 7. -/
def pointDiffers (src flags : Nat) : Bool := (src == 7) != decide (flags &&& F_POINT ≠ 0)

/-- The fourteen refusals of `snapshot_matches` (evidence.rs:209), in order: a converter's point
    snapshot; a floor that differs from the record's when the snapshot is a converter's, sampled or
    point, or the record has a floor; another revision or slot; counts, venues or correlations that
    differ from the record's; more attackers than effective sources; a sampled snapshot without the
    sampled flag or the reverse (except for a converter); a point snapshot without the point flag or
    the reverse; a lower bound of 0, above the price, or a price above the upper bound. -/
def snapshotRefusals (s ev : List Nat) (revision slot : Nat) (converter : Bool) : List Bool :=
  let src := s[107]!
  [ converterPoint src converter,
    floorDiffers src (le ev 64 16) (le s 456 16) converter,
    decide (le s 96 8 ≠ revision), decide (le s 116 8 ≠ slot),
    decide (s[252]! ≠ ev[3]!), decide (s[429]! ≠ ev[4]!), decide (s[253]! ≠ ev[5]!),
    decide (s[254]! ≠ ev[6]!), decide (s[428]! > ev[4]!),
    sampledDiffers src ev[7]! converter, pointDiffers src ev[7]!,
    decide (le s 216 16 = 0), decide (le s 216 16 > le s 200 16),
        decide (le s 200 16 > le s 232 16) ]

/-- `snapshot_matches` (evidence.rs:209): accepted exactly when no refusal holds, else
    `InvalidAccountData`. -/
def snapshotMatches (s ev : List Nat) (revision slot : Nat) (converter : Bool) : Except Nat Unit :=
  if (snapshotRefusals s ev revision slot converter).any id
      then .error INVALID_ACCOUNT_DATA else .ok ()

/-! ## The embedded converter -/

/-- `classic_converter_at` (evidence.rs:294): refused (`InvalidAccountData`) when the account has
    no byte 650 (`H_S`) or it is 0; otherwise the start of the converter block, after the rows:
    `1558 + 944 · n`, `n` = byte 649 (`H_N`). -/
def classicConverterAt (x : List Nat) : Except Nat Nat :=
  if x.length ≤ H_S ∨ x[H_S]! = 0 then .error INVALID_ACCOUNT_DATA
      else .ok (ROWS + ROW_LEN * x[H_N]!)

/-- A `ClassicConverter` (evidence.rs:150) read as numbers. -/
structure Converter where
  feed : List Nat
  revision : Nat
  slot : Nat
  validUntil : Nat
  lower : Nat
  upper : Nat
  floor : Nat
  support : Option (Nat × Nat)
deriving DecidableEq

/-- The seventeen refusals of `degraded_converter` (evidence.rs:353), in order, on the account `x`,
    the converter block at `c` and its snapshot `cs` (512 bytes at `c + 1285`). -/
def degradedRefusals (x : List Nat) (c : Nat) (cs feed : List Nat)
    (publicationSlot carriedSlot maxAge : Nat)
    (quoteMint : List Nat) : List Bool :=
  let cfeed := (x.drop (c + 16)).take 32
  let cslot := le cs 116 8
  [ decide (cs.take 8 ≠ SNAPSHOT_MAGIC), decide (cfeed = List.replicate 32 0),
      decide (cfeed ≠ feed),
    decide ((cs.drop 16).take 32 ≠ cfeed), decide (cs[104]! ≠ 0), decide (cs[107]! = 7),
    decide (le cs 96 8 = 0), decide (cslot > publicationSlot),
        decide (carriedSlot - cslot > maxAge),
    decide (le cs 164 8 > cslot), decide (le x (c + 701) 8 < le cs 164 8),
        decide (le cs 124 8 < cslot),
    decide (le cs 456 16 = 0), decide ((x.drop (c + 80)).take 32 ≠ quoteMint),
    decide (le cs 216 16 = 0), decide (le cs 216 16 > le cs 200 16),
        decide (le cs 200 16 > le cs 232 16) ]

/-- `degraded_converter` (evidence.rs:346): the converter's own last fresh publication. Refused with
    `InvalidAccountData` when the account has no converter block, no 512-byte converter snapshot at
    `c + 1285`, or one of `degradedRefusals` holds; otherwise the converter of feed bytes
    `c + 16 .. c + 48`, with the snapshot's revision (u64 at 96), slot (116), valid-until slot
    (124), lower (u128 at 216) and upper (232) bounds, floor (456), and no support. -/
def degradedConverter (x feed : List Nat) (publicationSlot carriedSlot maxAge : Nat)
    (quoteMint : List Nat) : Except Nat Converter :=
  match classicConverterAt x with
  | .error e => .error e
  | .ok c =>
    if x.length < c + 1285 + 512 then .error INVALID_ACCOUNT_DATA
    else
      let cs := (x.drop (c + 1285)).take 512
      if (degradedRefusals x c cs feed publicationSlot carriedSlot maxAge quoteMint).any id then
        .error INVALID_ACCOUNT_DATA
      else .ok { feed := (x.drop (c + 16)).take 32, revision := le cs 96 8, slot := le cs 116 8,
                 validUntil := le cs 124 8, lower := le cs 216 16, upper := le cs 232 16,
                 floor := le cs 456 16, support := none }

/-- `ConverterRefusal` (evidence.rs:312). -/
inductive Refusal where
  | account
  | price
deriving DecidableEq

/-- A `ConverterLeg` (evidence.rs:301) read as numbers. -/
structure Leg where
  point : Nat
  cap : Nat
  configRevision : Nat
  publishTime : Int
  confidenceBps : Nat
  dispersionBps : Nat
  economicFloor : Bool
deriving DecidableEq

/-- `sampled_caps(floor).0` (caps.rs:39): `floor · 1000` saturated at `2^128 - 1`, over 10,000. -/
def sampledPositionCap (floor : Nat) : Nat := min (floor * 1000) (2 ^ 128 - 1) / 10000

/-- `classic_converter_leg` (evidence.rs:318): `Account` when the account has no converter block,
    no 325-byte configuration at its start or no 512-byte snapshot at `+1285`; `Price` when the
    converter's lower bound is 0 or the snapshot price (u128 at 200) is outside the converter's
    bounds; otherwise that price, the cap (`2^128 - 1` for a live point, else the sampled position
    cap of the converter's floor), the configuration revision (u64 at 304), the snapshot's publish
    time (i64 at 132), confidence (u16 at 248) and dispersion (u16 at 250), and the economic-floor
    flag: the snapshot's source is 1 or 2 and the converter's evidence flag byte is 0. -/
def classicConverterLeg (x : List Nat) (conv : Converter) (livePoint : Bool) : Except Refusal Leg :=
  match classicConverterAt x with
  | .error _ => .error .account
  | .ok base =>
    if x.length < base + 325 then .error .account
    else if x.length < base + 1285 + 512 then .error .account
    else
      let cs := (x.drop (base + 1285)).take 512
      let point := le cs 200 16
      if conv.lower = 0 ∨ conv.lower > point ∨ point > conv.upper then .error .price
      else .ok { point := point,
                 cap := if livePoint then 2 ^ 128 - 1 else sampledPositionCap conv.floor,
                 configRevision := le ((x.drop base).take 325) 304 8,
                 publishTime := sle cs 132, confidenceBps := le cs 248 2,
                     dispersionBps := le cs 250 2,
                 economicFloor := (cs[107]! == 1 || cs[107]! == 2) && x[CONVERTER_EV_FLAGS]! == 0 }

/-! ## Rings: the oldest contributor slot and the live depth -/

/-- One row of `contributor_ring_slot` (evidence.rs:258): the ring of the row at `o` (bytes
    `o + 400 .. o + 944`); its newest slot (u64 at 64) lowers `all`; its contributor bit is
    `2^i` for its index `i` (byte 48) below 64, else 0. A row whose bit is not in the mask is
    skipped; otherwise refused (`InvalidAccountData`) when the bit was already seen, the ring does
    not open with `MIMIRRNG`, or its newest slot is 0 or after `nowSlot`; else the bit is added to
    `seen` and the newest slot lowers `oldest`. A refusal is projected to its error code alone:
    the Rust has already lowered `all` (`*all=(*all).min(newest)`, evidence.rs:387 at program
    commit 5b65de6c), so the refused call returns `seen` and `oldest` unchanged and `all` as
    `min all newest`; the theorem the census row of `contributor_ring_slot_row` cites states
    these three values on the refusal branch (`seen' = seen ∧ oldest' = oldest ∧
    all' = min all newest`). -/
def ringSlotStep (x : List Nat) (mask nowSlot : Nat) (st : Nat × Nat × Nat) (o : Nat) :
    Except Nat (Nat × Nat × Nat) :=
  let ring := (x.drop (o + 400)).take 544
  let newest := le ring 64 8
  let all := min st.2.1 newest
  let bit := if ring[48]! < 64 then 2 ^ ring[48]! else 0
  if mask &&& bit = 0 then .ok (st.1, all, st.2.2)
  else if st.1 &&& bit ≠ 0 ∨ ring.take 8 ≠ RING_MAGIC ∨ newest = 0 ∨ newest > nowSlot then
    .error INVALID_ACCOUNT_DATA
  else .ok (st.1 ||| bit, all, min st.2.2 newest)

/-- `contributor_ring_slot` (evidence.rs:255) over the row offsets `rows` (the first `n` rows of
    the geometry): `InvalidInstructionData` when the snapshot has no u64 at 294 (the source mask);
    otherwise the rows in order by `ringSlotStep` from nothing seen and both slots at `2^64 - 1`;
    then refused when the mask is 0, the bits seen are not the mask, or their number is not the
    snapshot's source count (byte 252); else the oldest newest slot over all rows and over the
    contributors. -/
def contributorRingSlot (x : List Nat) (rows : List Nat) (s : List Nat) (nowSlot : Nat) :
    Except Nat (Nat × Nat) :=
  if s.length < 302 then .error INVALID_INSTRUCTION_DATA
  else
    let mask := le s 294 8
    match rows.foldlM (ringSlotStep x mask nowSlot) (0, 2 ^ 64 - 1, 2 ^ 64 - 1) with
    | .error c => .error c
    | .ok (seen, all, oldest) =>
      if mask = 0 ∨ seen ≠ mask ∨ ones64 seen ≠ s[252]! then .error INVALID_ACCOUNT_DATA
      else .ok (all, oldest)

/-- One row of `classic_live_depth` (evidence.rs:278): refused when the ring's index (byte 48) is
    64 or more; skipped when its bit is not in the mask; otherwise refused when the bit was seen,
    the ring does not open with `MIMIRRNG`, its newest slot (u64 at 64) is not `slot` or its value
    (u128 at 112) is 0; else the bit is added and the value lowers the depth. -/
def depthStep (x : List Nat) (mask slot : Nat) (st : Nat × Nat)
    (o : Nat) : Except Nat (Nat × Nat) :=
  let ring := (x.drop (o + 400)).take 544
  if 64 ≤ ring[48]! then .error INVALID_ACCOUNT_DATA
  else
    let bit := 2 ^ ring[48]!
    if mask &&& bit = 0 then .ok st
    else if st.1 &&& bit ≠ 0 ∨ ring.take 8 ≠ RING_MAGIC ∨
        le ring 64 8 ≠ slot ∨ le ring 112 16 = 0 then
      .error INVALID_ACCOUNT_DATA
    else .ok (st.1 ||| bit, min st.2 (le ring 112 16))

/-! ## The layout -/

/-- The start of row `r` of a feed with `n` rows (`layout`, evidence.rs:229): `1558 + 944 r` for the
    feed's rows, then the converter's rows after its 1797-byte fixed block. -/
def rowStart (n r : Nat) : Nat :=
  if r < n then ROWS + ROW_LEN * r else ROWS + ROW_LEN * n + CONVERTER_FIXED + ROW_LEN * (r - n)

/-- The end of the rows (`rows_end`, evidence.rs:228): where the membership records start. -/
def rowsEnd (n s : Nat) : Nat :=
  ROWS + ROW_LEN * n + (if 0 < s then CONVERTER_FIXED + ROW_LEN * s else 0)

/-- The per-row facts `layout` gathers: the member count of each row, its membership record's
    offset, the cursor, whether a row reads the sysvar, the number of externals. -/
structure Acc where
  ks : List Nat
  members : List Nat
  cursor : Nat
  sysvar : Bool
  externals : Nat
deriving DecidableEq

/-- The descriptor checks of evidence.rs:234: `k` (byte 14) in 1 to 8, sysvar flag (byte 11) at
    most 1, binding (byte 15) at most 3, a nonzero external count (byte 2), mode (byte 10) and
    temporal kind (byte 3) at most 6. -/
def descriptorOk (d : List Nat) : Bool :=
  decide (1 ≤ d[14]!) && decide (d[14]! ≤ 8) && decide (d[11]! ≤ 1) && decide (d[15]! ≤ 3) &&
    decide (d[2]! ≠ 0) && decide (d[10]! ≤ 6) && decide (d[3]! ≤ 6)

/-- The membership record checks of evidence.rs:240: it repeats `k` and the low bit of the binding,
    byte 2 is at most 1, byte 3 says whether the binding is derived, and for a member list each
    member's flag (byte `68 + 65 i`) is at most 1. -/
def recordOk (d rec : List Nat) : Bool :=
  let derived := d[15]! &&& 2 ≠ 0
  rec[0]! == d[14]! && rec[1]! == (d[15]! &&& 1) && decide (rec[2]! ≤ 1) &&
    rec[3]! == (if derived then 1 else 0) &&
    (decide derived || !((List.range d[14]!).any (fun i => decide (rec[68 + 65 * i]! > 1))))

/-- The second loop of `layout` (evidence.rs:231), one row: its 16-byte descriptor at `rowStart`
    (refused when the account is shorter), the descriptor checks, a compact DLMM descriptor when
    byte 12 is 3 and the mode is 5, the dual descriptor (a dual row only as the single row of a
    one-row feed), and its membership record at the cursor (`membershipLen` bytes, refused when the
    account is shorter, and `recordOk`). -/
def rowStep (x : List Nat) (n : Nat) (a : Acc) (r : Nat) : Except Nat Acc :=
  let o := rowStart n r
  if x.length < o + 16 then .error INVALID_ACCOUNT_DATA
  else
    let d := (x.drop o).take 16
    if !descriptorOk d then .error INVALID_ACCOUNT_DATA
    else if d[12]! = 3 ∧ d[10]! = 5 ∧ compactDlmm d = false then .error INVALID_ACCOUNT_DATA
    else match dualDescriptor d with
      | .error c => .error c
      | .ok dual =>
        if dual ∧ (n ≤ r ∨ n ≠ 1) then .error INVALID_ACCOUNT_DATA
        else if x.length < a.cursor + membershipLen d then .error INVALID_ACCOUNT_DATA
        else if !recordOk d ((x.drop a.cursor).take (membershipLen d))
            then .error INVALID_ACCOUNT_DATA
        else .ok { ks := a.ks ++ [d[14]!], members := a.members ++ [a.cursor],
                   cursor := a.cursor + membershipLen d, sysvar := a.sysvar || d[11]! == 1,
                   externals := a.externals + d[2]! }

/-- The third loop of `layout` (evidence.rs:243), one row: the module block of the row's temporal
    kind (byte 3) has the length of `MODULE_LENS` (u16 at 8), an offset (u32 at 4) that is 0 exactly
    when the length is 0, and otherwise starts at the cursor; the cursor moves past it. -/
def moduleStep (x : List Nat) (n : Nat) (cursor : Nat) (r : Nat) : Except Nat Nat :=
  let d := (x.drop (rowStart n r)).take 16
  let off := le d 4 4; let len := le d 8 2
  if len ≠ MODULE_LENS[d[3]!]! ∨ decide (len = 0) ≠ decide (off = 0) ∨ (len ≠ 0 ∧ off ≠ cursor) then
    .error INVALID_ACCOUNT_DATA
  else .ok (cursor + len)

/-- A `Geometry` (evidence.rs:219) read as numbers. -/
structure Geom where
  rows : List (Nat × Nat)
  members : List Nat
  w : Nat
  converter : Nat
  sysvar : Bool
  externals : Nat
deriving DecidableEq

/-- `layout` (evidence.rs:225) of a feed with `n` rows and `s` converter rows: the rows' records
    from `rowsEnd` by `rowStep`, then their module blocks by `moduleStep`; refused unless the cursor
    then ends exactly at the end of the account. The geometry has, for each of the 10 slots, the
    row's start and member count (zero past `n + s`), the record offsets, `n + s`, the converter
    start `1558 + 944 n`, the sysvar flag and the number of externals. -/
def layout (x : List Nat) (n s : Nat) : Except Nat Geom :=
  match (List.range (n + s)).foldlM (rowStep x n) ⟨[], [], rowsEnd n s, false, 0⟩ with
  | .error c => .error c
  | .ok a =>
    match (List.range (n + s)).foldlM (moduleStep x n) a.cursor with
    | .error c => .error c
    | .ok cursor =>
      if cursor ≠ x.length then .error INVALID_ACCOUNT_DATA
      else .ok { rows := (List.range 10).map (fun r => if r < n + s
          then (rowStart n r, a.ks[r]!) else (0, 0)),
                 members := (List.range 10).map (fun r => if r < n + s then a.members[r]! else 0),
                 w := n + s, converter := ROWS + ROW_LEN * n, sysvar := a.sysvar,
                 externals := a.externals }

/-- `classic_live_depth` (evidence.rs:272): the layout of the account with `n` = byte 649 and `s` =
    byte 650 (its refusal, if any); then over the `n` rows from nothing seen and depth `2^128 - 1`
    by `depthStep`, with the mask (u64 at 294) and the slot (u64 at 116); refused when the mask is 0
    or the bits seen are not the mask; else the least value. -/
def classicLiveDepth (x : List Nat) : Except Nat Nat :=
  match layout x x[H_N]! x[H_S]! with
  | .error c => .error c
  | .ok _ =>
    let mask := le x 294 8
    match ((List.range x[H_N]!).map (rowStart x[H_N]!)).foldlM (depthStep x mask (le x 116 8))
        (0, 2 ^ 128 - 1) with
    | .error c => .error c
    | .ok (seen, depth) => if mask = 0 ∨ seen ≠ mask then .error INVALID_ACCOUNT_DATA else .ok depth

end RealSpec.OracleEvidence
