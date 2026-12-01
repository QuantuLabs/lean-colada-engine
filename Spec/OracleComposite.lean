/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `oracle/composite.rs`

Hand specification of `oracle/composite.rs` (program candidate edba36ea, engine tree d8a4d29f):
the composite account layout and its two row offsets, the checked readers, the degraded class,
the component span, the snapshot age, the converter feed id, the identity bytes, the notice
kind and the joint-observation facts. Byte values and integers only, nothing extracted.

A hand-written model: `Interface.OracleComposite` states the equality of the extracted functions
with it.
-/

@[expose] public section

namespace RealSpec.OracleComposite

/-- `EngineError::InvalidAccountData`, a built-in variant, read as `2^32 + 2`: the code of every
    refusal of this file. -/
def BAD : Nat := 2 ^ 32 + 2

/-- The little-endian value of a byte list: the first byte is the least significant. -/
def leValue : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leValue bs

/-- The `n` bytes at `off` (fewer when the data ends first). -/
def bytes (x : List Nat) (off n : Nat) : List Nat := (x.drop off).take n

/-- The byte at `i`, 0 past the end. -/
def byte (x : List Nat) (i : Nat) : Nat := x.getD i 0

/-- A checked reader of the `n` bytes at `off` (`a32`, `u16a`, `u64a`, `u128a`,
    composite.rs:81-95): `f` of those bytes when they are inside the data, `InvalidAccountData`
    otherwise. -/
def readAt {V : Type} (f : List Nat → V) (x : List Nat) (off n : Nat) : Except Nat V :=
  if off + n ≤ x.length then .ok (f (bytes x off n)) else .error BAD

/-! ## Layout -/

/-- The region starts of a V1 composite account (`Layout`, composite.rs:30). -/
structure Layout where
  n : Nat
  s : Nat
  «prefix» : Nat
  cfc : Nat
  cfc_len : Nat
  header : Nat
  rows : Nat
  stride : Nat
  ring : Nat
  converter : Nat
deriving DecidableEq

/-- The layout of `n` components, converter count byte `s`, row stride `stride` and ring offset
    `ring`: generation prefix at `320 + 80n`, CFC image at `369 + 80n` of `229 + 80n` bytes, header
    at `598 + 160n`, rows at `670 + 160n`, converter after the `n` rows. -/
def mkLayout (n s stride ring : Nat) : Layout :=
  { n, s, «prefix» := 320 + 80 * n, cfc := 369 + 80 * n, cfc_len := 229 + 80 * n,
    header := 598 + 160 * n, rows := 670 + 160 * n, stride, ring,
    converter := 670 + 160 * n + stride * n }

/-- `layout` (composite.rs:43). Refused (`InvalidAccountData`) when the account has no byte 109,
    when its component count `n` (byte 109) is not 1 to 5, when the 32 header bytes at
    `598 + 160n` are not inside the account, and when the header's version byte (header byte 29)
    is neither 0 nor 1. Version 0 has the row stride 1,145 and the ring offset 601, version 1 has
    1,589 and 1,045; `s` is header byte 27. -/
def layout (x : List Nat) : Except Nat Layout :=
  if x.length ≤ 109 then .error BAD
  else if byte x 109 < 1 ∨ 5 < byte x 109 then .error BAD
  else if x.length < 598 + 160 * byte x 109 + 32 then .error BAD
  else if byte x (598 + 160 * byte x 109 + 29) = 0 then
    .ok (mkLayout (byte x 109) (byte x (598 + 160 * byte x 109 + 27)) 1145 601)
  else if byte x (598 + 160 * byte x 109 + 29) = 1 then
    .ok (mkLayout (byte x 109) (byte x (598 + 160 * byte x 109 + 27)) 1589 1045)
  else .error BAD

/-- `Layout::row` (composite.rs:33): component row `r < n` at `rows + stride·r`, converter row
    `r ≥ n` at `converter + 1,797 + 944·(r − n)`. -/
def row (l : Layout) (r : Nat) : Nat :=
  if r < l.n then l.rows + l.stride * r else l.converter + 1797 + 944 * (r - l.n)

/-- `Layout::ring_at` (composite.rs:37): the row start plus the ring offset, `ring` for a
    component row and 400 for a converter row. -/
def ringAt (l : Layout) (r : Nat) : Nat :=
  row l r + (if r < l.n then l.ring else 400)

/-- `membership_len` (composite.rs:56): 4 when bit 1 of byte 15 is set, else `4 + 65·d[14]`. -/
def membershipLen (d : List Nat) : Nat :=
  if byte d 15 &&& 2 ≠ 0 then 4 else 4 + 65 * byte d 14

/-! ## Degraded class -/

/-- The 8 bytes `MIMIRCSP`. -/
def CSP_MAGIC : List Nat := [77, 73, 77, 73, 82, 67, 83, 80]

/-- `is_csp` (composite.rs:179): the account starts with `MIMIRCSP`. -/
def isCsp (x : List Nat) : Bool := decide (x.take 8 = CSP_MAGIC)

/-- The header test of `classify_degraded` before its length test: `MIMIRCSP`, then the u16
    values 0 at 8 and 720 at 10. -/
def cspHeader (d : List Nat) : Prop :=
  d.take 8 = CSP_MAGIC ∧ 12 ≤ d.length ∧ leValue (bytes d 8 2) = 0 ∧ leValue (bytes d 10 2) = 720

instance (d : List Nat) : Decidable (cspHeader d) := by unfold cspHeader; infer_instance

/-- The (1, 5) carry condition of `classify_degraded`: the u16 at 316 has no bit outside the
    mask 0x039f (`!0x039f` is 0xfc60 on 16 bits), byte 318 is non-zero, byte 319 is 0 or 2, and the
    32 bytes at 216 are zero. -/
def carryOk (d : List Nat) : Prop :=
  leValue (bytes d 316 2) &&& 0xfc60 = 0 ∧ byte d 318 ≠ 0 ∧ (byte d 319 = 0 ∨ byte d 319 = 2) ∧
    bytes d 216 32 = List.replicate 32 0

instance (d : List Nat) : Decidable (carryOk d) := by unfold carryOk; infer_instance

/-- The (1, 5) class: 2 when byte 319 is 2, when the u64 at 152 is zero, or when one of the u128
    at 168, 184 and 200 is zero; else 1. -/
def carryClass (d : List Nat) : Nat :=
  if byte d 319 = 2 ∨ leValue (bytes d 152 8) = 0 ∨ leValue (bytes d 168 16) = 0 ∨
      leValue (bytes d 184 16) = 0 ∨ leValue (bytes d 200 16) = 0 then 2 else 1

/-- `classify_degraded` (composite.rs:98) on an account that has a byte 109 or fails the header
    test. Refused (`InvalidAccountData`) unless the header test passes and the account holds the
    `320 + 80n` bytes of its `n` (byte 109) components. Then the pair (byte 104, byte 105) decides:
    (0, 4) with the 6 bytes at 314 zero is class 0; (1, 5) with the carry condition is
    `carryClass`; anything else is refused. -/
def classifyDegraded (d : List Nat) : Except Nat Nat :=
  if ¬ (cspHeader d ∧ 320 + 80 * byte d 109 ≤ d.length) then .error BAD
  else if byte d 104 = 0 ∧ byte d 105 = 4 ∧ bytes d 314 6 = List.replicate 6 0 then .ok 0
  else if byte d 104 = 1 ∧ byte d 105 = 5 ∧ carryOk d then .ok (carryClass d)
  else .error BAD

/-! ## Component span and snapshot age -/

/-- The snapshot slot of component `i`: the u64 at `360 + 80i` (component `i` at `320 + 80i`,
    its slot 40 bytes in). -/
def slotAt (csp : List Nat) (i : Nat) : Nat := leValue (bytes csp (360 + 80 * i) 8)

/-- The component slots read from component `i` on, `k` components left, with the running
    minimum and maximum: refused (`InvalidAccountData`) at the first slot outside the account,
    `none` at the first zero slot before that, else the minimum and maximum of all of them. -/
def slotScan (csp : List Nat) (i : Nat) : Nat → Nat → Nat → Except Nat (Option (Nat × Nat))
  | 0, mn, mx => .ok (some (mn, mx))
  | k + 1, mn, mx =>
    if csp.length < 360 + 80 * i + 8 then .error BAD
    else if slotAt csp i = 0 then .ok none
    else slotScan csp (i + 1) k (min mn (slotAt csp i)) (max mx (slotAt csp i))

/-- `component_span_ok` (composite.rs:115): the slots of the `count` components are read in
    order (`slotScan` from `u64::MAX` and 0); a zero slot gives `false`, a slot outside the account
    is refused; then `true` exactly when `count ≠ 0`, `oldest ≤ minimum`, `maximum ≤ published`,
    `maximum − minimum ≤ max_span`, `oldest ≤ published` and `published − oldest ≤ max_span`. -/
def componentSpanOk (csp : List Nat) (count oldest published maxSpan : Nat) : Except Nat Bool :=
  match slotScan csp 0 count (2 ^ 64 - 1) 0 with
  | .error e => .error e
  | .ok none => .ok false
  | .ok (some (mn, mx)) =>
    .ok (decide (count ≠ 0 ∧ oldest ≤ mn ∧ mx ≤ published ∧ mx - mn ≤ maxSpan ∧
      oldest ≤ published ∧ published - oldest ≤ maxSpan))

/-- `stored::age_bound_for` (stored.rs:58): the policy age, at most 2 slots for a live read
    (`LIVE_MAX_AGE_SLOTS`) and 8 for a voluntary stored read (`VOLUNTARY_STORED_MAX_AGE_SLOTS`). -/
def ageBound (policyAge : Nat) (live : Bool) : Nat := min policyAge (if live then 2 else 8)

/-- `stored::age_ok` (stored.rs:71): `oldest` non-zero, `oldest ≤ published ≤ slot`, and
    `slot − oldest` within the bound. -/
def ageOk (published oldest slot bound : Nat) : Prop :=
  oldest ≠ 0 ∧ oldest ≤ published ∧ published ≤ slot ∧ slot - oldest ≤ bound

instance (published oldest slot bound : Nat) : Decidable (ageOk published oldest slot bound) := by
  unfold ageOk; infer_instance

/-- `snapshot_age_ok` (composite.rs:137). `published` and `oldest` are the u64 at 112 and 136 of
    the snapshot (refused when the snapshot has fewer than 144 bytes); the CFC bounds are the u16
    at 120 (publication age) and 122 (component age) of the CFC image.
    * carried: refused when the CFC has fewer than 124 bytes; `true` exactly when the class is 1,
      both CFC bounds are non-zero, `0 < oldest ≤ published ≤ slot`, and the component span holds
      with the published end `min(published, oldest + span)` and the bound `span` (component age);
    * class 0: `true` exactly when `stored::age_ok` holds with the policy bound of the mode and the
      component span holds within `COMPOSITE_MAX_COMPONENT_SPAN_SLOTS` (2);
    * otherwise: refused when the CFC has fewer than 124 bytes; `true` exactly when both CFC bounds
      are non-zero, the publication is live (`age_ok(published, published, slot)` with the live
      bound) and within the publication age, `0 < oldest ≤ published`, `slot − oldest` is within
      the component age, and the component span holds within the component age. -/
def snapshotAgeOk (csp cfc : List Nat) (count degraded slot policyAge : Nat) (live carried : Bool) :
    Except Nat Bool :=
  if csp.length < 144 then .error BAD
  else if carried then
    if cfc.length < 124 then .error BAD
    else if degraded = 1 ∧ leValue (bytes cfc 120 2) ≠ 0 ∧ leValue (bytes cfc 122 2) ≠ 0 ∧
        leValue (bytes csp 136 8) ≠ 0 ∧ leValue (bytes csp 136 8) ≤ leValue (bytes csp 112 8) ∧
        leValue (bytes csp 112 8) ≤ slot then
      componentSpanOk csp count (leValue (bytes csp 136 8))
        (min (leValue (bytes csp 112 8)) (leValue (bytes csp 136 8) + leValue (bytes cfc 122 2)))
        (leValue (bytes cfc 122 2))
    else .ok false
  else if degraded = 0 then
    if ageOk (leValue (bytes csp 112 8)) (leValue (bytes csp 136 8)) slot (ageBound policyAge live)
    then componentSpanOk csp count (leValue (bytes csp 136 8)) (leValue (bytes csp 112 8)) 2
    else .ok false
  else if cfc.length < 124 then .error BAD
  else if leValue (bytes cfc 120 2) ≠ 0 ∧ leValue (bytes cfc 122 2) ≠ 0 ∧
      ageOk (leValue (bytes csp 112 8)) (leValue (bytes csp 112 8)) slot (ageBound policyAge true) ∧
      slot - leValue (bytes csp 112 8) ≤ leValue (bytes cfc 120 2) ∧
      leValue (bytes csp 136 8) ≠ 0 ∧ leValue (bytes csp 136 8) ≤ leValue (bytes csp 112 8) ∧
      slot - leValue (bytes csp 136 8) ≤ leValue (bytes cfc 122 2) then
    componentSpanOk csp count (leValue (bytes csp 136 8)) (leValue (bytes csp 112 8))
      (leValue (bytes cfc 122 2))
  else .ok false

/-! ## Converter, identity, notice and facts -/

/-- `conversion_feed_id` (composite.rs:162): refused as `layout` refuses; `none` when `s = 0` (no
    converter); else the 32 bytes at `converter + 16`, refused when they are not inside the
    account. -/
def conversionFeedId (x : List Nat) : Except Nat (Option (List Nat)) :=
  match layout x with
  | .error e => .error e
  | .ok l =>
    if l.s = 0 then .ok none
    else if l.converter + 16 + 32 ≤ x.length then .ok (some (bytes x (l.converter + 16) 32))
    else .error BAD

/-- `identity` (composite.rs:172): refused as `layout` refuses; else the 8 generation bytes at
    `prefix` and the `cfc_len` CFC bytes at `cfc`, refused when either range is not inside the
    account. -/
def identity (x : List Nat) : Except Nat (List Nat × List Nat) :=
  match layout x with
  | .error e => .error e
  | .ok l =>
    if l.«prefix» + 8 ≤ x.length ∧ l.cfc + l.cfc_len ≤ x.length then
      .ok (bytes x l.«prefix» 8, bytes x l.cfc l.cfc_len)
    else .error BAD

/-- `notice_kind` (composite.rs:185): for a composite, the byte at `336 + 80·x[109]` (0 when the
    account has no byte 109); otherwise the byte at 528 (`a2::NOTICE`); 0 past the end. -/
def noticeKind (x : List Nat) : Nat :=
  if isCsp x then (if 109 < x.length then byte x (336 + 80 * byte x 109) else 0)
  else byte x 528

/-- `facts` (composite.rs:193), the joint-observation facts in the preimage order: for a
    composite, bytes 164 to 167, two zeros, byte 109, two zeros, bytes 106 and 110; otherwise bytes
    248 to 251, 255, 256, 252, 253, 254, 106 and 257. The bytes are copied, nothing is computed. -/
def facts (s : List Nat) : List Nat :=
  if isCsp s then
    [byte s 164, byte s 165, byte s 166, byte s 167, 0, 0, byte s 109, 0, 0, byte s 106, byte s 110]
  else
    [byte s 248, byte s 249, byte s 250, byte s 251, byte s 255, byte s 256, byte s 252, byte s 253,
      byte s 254, byte s 106, byte s 257]

/-- The bytes `facts` reads are inside the account: 168 bytes for a composite, 258 otherwise. -/
def factsLen (s : List Nat) : Nat := if isCsp s then 168 else 258

end RealSpec.OracleComposite
