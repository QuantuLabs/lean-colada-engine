/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Hand specification of `oracle/frontier.rs`

Hand specification of `oracle/frontier.rs` (programs/engine, program candidate edba36ea, engine
tree d8a4d29f): the frontier block of a Mimir snapshot (bytes 156..188, the tag at 184, the count
at 185 repeated at 252), its decoding (`decode_f1`, `decode_o1`), its validation rule by rule in
the order of the code (`validate_f1`, `validate_o1`, `validate_frontier`), the deep-slot check,
the reader dispatch, `has_f1` and the observation witness. Plain Lean on natural numbers: a byte
string is a list of byte values, and a byte read past the end reads as 0 (`l[i]!`); the
statements use the readers only inside the data.

A hand-written model: `Interface.OracleFrontier` states the equality of the extracted functions with
it.
-/

@[expose] public section

namespace RealSpec.OracleFrontier

/-- `TAG_F1` (frontier.rs:3). -/
abbrev TAG_F1 : Nat := 0x81
/-- `TAG_O1` (frontier.rs:4). -/
abbrev TAG_O1 : Nat := 0x82
/-- `WITNESS_LEN` (frontier.rs:13). -/
abbrev WITNESS_LEN : Nat := 136
/-- `WITNESS_MAGIC` (frontier.rs:12): `MIMIROBW`. -/
def WITNESS_MAGIC : List Nat := [77, 73, 77, 73, 82, 79, 66, 87]
/-- `u32::MAX`, both halves of `POINT_SUPPORT` (frontier.rs:14). -/
abbrev U32_MAX : Nat := 2 ^ 32 - 1

/-- The little-endian value of a list of byte values, first byte least significant. -/
def leValue : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * leValue bs

/-- The bytes at `a..b`. -/
def range (l : List Nat) (a b : Nat) : List Nat := (l.drop a).take (b - a)

/-- `u16a` (frontier.rs:19-27): the little-endian value of the 2 bytes at `a`. -/
def u16 (l : List Nat) (a : Nat) : Nat := leValue (range l a (a + 2))
/-- `u32a` (frontier.rs:19-27): the little-endian value of the 4 bytes at `a`. -/
def u32 (l : List Nat) (a : Nat) : Nat := leValue (range l a (a + 4))
/-- `u64a` (frontier.rs:19-27): the little-endian value of the 8 bytes at `a`. -/
def u64 (l : List Nat) (a : Nat) : Nat := leValue (range l a (a + 8))

/-- `zero` (frontier.rs:29): every byte is 0. -/
def zero (l : List Nat) : Bool := l.all (fun b => decide (b = 0))

/-- The rule names of `frontier.rs`. -/
inductive Rule where
  | notFresh | floorWithoutFrontier | tag | pointBlock
  | reserved | eligibilityCode | count | unusedNibble | kindCode | preparedExecution | wireAge
  | slotLag | quietWithoutKind | sampledWithoutKind | timeWithoutKind | pointSupport | src5Kinds
  | src6Kinds | onlybMask
  | witnessHeader | witnessFormat | witnessReserved | witnessRevision | witnessIndex
  | witnessFields
deriving DecidableEq, Repr

/-- The string of each rule in `frontier.rs`. -/
def Rule.name : Rule → String
  | .notFresh => "not-fresh"
  | .floorWithoutFrontier => "floor-without-frontier"
  | .tag => "tag"
  | .pointBlock => "point-block"
  | .reserved => "reserved"
  | .eligibilityCode => "eligibility-code"
  | .count => "count"
  | .unusedNibble => "unused-nibble"
  | .kindCode => "kind-code"
  | .preparedExecution => "prepared+execution"
  | .wireAge => "wire-age"
  | .slotLag => "slot-lag"
  | .quietWithoutKind => "quiet-without-kind"
  | .sampledWithoutKind => "sampled-without-kind"
  | .timeWithoutKind => "time-without-kind"
  | .pointSupport => "point-support"
  | .src5Kinds => "src5-kinds"
  | .src6Kinds => "src6-kinds"
  | .onlybMask => "onlyb-mask"
  | .witnessHeader => "witness-header"
  | .witnessFormat => "witness-format"
  | .witnessReserved => "witness-reserved"
  | .witnessRevision => "witness-revision"
  | .witnessIndex => "witness-index"
  | .witnessFields => "witness-fields"

/-- `need` (frontier.rs:31): `Ok` when the condition holds, else the rule. -/
def need (b : Bool) (r : Rule) : Except Rule Unit := if b then .ok () else .error r

/-- `kind_of` (frontier.rs:34): codes 0 to 7 and 9 are their own kind, 10 is kind 10, 11, 12 and
    13 are the execution kinds `0x81`, `0x82`, `0x83`; every other code has no kind. -/
def kindOf (c : Nat) : Option Nat :=
  if c ≤ 7 ∨ c = 9 then some c
  else if c = 10 then some 10
  else if c = 11 then some 0x81
  else if c = 12 then some 0x82
  else if c = 13 then some 0x83
  else none

/-- The six kind nibbles of the F1 block: low and high nibbles (`b & 15`, `b >> 4`) of bytes 181,
    182 and 183. -/
def nibbles (l : List Nat) : List Nat :=
  [l[181]! % 16, l[181]! / 16, l[182]! % 16, l[182]! / 16, l[183]! % 16, l[183]! / 16]

/-- What the kind loop of `validate_f1` gathers over the codes it reads: whether a kind of each
    class was seen, and whether every code had a kind. -/
structure Acc where
  prep : Bool
  exec : Bool
  quiet : Bool
  sampled : Bool
  ten : Bool
  nonzero : Bool
  ok : Bool
deriving DecidableEq, Repr

/-- One code: its kind's classes are added (prepared 1..3, execution 0x81..0x83, quiet 4..6,
    sampled 9, ten 10, nonzero), or the code has no kind. -/
def step (a : Acc) (c : Nat) : Acc :=
  match kindOf c with
  | none => { a with ok := false }
  | some k =>
    { prep := a.prep || decide (1 ≤ k ∧ k ≤ 3), exec := a.exec || decide (0x81 ≤ k ∧ k ≤ 0x83),
      quiet := a.quiet || decide (4 ≤ k ∧ k ≤ 6), sampled := a.sampled || decide (k = 9),
      ten := a.ten || decide (k = 10), nonzero := a.nonzero || decide (k ≠ 0), ok := a.ok }

/-- The state before the first code: no class seen, every code so far with a kind. -/
def Acc.init : Acc := ⟨false, false, false, false, false, false, true⟩

/-- The kind loop over a list of codes. -/
def scan (codes : List Nat) : Acc := codes.foldl step Acc.init

/-- `validate_f1` (frontier.rs:83), its rules in the order of the code; the first rule that fails
    is the answer. -/
def validateF1 (l : List Nat) : Except Rule Unit := do
  need (decide (l[187]! = 0)) .reserved
  need (decide (l[186]! ≤ 1)) .eligibilityCode
  let n := l[185]!
  need (decide (1 ≤ n ∧ n ≤ 5) && decide (l[185]! = l[252]!)) .count
  need (zero ((nibbles l).drop n)) .unusedNibble
  let a := scan ((nibbles l).take n)
  need a.ok .kindCode
  need (!(a.prep && a.exec)) .preparedExecution
  need (decide (0 < u16 l 172)) .wireAge
  need (decide (u16 l 174 < u64 l 116) &&
    decide (u64 l 116 - u16 l 174 ≤ min (u64 l 140) (u64 l 148))) .slotLag
  need (decide (u16 l 176 = 0) || a.quiet) .quietWithoutKind
  need ((decide (l[179]! = 0) && decide (l[180]! = 0)) || a.sampled) .sampledWithoutKind
  need (decide (l[178]! = 0) || a.quiet || a.sampled) .timeWithoutKind
  need (!(decide (u32 l 156 = U32_MAX) && decide (u32 l 160 = U32_MAX))) .pointSupport
  if l[107]! = 5 then need (!a.sampled && !a.ten && a.nonzero) .src5Kinds
  else need (a.sampled && !a.ten) .src6Kinds

/-- `validate_o1` (frontier.rs:115). -/
def validateO1 (l : List Nat) : Except Rule Unit := do
  need (zero (range l 156 164) && zero (range l 174 184) && decide (l[186]! = 0) &&
    decide (l[187]! = 0)) .reserved
  need (decide (l[185]! = 1) && decide (l[252]! = 1) && decide (l[429]! = 1)) .count
  need (decide (0 < u16 l 172)) .wireAge
  need (decide (u64 l 294 ≠ 0) && decide (u64 l 294 &&& (u64 l 294 - 1) = 0) &&
    decide (u64 l 294 < 32)) .onlybMask

/-- `validate_frontier` (frontier.rs:124): a fresh 512-byte snapshot; on sources 5 and 6 a zero
    block (with, on source 6, a zero floor at 456..472) or an F1 block; on source 1 a zero block
    or an O1 block; on source 7 a zero block; any other source is accepted. -/
def validateFrontier (l : List Nat) : Except Rule Unit := do
  need (decide (l.length = 512) && decide (l[104]! = 0)) .notFresh
  if l[107]! = 5 ∨ l[107]! = 6 then
    if zero (range l 156 188) then
      need (decide (l[107]! ≠ 6) || zero (range l 456 472)) .floorWithoutFrontier
    else do
      need (decide (l[184]! = TAG_F1)) .tag
      validateF1 l
  else if l[107]! = 1 then
    if zero (range l 156 188) then .ok ()
    else do
      need (decide (l[184]! = TAG_O1)) .tag
      validateO1 l
  else if l[107]! = 7 then need (zero (range l 156 188)) .pointBlock
  else .ok ()

/-- `Result::is_ok`. -/
def isOk : Except Rule Unit → Bool
  | .ok _ => true
  | .error _ => false

/-- `deep_slots_ok` (frontier.rs:148): a fresh 512-byte snapshot of source 2 whose four u64 at
    156, 164, 172, 180 are each non-zero and at most the u64 at 116. -/
def deepSlotsOk (l : List Nat) : Bool :=
  decide (l.length = 512) && decide (l[104]! = 0) && decide (l[107]! = 2) &&
    (List.range 4).all (fun i =>
      decide (u64 l (156 + 8 * i) ≠ 0) && decide (u64 l (156 + 8 * i) ≤ u64 l 116))

/-- `reader_block_ok` (frontier.rs:156): 512 bytes, and a zero block, or deep slots, or an F1 tag
    on source 5 or 6 or an O1 tag on source 1 with `validate_frontier` accepting. -/
def readerBlockOk (l : List Nat) : Bool :=
  decide (l.length = 512) && (zero (range l 156 188) || deepSlotsOk l ||
    ((((decide (l[107]! = 5) || decide (l[107]! = 6)) && decide (l[184]! = TAG_F1)) ||
      (decide (l[107]! = 1) && decide (l[184]! = TAG_O1))) && isOk (validateFrontier l)))

/-- `has_f1` (frontier.rs:165). -/
def hasF1 (l : List Nat) : Bool :=
  decide (l.length = 512) && (decide (l[107]! = 5) || decide (l[107]! = 6)) &&
    decide (l[184]! = TAG_F1)

/-- `validate_witness` (frontier.rs:168) of a witness `w` against a snapshot `l`. -/
def validateWitness (w l : List Nat) : Except Rule Unit := do
  need (decide (w.length = WITNESS_LEN) && decide (range w 0 8 = WITNESS_MAGIC) &&
    decide (u16 w 8 = 0) && decide (u16 w 10 = WITNESS_LEN)) .witnessHeader
  need (decide (w[13]! = 1) && decide (w[15]! = 0)) .witnessFormat
  need (zero (range w 128 136)) .witnessReserved
  need (decide (u64 w 16 = u64 l 96)) .witnessRevision
  need (decide (w[14]! < 64) && decide (u64 l 294 = 2 ^ w[14]!)) .witnessIndex
  need (!zero (range w 80 112) && decide (u64 w 112 ≠ 0) && decide (u64 w 120 ≠ 0)) .witnessFields

/-- The facts of an F1 block (`F1Facts`, frontier.rs:39). -/
structure F1 where
  support : Nat × Nat
  bindTag : List Nat
  wireAge : Nat
  slotLag : Nat
  quietBps : Nat
  timeLag : Nat
  band : Nat
  close : Nat
  kinds : List Nat
  n : Nat
  eligible : Bool
deriving DecidableEq, Repr

/-- `decode_f1` (frontier.rs:61): on a 512-byte snapshot whose tag is `TAG_F1`, the kinds of the
    first `min n 5` nibbles (none when one of them has no kind), the remaining kinds 0, and the
    fields read at their offsets; otherwise none. -/
def decodeF1 (l : List Nat) : Option F1 :=
  if l.length = 512 ∧ l[184]! = TAG_F1 then
    match ((nibbles l).take (min l[185]! 5)).mapM kindOf with
    | none => none
    | some ks => some
      { support := (u32 l 156, u32 l 160), bindTag := range l 164 172, wireAge := u16 l 172,
        slotLag := u16 l 174, quietBps := u16 l 176, timeLag := l[178]!, band := l[179]!,
        close := l[180]!, kinds := ks ++ List.replicate (5 - min l[185]! 5) 0, n := l[185]!,
        eligible := decide (l[186]! = 1) }
  else none

/-- The facts of an O1 block (`O1Facts`, frontier.rs:54). -/
structure O1 where
  bindTag : List Nat
  wireAge : Nat
deriving DecidableEq, Repr

/-- `decode_o1` (frontier.rs:75). -/
def decodeO1 (l : List Nat) : Option O1 :=
  if l.length = 512 ∧ l[184]! = TAG_O1 then some
      { bindTag := range l 164 172, wireAge := u16 l 172 }
  else none

end RealSpec.OracleFrontier
