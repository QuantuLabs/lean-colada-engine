/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Bytes
public import Spec.ExitTimeout

/-!
# Interface of the extracted liveness readers and checks of `oracle/liveness.rs`

Interface of the extracted liveness readers and checks of `oracle/liveness.rs`, programs/engine
at commit 8f7606dd: `u16_at`, `u64_at`, `i64_at`, `u128_at`, `zero`, `need`, `header_valid`
and `t1`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.Liveness

/-- The first 8 bytes of a Mimir snapshot: `MIMIRSNP`. -/
def magic : List Std.U8 := [77#u8, 73#u8, 77#u8, 73#u8, 82#u8, 83#u8, 78#u8, 80#u8]

/-- The header rule of `header_valid` (liveness.rs:82): 512 bytes, `MIMIRSNP`, then the u16
    values 0 at 8 and 512 at 10. -/
def headerOk (l : List Std.U8) : Bool :=
  decide (l.length = 512) && decide (l.slice 0 8 = magic) &&
    decide ((l[8]!).val + 256 * (l[9]!).val = 0) && decide ((l[10]!).val + 256 * (l[11]!).val = 512)

/-- The rule of `t1` (liveness.rs:193) on the snapshot bytes and the three values it reads: a
    valid header, a non-zero u64 at 96, a non-zero `slot` not after now, a `publish_time` in
    `(0, now]`, and the exit timeout of `Spec/ExitTimeout.lean` (3,600 slots and 1,800 seconds). -/
def t1Rule (l : List Std.U8) (now_slot : Std.U64) (now_unix : Std.I64)
    (slot valid_until : Std.U64) (publish_time : Std.I64) : Bool :=
  headerOk l && decide (leNum (l.slice 96 104) ≠ 0) && decide (slot.val ≠ 0) &&
    decide (slot.val ≤ now_slot.val) && decide (0 < publish_time.val) &&
    decide (publish_time.val ≤ now_unix.val) &&
    RealSpec.ExitTimeout.timeout now_slot.val slot.val now_unix.val publish_time.val
      valid_until.val

/-- The extracted functions; `Rule` is the type of the rule names `need` returns. -/
structure Model where
  Rule : Type
  u16_at : Slice Std.U8 → Std.Usize → Result Std.U16
  u64_at : Slice Std.U8 → Std.Usize → Result Std.U64
  i64_at : Slice Std.U8 → Std.Usize → Result Std.I64
  u128_at : Slice Std.U8 → Std.Usize → Result Std.U128
  zero : Slice Std.U8 → Std.Usize → Std.Usize → Result Bool
  need : Bool → Rule → Result (core.result.Result Unit Rule)
  header_valid : Slice Std.U8 → Result Bool
  t1 : Slice Std.U8 → Std.U64 → Std.I64 → Result Bool

/-- What each function returns. The readers are unchecked: inside the data they return the
    little-endian value (the bit pattern for `i64_at`), past it `u64_at`, `i64_at` and `t1` panic.
    -/
structure Refines (m : Model) : Prop where
  u16_at : ∀ (s : Slice Std.U8) (o : Std.Usize), o.val + 2 ≤ s.val.length →
    ∃ x, m.u16_at s o = ok x ∧ x.val = (s.val[o.val]!).val + 256 * (s.val[o.val + 1]!).val
  u64_at : ∀ (s : Slice Std.U8) (o : Std.Usize), o.val + 8 ≤ s.val.length →
    ∃ x, m.u64_at s o = ok x ∧ x.val = leNum (s.val.slice o.val (o.val + 8))
  u64_at_short : ∀ (s : Slice Std.U8) (o : Std.Usize), o.val + 8 ≤ Usize.max →
    s.val.length < o.val + 8 → m.u64_at s o = fail .panic
  i64_at : ∀ (s : Slice Std.U8) (o : Std.Usize), o.val + 8 ≤ s.val.length →
    ∃ x, m.i64_at s o = ok x ∧ x.bv.toNat = leNum (s.val.slice o.val (o.val + 8))
  i64_at_short : ∀ (s : Slice Std.U8) (o : Std.Usize), o.val + 8 ≤ Usize.max →
    s.val.length < o.val + 8 → m.i64_at s o = fail .panic
  u128_at : ∀ (s : Slice Std.U8) (o : Std.Usize), o.val + 16 ≤ s.val.length →
    ∃ x, m.u128_at s o = ok x ∧ x.val = leNum (s.val.slice o.val (o.val + 16))
  zero : ∀ (s : Slice Std.U8) (a b : Std.Usize), a.val ≤ b.val → b.val ≤ s.val.length →
    m.zero s a b = ok ((s.val.slice a.val b.val).all (fun x => decide (x = 0#u8)))
  need : ∀ (b : Bool) (r : m.Rule), m.need b r = ok (if b then .Ok () else .Err r)
  header_valid : ∀ s : Slice Std.U8, m.header_valid s = ok (headerOk s.val)
  t1 : ∀ (s : Slice Std.U8) (now_slot : Std.U64) (now_unix : Std.I64), 140 ≤ s.val.length →
    ∃ slot valid_until : Std.U64, ∃ publish_time : Std.I64,
      slot.val = leNum (s.val.slice 116 124) ∧ valid_until.val = leNum (s.val.slice 124 132) ∧
      publish_time.bv.toNat = leNum (s.val.slice 132 140) ∧
      m.t1 s now_slot now_unix = ok (t1Rule s.val now_slot now_unix slot valid_until publish_time)
  t1_short : ∀ (s : Slice Std.U8) (now_slot : Std.U64) (now_unix : Std.I64),
    s.val.length < 140 → m.t1 s now_slot now_unix = fail .panic

end Interface.Liveness
