/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Spec.RingRows
/-!
# The membership row `layout_row` of `oracle/evidence.rs` on every input

Hand-written specification, on every input, of `layout_row`
(`programs/engine/src/oracle/evidence.rs:332`, program commit 5b65de6c, engine tree 35112c97), one
row of the second loop of `layout`, on a geometry read as numbers (`Geom` of
`Spec/OracleEvidence.lean`). It takes the 16-byte descriptor `d` at the row's start `o` in the
geometry: an index panic when `r` is not a row of the geometry, an integer overflow when `o + 16`
passes the usize maximum `umax`, refused (`InvalidAccountData`) when the account is shorter than
`o + 16`. It then applies the checks of `rowStep` of `Spec/OracleEvidence.lean` in the program's
order: `descriptorOk`, a compact DLMM descriptor when byte 12 is 3 and the mode (byte 10) is 5,
`dualDescriptor` (its error passed on; a dual descriptor only on row 0 of a feed with one row),
the membership record of `membershipLen d` bytes at the cursor (an integer overflow when its end
passes `umax`, refused when the account is shorter) and `recordOk`. Past them, adding the external
count (byte 2) to the geometry's overflows when the sum passes `umax`; otherwise row `r` keeps its
start and gets the member count (byte 14), its record offset is the cursor, the sysvar flag is set
when byte 11 is 1, the external count is added, and the cursor moves past the record. Plain Lean
on natural numbers; nothing here is extracted. This file does not establish what the caller
passes.

The evaluated instances on `geom1` exercise the parameterized model on a one-entry geometry and
small `usize` maxima; the instances named `…_ten` take the Rust's shapes: a geometry of ten
entries (`Geometry`, evidence.rs:304), the 64-bit `usize` maximum `2^64 - 1`, the index stop at
row 10 and overflows reached with representable operands.
-/
@[expose] public section

namespace RealSpec.LayoutRow
open RealSpec.OracleEvidence (Geom INVALID_ACCOUNT_DATA descriptorOk compactDlmm dualDescriptor
  membershipLen recordOk)
open RealSpec.RingRows (Panic)

/-- The geometry after row `r` passed with descriptor `d` and its record at `cursor`: row `r`
    keeps its start and gets the member count (byte 14), its record offset is `cursor`, the
    sysvar flag is set when byte 11 is 1, and the external count (byte 2) is added. -/
def rowSet (g : Geom) (r : Nat) (d : List Nat) (cursor : Nat) : Geom :=
  { g with rows := g.rows.set r ((g.rows[r]!).1, d[14]!), members := g.members.set r cursor,
           sysvar := g.sysvar || d[11]! == 1, externals := g.externals + d[2]! }

/-- The record part of `layout_row` (evidence.rs:340) for descriptor `d`: an overflow when the
    record's end `cursor + membershipLen d` passes `umax`; refused when the account is shorter or
    `recordOk` fails; an overflow when the external count passes `umax`; otherwise `rowSet` and
    the cursor past the record. -/
def rowTail (umax : Nat) (x : List Nat) (g : Geom) (r cursor : Nat) (d : List Nat) :
    Except Panic (Except Nat (Geom × Nat)) :=
  if umax < cursor + membershipLen d then .error .overflow
  else if x.length < cursor + membershipLen d then .ok (.error INVALID_ACCOUNT_DATA)
  else if !recordOk d ((x.drop cursor).take (membershipLen d)) then
    .ok (.error INVALID_ACCOUNT_DATA)
  else if umax < g.externals + d[2]! then .error .overflow
  else .ok (.ok (rowSet g r d cursor, cursor + membershipLen d))

/-- The dual part of `layout_row` (evidence.rs:338) for descriptor `d`: the error of
    `dualDescriptor` passed on, a dual descriptor refused unless `r < n` and `n = 1`, then
    `rowTail`. -/
def rowDual (umax : Nat) (x : List Nat) (g : Geom) (n r cursor : Nat) (d : List Nat) :
    Except Panic (Except Nat (Geom × Nat)) :=
  match dualDescriptor d with
  | .error c => .ok (.error c)
  | .ok dual =>
    if dual = true ∧ (n ≤ r ∨ n ≠ 1) then .ok (.error INVALID_ACCOUNT_DATA)
    else rowTail umax x g r cursor d

/-- `layout_row` (evidence.rs:332) on every input: the panic or the answer, `Ok` with the
    geometry and the cursor after the row, or the error's code. -/
def layoutRowAt (umax : Nat) (x : List Nat) (g : Geom) (n r cursor : Nat) :
    Except Panic (Except Nat (Geom × Nat)) :=
  if g.rows.length ≤ r then .error .index
  else if umax < (g.rows[r]!).1 + 16 then .error .overflow
  else if x.length < (g.rows[r]!).1 + 16 then .ok (.error INVALID_ACCOUNT_DATA)
  else
    let d := (x.drop (g.rows[r]!).1).take 16
    if !descriptorOk d then .ok (.error INVALID_ACCOUNT_DATA)
    else if d[12]! = 3 ∧ d[10]! = 5 ∧ compactDlmm d = false then .ok (.error INVALID_ACCOUNT_DATA)
    else rowDual umax x g n r cursor d

/-- The descriptor of the instances: one member (byte 14), a derived binding (byte 15 is 2, a
    record of 4 bytes) and one external (byte 2). -/
def desc1 : List Nat := [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2]

/-- The account of the instances: `desc1` at 0, then its record `1, 0, 0, 1` at 16. -/
def acct1 : List Nat := desc1 ++ [1, 0, 0, 1]

/-- The geometry of the parameterized-model instances: a one-entry list (the Rust's `Geometry` has
    ten entries, see `geom10`), its row starting at 0, with `externals` externals. -/
def geom1 (externals : Nat) : Geom := ⟨[(0, 0)], [0], 1, 0, false, externals⟩

/-- Evaluated instance of the parameterized model: the row passes; it gets one member and its
    record offset 16, one external is added and the cursor moves to 20. -/
theorem layoutRowAt_witness :
    layoutRowAt 3000 acct1 (geom1 0) 1 0 16 = .ok (.ok (⟨[(0, 1)], [16], 1, 0, false, 1⟩, 20)) :=
  rfl

/-- Evaluated instance of the parameterized model: a row index past the one-entry geometry is an
    index panic (`layoutRowAt_index_ten` for the ten entries of the Rust). -/
theorem layoutRowAt_index : layoutRowAt 3000 acct1 (geom1 0) 1 1 16 = .error .index := rfl

/-- Evaluated instance of the parameterized model: an account shorter than the descriptor is
    refused. -/
theorem layoutRowAt_short :
    layoutRowAt 3000 [] (geom1 0) 1 0 16 = .ok (.error INVALID_ACCOUNT_DATA) := rfl

/-- Evaluated instance of the parameterized model: a record end past a `usize` maximum of 19 is an
    overflow (`layoutRowAt_record_overflow_ten` on the 64-bit `usize`). -/
theorem layoutRowAt_record_overflow : layoutRowAt 19 acct1 (geom1 0) 1 0 16 = .error .overflow :=
  rfl

/-- Evaluated instance of the parameterized model: an external count past a `usize` maximum of
    3000 is an overflow (`layoutRowAt_externals_overflow_ten` on the 64-bit `usize`). -/
theorem layoutRowAt_externals_overflow :
    layoutRowAt 3000 acct1 (geom1 3000) 1 0 16 = .error .overflow := rfl

/-- Negative control: a row that passes moves the cursor. -/
theorem layoutRowAt_rejects :
    layoutRowAt 3000 acct1 (geom1 0) 1 0 16 ≠ .ok (.ok (geom1 0, 16)) := by
  rw [layoutRowAt_witness]
  intro h
  injection h with h
  injection h with h
  injection h with _ h
  exact absurd h (by decide)

/-- The geometry of the source-shaped instances: ten row entries and ten member entries, as the
    Rust's `Geometry` (`rows: [(usize, u8); 10]`, `members: [usize; 10]`, evidence.rs:304), every
    row starting at 0, one row in use, with `externals` externals. -/
def geom10 (externals : Nat) : Geom :=
  ⟨List.replicate 10 (0, 0), List.replicate 10 0, 1, 0, false, externals⟩

set_option maxRecDepth 20000 in
/-- Source-shaped instance, on the 64-bit `usize` and a ten-entry geometry: row 0 passes; it gets
    one member and its record offset 16, one external is added and the cursor moves to 20. -/
theorem layoutRowAt_witness_ten :
    layoutRowAt (2 ^ 64 - 1) acct1 (geom10 0) 1 0 16 =
      .ok (.ok (⟨(0, 1) :: List.replicate 9 (0, 0), 16 :: List.replicate 9 0, 1, 0, false, 1⟩,
        20)) :=
  rfl

set_option maxRecDepth 20000 in
/-- Source-shaped instance: on a ten-entry geometry, row 10 is an index panic. -/
theorem layoutRowAt_index_ten :
    layoutRowAt (2 ^ 64 - 1) acct1 (geom10 0) 1 10 16 = .error .index := rfl

set_option maxRecDepth 20000 in
/-- Source-shaped instance: a record at the cursor `2^64 - 4`, a `usize`, ends at `2^64`, past the
    64-bit `usize` maximum: an overflow. -/
theorem layoutRowAt_record_overflow_ten :
    layoutRowAt (2 ^ 64 - 1) acct1 (geom10 0) 1 0 (2 ^ 64 - 4) = .error .overflow := rfl

set_option maxRecDepth 20000 in
/-- Source-shaped instance: an external count of `2^64 - 1`, a `usize`, plus the descriptor's one
    external passes the 64-bit `usize` maximum: an overflow. -/
theorem layoutRowAt_externals_overflow_ten :
    layoutRowAt (2 ^ 64 - 1) acct1 (geom10 (2 ^ 64 - 1)) 1 0 16 = .error .overflow := rfl

end RealSpec.LayoutRow
