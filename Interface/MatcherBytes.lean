/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.StateBytes

/-!
# Interface of the byte helpers of `state/matcher.rs` not stated in `Interface.Codec`

Interface of the extracted byte helpers of `state/matcher.rs` that `Interface/Codec.lean` does
not state, programs/engine at commit 8f7606dd: `custom`, `array::<N>`, `zeros`, `header` and
`put`. `MatcherError` is abstract, read through the number of each variant (`e as u32`); the
four variants that `header` and `array` return are named in the model.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.MatcherBytes

/-- The extracted functions, with the error type of the extraction and its reading as a code;
    `Matcher` is `MatcherError`, `matcherNum` the number of each variant, and `length`,
    `discriminator`, `version`, `reserved` the variants `VNextAccountLength`,
    `VNextAccountDiscriminator`, `VNextAccountVersion` and `VNextAccountReserved`. -/
structure Model where
  E : Type
  code : E → Nat
  Matcher : Type
  matcherNum : Matcher → Nat
  length : Matcher
  discriminator : Matcher
  version : Matcher
  reserved : Matcher
  custom : Matcher → Result E
  array : (N : Std.Usize) → Slice Std.U8 → Std.Usize →
    Result (core.result.Result (Array Std.U8 N) E)
  zeros : Slice Std.U8 → Std.Usize → Std.Usize → Result Bool
  header : Slice Std.U8 → Std.Usize → Array Std.U8 8#usize → Result (core.result.Result Unit E)
  put : Slice Std.U8 → Std.Usize → Slice Std.U8 → Result (Slice Std.U8)

/-- The statements. `custom` returns the error whose code is the variant's number. `array::<N>`,
    when the end of its bytes fits in a `usize`, returns the `N` bytes at the offset when they are
    inside the data, and the error of `VNextAccountLength` otherwise. `zeros`, when the end of its
    range fits in a `usize`, returns whether the range is inside the data and all zero. `header`,
    for a length of at least 9, returns the error of `VNextAccountLength` when the data length is
    not the length, of `VNextAccountDiscriminator` when the first 8 bytes are not the
    discriminator, of `VNextAccountVersion` when byte 8 is not 1, and of `VNextAccountReserved`
    unless bytes 11 to 15 are inside the data and zero. `put`, with the value inside the output,
    returns the output with the value's bytes at the offset and every other byte unchanged. -/
structure Refines (m : Model) : Prop where
  custom : ∀ e, ∃ x, m.custom e = ok x ∧ m.code x = m.matcherNum e
  array : ∀ (N : Std.Usize) input off, off.val + N.val ≤ Usize.max →
    ReadsAt m.code (·.val) id N.val input off (m.array N input off) (m.matcherNum m.length)
  zeros : ∀ data off w, off.val + w.val ≤ Usize.max →
    m.zeros data off w = ok (decide (off.val + w.val ≤ data.val.length) &&
      (data.val.slice off.val (off.val + w.val)).all (fun x => decide (x = 0#u8)))
  header : ∀ data len disc, 9 ≤ len.val →
    Interface.Refines m.code (m.header data len disc) (fun _ => ())
      (if data.val.length ≠ len.val then .error (m.matcherNum m.length)
       else if data.val.slice 0 8 ≠ disc.val then .error (m.matcherNum m.discriminator)
       else if data.val[8]! ≠ 1#u8 then .error (m.matcherNum m.version)
       else if 16 ≤ data.val.length ∧
           (data.val.slice 11 16).all (fun x => decide (x = 0#u8)) = true then .ok ()
       else .error (m.matcherNum m.reserved))
  put : ∀ out off value, off.val + value.val.length ≤ out.val.length →
    ∃ out', m.put out off value = ok out' ∧ StateBytes.WritesAt out out' off value.val

end Interface.MatcherBytes
