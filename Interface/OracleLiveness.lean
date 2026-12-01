/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Aeneas.Std.Slice
public import Spec.OracleLiveness

/-!
# Interface of the extracted liveness classification of a Mimir snapshot of `oracle::liveness`

Interface of the extracted liveness classification of a Mimir snapshot of `oracle::liveness`
(programs/engine/src/oracle/liveness.rs:87, :128, :167, :205, engine tree d8a4d29f):
`carried_shape`, `validate_degraded`, `classify` and `t2`.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.OracleLiveness

/-- The byte values of a slice of bytes. -/
def vals (x : Slice Std.U8) : List Nat := x.val.map (·.val)

/-- The extracted functions, with the extraction's `Rule` and `Liveness` types and their readings
    as the specification's types. -/
structure Model where
  Rule : Type
  Liveness : Type
  rule : Rule → Spec.OracleLiveness.Rule
  live : Liveness → Spec.OracleLiveness.Liveness
  carried_shape : Slice Std.U8 → Result Bool
  validate_degraded : Slice Std.U8 → Result (core.result.Result Liveness Rule)
  classify : Slice Std.U8 → Result Liveness
  t2 : Slice Std.U8 → Std.U64 → Std.I64 → Result Bool

/-- A Rust `Result<Liveness, Rule>` read as `Except Rule Liveness`. -/
def readL (m : Model) : core.result.Result m.Liveness m.Rule →
    Except Spec.OracleLiveness.Rule Spec.OracleLiveness.Liveness
  | .Ok l => .ok (m.live l)
  | .Err r => .error (m.rule r)

/-- What each function returns, never panicking or failing: `carried_shape` and
    `validate_degraded` (private; `classify` calls them on a 512-byte snapshot only) on every slice
    of at least 512 bytes, `classify` and `t2` on every slice. The readings of `Rule` and
    `Liveness` are injective: an answer is determined by its reading. -/
structure Refines (m : Model) : Prop where
  rule_inj : Function.Injective m.rule
  live_inj : Function.Injective m.live
  carried_shape : ∀ x : Slice Std.U8, 512 ≤ x.val.length →
    m.carried_shape x = ok (Spec.OracleLiveness.carriedShape (vals x))
  validate_degraded : ∀ x : Slice Std.U8, 512 ≤ x.val.length →
    ∃ r, m.validate_degraded x = ok r ∧
      readL m r = Spec.OracleLiveness.validateDegraded (vals x)
  classify : ∀ x : Slice Std.U8,
    ∃ l, m.classify x = ok l ∧ m.live l = Spec.OracleLiveness.classify (vals x)
  t2 : ∀ (x : Slice Std.U8) (nowSlot : Std.U64) (nowUnix : Std.I64),
    m.t2 x nowSlot nowUnix = ok (Spec.OracleLiveness.t2 (vals x) nowSlot.val nowUnix.val)

end Interface.OracleLiveness
