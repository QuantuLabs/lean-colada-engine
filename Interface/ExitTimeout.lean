/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Spec.ExitTimeout

/-!
# Interface of the extracted oracle-free exit timeouts

Interface of the extracted oracle-free exit timeouts: `oracle::liveness::timeout_reached`
(liveness.rs:178), `oracle::liveness::past_retained_exit` (:186) and
`accounting::terminal::oracle_free_exit_timeout_reached` (terminal.rs:661), commit 8f7606dd.

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.ExitTimeout

/-- The three extracted functions, with the signatures Aeneas gives them: `(now_slot, slot,
    now_unix, publish_time, valid_until)`. -/
structure Model where
  timeout_reached : Std.U64 → Std.U64 → Std.I64 → Std.I64 → Std.U64 → Result Bool
  past_retained_exit : Std.U64 → Std.U64 → Std.I64 → Std.I64 → Std.U64 → Result Bool
  oracle_free_exit_timeout_reached : Std.U64 → Std.U64 → Std.I64 → Std.I64 → Std.U64 → Result Bool

/-- Each function returns (never panics or fails) the rule of `Spec/ExitTimeout.lean` on the
    values of its arguments, for every input. -/
structure Refines (m : Model) : Prop where
  timeout_reached : ∀ nowSlot slot nowUnix publishTime validUntil,
    m.timeout_reached nowSlot slot nowUnix publishTime validUntil =
      ok (RealSpec.ExitTimeout.timeout nowSlot.val slot.val nowUnix.val publishTime.val
        validUntil.val)
  past_retained_exit : ∀ nowSlot slot nowUnix publishTime validUntil,
    m.past_retained_exit nowSlot slot nowUnix publishTime validUntil =
      ok (RealSpec.ExitTimeout.retained nowSlot.val slot.val nowUnix.val publishTime.val
        validUntil.val)
  oracle_free_exit_timeout_reached : ∀ nowSlot slot nowUnix publishTime validUntil,
    m.oracle_free_exit_timeout_reached nowSlot slot nowUnix publishTime validUntil =
      ok (RealSpec.ExitTimeout.timeout nowSlot.val slot.val nowUnix.val publishTime.val
        validUntil.val)

end Interface.ExitTimeout
