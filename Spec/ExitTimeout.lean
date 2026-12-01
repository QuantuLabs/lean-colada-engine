/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module

/-!
# Specification of the oracle-free exit timeout rule of `oracle::liveness`

The oracle-free exit timeout rule of `oracle::liveness` (liveness.rs:178 `timeout_reached`,
:186 `past_retained_exit`) and `accounting::terminal` (terminal.rs:661
`oracle_free_exit_timeout_reached`), programs/engine at commit 8f7606dd. Integers only.

A hand-written model: `Interface.ExitTimeout` and `Interface.Liveness` state the equality of the
extracted functions with it.
-/

@[expose] public section

namespace RealSpec.ExitTimeout

/-- The largest `i64`. -/
def I64_MAX : Int := 9223372036854775807

/-- The rule on the integer values of the clocks: the slot clock is more than `a` slots past
    `slot`, the time clock is more than `b` seconds past `publishTime` with the time difference
    inside `i64`, and `nowSlot` is past `validUntil`. -/
def rule (a : Nat) (b : Int) (nowSlot slot : Nat) (nowUnix publishTime : Int) (validUntil : Nat) :
    Bool :=
  decide (slot + a < nowSlot ∧ b < nowUnix - publishTime ∧ nowUnix - publishTime ≤ I64_MAX ∧
    validUntil < nowSlot)

/-- The exit timeout: 3,600 slots and 1,800 seconds. -/
def timeout (nowSlot slot : Nat) (nowUnix publishTime : Int) (validUntil : Nat) : Bool :=
  rule 3600 1800 nowSlot slot nowUnix publishTime validUntil

/-- `RETAINED_EXIT_SLOTS` (liveness.rs:6). -/
def RETAINED_EXIT_SLOTS : Nat := 3024000
/-- `RETAINED_EXIT_SECS` (liveness.rs:7). -/
def RETAINED_EXIT_SECS : Int := 1209600

/-- The retained exit: 3,024,000 slots (`RETAINED_EXIT_SLOTS`) and 1,209,600 seconds
    (`RETAINED_EXIT_SECS`); `retained_eq_named` states it with the two names. -/
def retained (nowSlot slot : Nat) (nowUnix publishTime : Int) (validUntil : Nat) : Bool :=
  rule 3024000 1209600 nowSlot slot nowUnix publishTime validUntil

/-- `retained` with the Rust names of its two thresholds. -/
theorem retained_eq_named (nowSlot slot : Nat) (nowUnix publishTime : Int) (validUntil : Nat) :
    retained nowSlot slot nowUnix publishTime validUntil =
      rule RETAINED_EXIT_SLOTS RETAINED_EXIT_SECS nowSlot slot nowUnix publishTime validUntil :=
  rfl

end RealSpec.ExitTimeout
