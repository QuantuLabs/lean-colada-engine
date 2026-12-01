/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.ExitTimeout
public import Props.ExitTimeout

/-!
# Headline theorems on the extracted oracle-free exit timeouts

Headline theorems on the extracted oracle-free exit timeouts, from `Interface.ExitTimeout`
and `Props/ExitTimeout.lean`.

Rust source: `oracle/liveness.rs` and `accounting/terminal.rs` under `programs/engine/src` at commit
8f7606dd, as `Interface.ExitTimeout` gives it.

The theorems take the `Refines` statements of `Interface.ExitTimeout` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.ExitTimeout
open Interface.ExitTimeout RealSpec.ExitTimeout

variable {m : Model}

/-- The exit timeout never fails or panics, for every input. -/
theorem timeout_never_fails (h : Refines m) (nowSlot slot : Std.U64) (nowUnix publishTime : Std.I64)
    (validUntil : Std.U64) : ∃ b, m.timeout_reached nowSlot slot nowUnix
        publishTime validUntil = ok b :=
  ⟨_, h.timeout_reached _ _ _ _ _⟩

/-- When the exit timeout answers `true`, both clocks have passed their threshold: more than
    3,600 slots after `slot` and more than 1,800 seconds after `publish_time`, and `now_slot` is
    past `valid_until`. -/
theorem timeout_true (h : Refines m) {nowSlot slot : Std.U64} {nowUnix publishTime : Std.I64}
    {validUntil : Std.U64} (ht : m.timeout_reached nowSlot slot nowUnix
        publishTime validUntil = ok true) :
    slot.val + 3600 < nowSlot.val ∧ publishTime.val + 1800 < nowUnix.val ∧
      validUntil.val < nowSlot.val := by
  rw [h.timeout_reached] at ht
  exact timeout_needs_both (Result.ok_injective ht)

/-- The retained exit implies the exit timeout. -/
theorem retained_implies_timeout (h : Refines m) {nowSlot slot : Std.U64}
    {nowUnix publishTime : Std.I64} {validUntil : Std.U64}
    (hr : m.past_retained_exit nowSlot slot nowUnix publishTime validUntil = ok true) :
    m.timeout_reached nowSlot slot nowUnix publishTime validUntil = ok true := by
  rw [h.past_retained_exit] at hr
  rw [h.timeout_reached, retained_timeout (Result.ok_injective hr)]

/-- `accounting::terminal::oracle_free_exit_timeout_reached` and
    `oracle::liveness::timeout_reached` are the same function. -/
theorem terminal_eq_liveness (h : Refines m) (nowSlot slot : Std.U64)
    (nowUnix publishTime : Std.I64) (validUntil : Std.U64) :
    m.oracle_free_exit_timeout_reached nowSlot slot nowUnix publishTime validUntil =
      m.timeout_reached nowSlot slot nowUnix publishTime validUntil := by
  rw [h.oracle_free_exit_timeout_reached, h.timeout_reached]

end Headline.ExitTimeout
