/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.BucketApply
public import Interface.RingClaim

/-!
# Interface of the exit steps with the ring applier and the margin encoder

The exit steps of `Interface/BucketApply.lean` (`accounting/close.rs`, `accounting/terminal.rs`,
programs/engine at d8a4d29f) with the ring applier `apply_trader_ring_plan` (ring.rs:179) and
the margin encoder `MarketMarginVNext::encode` (state/accounts.rs:328) they call translated with
them. The ring applier's answer is the side that `Interface.RingClaim.applyPlan` gives on a plan
that is disabled or has an issue index below 50 (`Fits`), and it panics on the other plans; the
margin encoder returns on every margin. A ring plan is read through its seven fields (`rdP`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.BucketRing
open Interface.Ring (Side Plan cell)

/-- A ring of a bucket read as a side: its 50 cells, its mature amount, its cursor and its
    maturity slot. -/
def side (r : Interface.BucketApply.Ring) : Side :=
  ⟨cell r.1, r.2.1.val, r.2.2.1.val, r.2.2.2.val⟩

/-- A plan the ring applier writes without panicking: disabled, or with an issue index below 50. -/
def Fits (p : Plan) : Prop := p.enabled = false ∨ p.issueIndex < 50

/-- A plan that does not fit is enabled and has an issue index of 50 or more. -/
theorem not_fits {p : Plan} : ¬ Fits p ↔ p.enabled = true ∧ 50 ≤ p.issueIndex := by
  unfold Fits
  cases p.enabled <;> simp

/-- The models of `Interface.BucketApply`, with a ring plan read through its seven fields. -/
structure Model extends Interface.BucketApply.Model where
  rdP : R → Plan

/-- The statements: those of `Interface.BucketApply`; the ring applier returns on every ring and
    every plan that fits, with the side `applyPlan` gives, and fails (the Rust panics: the issue
    index is outside the ring) on a plan that does not fit; each applier fails with the error of
    the first ring call that fails (the owner ring, then the fee ring); a decrease that
    `RealSpec.CloseExit.remaining` refuses is refused with `InvalidArgument` (`2^32`) before any
    ring call, and one it accepts calls the two rings; the margin encoder returns on every
    margin. -/
structure Refines (m : Model) : Prop where
  base : Interface.BucketApply.Refines m.toModel
  ring : ∀ r p, Fits (m.rdP p) →
    ∃ r', m.ring r p = ok r' ∧ side r' = Interface.RingClaim.applyPlan (side r) (m.rdP p)
  ring_panics : ∀ r p, ¬ Fits (m.rdP p) → ∃ e, m.ring r p = fail e
  close_full_fails : ∀ b l e, (m.ring (m.owner b) (m.lOwner l) = fail e ∨
      ∃ o, m.ring (m.owner b) (m.lOwner l) = ok o ∧ m.ring (m.fee b) (m.lFee l) = fail e) →
    m.apply_live_close_full_bucket_plan b l = fail e
  decrease_none : ∀ b p q l,
    RealSpec.CloseExit.remaining (m.pAllocated p).val (m.size p).val.natAbs q.val = none →
    ∃ e, m.apply_live_decrease_bucket_plan b p q l = ok (.Err e) ∧ m.code e = 2 ^ 32
  decrease_fails : ∀ b p q l v e,
    RealSpec.CloseExit.remaining (m.pAllocated p).val (m.size p).val.natAbs q.val = some v →
    (m.ring (m.owner b) (m.lOwner l) = fail e ∨
      ∃ o, m.ring (m.owner b) (m.lOwner l) = ok o ∧ m.ring (m.fee b) (m.lFee l) = fail e) →
    m.apply_live_decrease_bucket_plan b p q l = fail e
  finalize_fails : ∀ b t e, (m.ring (m.owner b) (m.tOwner t) = fail e ∨
      ∃ o, m.ring (m.owner b) (m.tOwner t) = ok o ∧ m.ring (m.fee b) (m.tFee t) = fail e) →
    m.apply_terminal_finalize_bucket_plan_vnext b t = fail e
  encode : ∀ x, ∃ r, m.encode x = ok r

end Interface.BucketRing
