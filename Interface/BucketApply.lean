/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.Basic
public import Interface.SettlerExpiry
public import Spec.BucketApply
public import Spec.CloseExit

/-!
# Interface of the exit steps of `accounting/close.rs` and `accounting/terminal.rs`

The extracted exit steps of `accounting/close.rs` and `accounting/terminal.rs`, programs/engine
at d8a4d29f, with the signatures Aeneas gives them, and what each returns:
`apply_live_close_full_bucket_plan` (close.rs:402), `apply_live_decrease_bucket_plan`
(close.rs:477), which calls `decrease_remaining_allocated_atoms` (close.rs:455, stated in
`Interface/CloseExit.lean`), `apply_terminal_finalize_bucket_plan_vnext` (terminal.rs:586) and
`candidate_enter_terminal_margin_vnext` (terminal.rs:39). The ring applier
`apply_trader_ring_plan` and the margin encoder are kept opaque at extraction: the statements
hold on every input on which they return, and take their answers. A trader bucket is read
through the fields the appliers write and through the rest of its fields (`keep`); a margin
through its status and revision and the rest of its fields (`keepM`).

No extracted body: `Refines` states what the extracted functions return; the extracted code and the
proofs that it satisfies it are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Interface.BucketApply
open RealSpec.BucketApply

/-- A ring of a trader bucket as `apply_trader_ring_plan` reads and writes it: its 50 cells, its
    mature amount, its cursor and its maturity slot. -/
abbrev Ring := Array Std.U64 50#usize × Std.U64 × Std.U8 × Std.U64

/-- The lifecycle of a market, its eight variants in declaration order. -/
inductive Lifecycle where
  | Unfunded
  | Active
  | CloseOnly
  | SafetyOnly
  | Settled
  | CancelledUnfunded
  | InitialLpPending
  | Closed
  deriving DecidableEq

/-- The lifecycles from which a market enters its terminal state. -/
def Lifecycle.canSettle : Lifecycle → Bool
  | .Unfunded => false
  | .Active => true
  | .CloseOnly => true
  | .SafetyOnly => true
  | .Settled => false
  | .CancelledUnfunded => false
  | .InitialLpPending => false
  | .Closed => false

/-- The extracted functions, the opaque ring applier and margin encoder, with an abstract
    `EngineError` `E` read through `code`, and abstract accounts and plans read through their
    fields: a bucket `B`, a position `P`, a margin `M`, a live close plan `L`, a terminal finalize
    plan `T` and a ring plan `R`. -/
structure Model where
  E : Type
  code : E → Nat
  B : Type
  K : Type
  P : Type
  M : Type
  KM : Type
  L : Type
  T : Type
  R : Type
  Bytes : Type
  free : B → Std.U64
  allocated : B → Std.U64
  unsettled : B → Std.U8
  rev : B → Std.U64
  owner : B → Ring
  fee : B → Ring
  /-- A bucket's fields other than the free and allocated atoms, the open unsettled count, the
      revision and the two rings. -/
  keep : B → K
  lFree : L → Std.U64
  lRev : L → Std.U64
  lOwner : L → R
  lFee : L → R
  tRev : T → Std.U64
  tOwner : T → R
  tFee : T → R
  size : P → Std.I64
  pAllocated : P → Std.U64
  status : M → Lifecycle
  mrev : M → Std.U64
  /-- A margin's fields other than its status and revision. -/
  keepM : M → KM
  /-- The margin settled, with its revision plus one (`0` on an overflow). -/
  settled : M → M
  /-- `apply_trader_ring_plan`, opaque, on a ring and a ring plan. -/
  ring : Ring → R → Result Ring
  /-- `MarketMarginVNext::encode`, opaque. -/
  encode : M → Result (core.result.Result Bytes E)
  apply_live_close_full_bucket_plan : B → L → Result B
  apply_live_decrease_bucket_plan : B → P → Std.U64 → L → Result (core.result.Result B E)
  apply_terminal_finalize_bucket_plan_vnext : B → T → Result B
  candidate_enter_terminal_margin_vnext : M → Result (core.result.Result M E)

/-- What each function returns. The appliers, when the ring applier returns `o` on the owner ring
    and `f` on the fee ring: a full close writes the plan's free atoms, no allocated atom, no open
    unsettled position, the plan's revision and the two rings, and no other field; a decrease
    does the same with the allocated atoms `RealSpec.CloseExit.remaining` keeps and one open
    unsettled position, or is refused with `InvalidArgument` (`2^32`) where `remaining` refuses;
    a terminal finalize writes the plan's revision and the two rings, and no other field. The
    terminal entry, when the margin encoder
    returns, is `RealSpec.BucketApply.enterTerminal`, and a successful entry returns `settled`,
    which is `Settled`, keeps every other field, and has the revision the specification gives. -/
structure Refines (m : Model) : Prop where
  close_full : ∀ b l o f, m.ring (m.owner b) (m.lOwner l) = ok o →
    m.ring (m.fee b) (m.lFee l) = ok f →
    ∃ nb, m.apply_live_close_full_bucket_plan b l = ok nb ∧ m.free nb = m.lFree l ∧
      (m.allocated nb).val = 0 ∧ (m.unsettled nb).val = 0 ∧ m.rev nb = m.lRev l ∧
      m.owner nb = o ∧ m.fee nb = f ∧ m.keep nb = m.keep b
  decrease : ∀ b p q l o f, m.ring (m.owner b) (m.lOwner l) = ok o →
    m.ring (m.fee b) (m.lFee l) = ok f →
    ∃ r, m.apply_live_decrease_bucket_plan b p q l = ok r ∧
      (RealSpec.CloseExit.remaining (m.pAllocated p).val (m.size p).val.natAbs q.val = none →
        ∃ e, r = .Err e ∧ m.code e = 2 ^ 32) ∧
      (∀ v, RealSpec.CloseExit.remaining (m.pAllocated p).val (m.size p).val.natAbs q.val =
          some v →
        ∃ nb, r = .Ok nb ∧ m.free nb = m.lFree l ∧ (m.allocated nb).val = v ∧
          (m.unsettled nb).val = 1 ∧ m.rev nb = m.lRev l ∧ m.owner nb = o ∧ m.fee nb = f ∧
          m.keep nb = m.keep b)
  finalize : ∀ b t o f, m.ring (m.owner b) (m.tOwner t) = ok o →
    m.ring (m.fee b) (m.tFee t) = ok f →
    ∃ nb, m.apply_terminal_finalize_bucket_plan_vnext b t = ok nb ∧ m.free nb = m.free b ∧
      m.allocated nb = m.allocated b ∧ m.unsettled nb = m.unsettled b ∧ m.rev nb = m.tRev t ∧
      m.owner nb = o ∧ m.fee nb = f ∧ m.keep nb = m.keep b
  enter : ∀ g, (∀ x, ∃ r, m.encode x = ok r) →
    Interface.Refines m.code (m.candidate_enter_terminal_margin_vnext g) (fun c => (m.mrev c).val)
      (enterTerminal (m.status g).canSettle (m.mrev g).val
        (Interface.SettlerExpiry.encAnswer m.code (m.encode (m.settled g))))
  enter_settled : ∀ g c, (∀ x, ∃ r, m.encode x = ok r) →
    m.candidate_enter_terminal_margin_vnext g = ok (.Ok c) → c = m.settled g
  settled_status : ∀ g, m.status (m.settled g) = .Settled
  settled_keeps : ∀ g, m.keepM (m.settled g) = m.keepM g

end Interface.BucketApply
