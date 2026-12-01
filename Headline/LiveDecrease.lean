/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Interface.LiveDecrease
public import Headline.LiveClose

/-!
# Headline theorems on the extracted live decrease planner `plan_live_decrease`

Headline theorems on the extracted live decrease planner `plan_live_decrease`, from
`Interface.LiveDecrease` and the specification of `Spec/LiveDecrease.lean`.

Rust source: `accounting/close.rs` under `programs/engine/src` at commit f1d121a7, as
`Interface.LiveDecrease` gives it.

The theorems take the `Refines` statements of `Interface.LiveDecrease` as hypotheses; the extracted
code and the proofs that it satisfies them are kept outside this repository.
-/

@[expose] public section
open Aeneas Aeneas.Std Result

namespace Headline.LiveDecrease
open Interface.LiveDecrease
open RealSpec.LiveClose
open RealSpec.LiveDecrease
open RealSpec.OpenAllocation (Margin)
open RealSpec.LiveLiability (Cand)

/-- For a reduction below the absolute size, the slice's share of the allocation is at most the
    allocation. -/
theorem share_le {a : Nat} {S : Int} {r : Nat} (h : r < S.natAbs) : share a S r ≤ a := by
  unfold share
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_comm S.natAbs a]
  exact Nat.mul_le_mul_left a (by omega)

/-- A position the decrease accepts was reduced by a positive amount below its absolute size,
    and keeps its allocation less the slice's share. -/
theorem resizeOf_ok {p : Position} {reduce : Nat} {n : RealSpec.DecreaseM.Next} {rem : Nat}
    (h : resizeOf p reduce = .ok (n, rem)) :
    reduce ≠ 0 ∧ reduce < p.pos.size.natAbs ∧
      rem = p.allocated - share p.allocated p.pos.size reduce := by
  unfold resizeOf at h
  rcases e : RealSpec.DecreaseM.decrease ⟨p.pos, p.rev⟩ reduce with c | n'
  · rw [e] at h; cases h
  rw [e] at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  unfold RealSpec.DecreaseM.decrease at e
  dsimp only at e
  rcases e5 : RealSpec.PositionShape.shape p.pos with x | ⟨⟩
  · rw [e5] at e; cases e
  rw [e5] at e
  dsimp only at e
  obtain ⟨h6, -⟩ := Headline.LiveClose.ite_err e
  exact ⟨by omega, by omega, h.2.symm⟩

variable {g : Margin} {cl : Bool} {s : Solvency} {t : RealSpec.LiveClose.Bucket} {p : Position}
  {sS sT sP sSP : Bool} {vault reduce : Nat} {delta : Int} {price : Nat} {index : Int}
  {pLo pHi dec iss : Nat} {enc : Option Nat}

/-- A position whose shape check refuses with `k` is refused with `k`. -/
theorem decrease_shape {k : Nat} (h : RealSpec.PositionShape.shape p.pos = .error k) :
    decrease g cl s t p sS sT sP sSP vault reduce delta price index pLo pHi dec iss enc =
      .error k := by
  unfold decrease resizeOf RealSpec.DecreaseM.decrease
  simp only [h]

/-- Once the shape check passes, a reduction of 0 or of at least the position's absolute size is
    refused with `InvalidArgument` (code `2^32`). -/
theorem decrease_invalid (hs : RealSpec.PositionShape.shape p.pos = .ok ())
    (hr : reduce = 0 ∨ p.pos.size.natAbs ≤ reduce) :
    decrease g cl s t p sS sT sP sSP vault reduce delta price index pLo pHi dec iss enc =
      .error RealSpec.DecreaseM.INVALID_ARGUMENT := by
  unfold decrease resizeOf RealSpec.DecreaseM.decrease
  simp only [hs, if_pos hr]

/-- Once the decrease of the position is accepted, a refusal of the encoder with `k` is the
    decrease's refusal. -/
theorem decrease_encoder {n : RealSpec.DecreaseM.Next} {rem k : Nat}
    (hr : resizeOf p reduce = .ok (n, rem)) :
    decrease g cl s t p sS sT sP sSP vault reduce delta price index pLo pHi dec iss (some k) =
      .error k := by
  unfold decrease
  simp only [hr]

/-- An accepted decrease is the close of the slice: the position's decrease is accepted, the
    encoder succeeds, the resized position gives the live liability candidate `l`, and the plan is
    the close of the slice, in a bucket holding the share as allocation, with `l` and the
    position's own final nonce. -/
theorem decrease_ok {c : Close}
    (h : decrease g cl s t p sS sT sP sSP vault reduce delta price index pLo pHi dec iss enc =
      .ok c) :
    ∃ n l, resizeOf p reduce = .ok (n, p.allocated - share p.allocated p.pos.size reduce) ∧
      enc = none ∧
      RealSpec.LiveLiability.resize s.solv sSP p.pos (resized p.pos n) price index none = .ok l ∧
      close g cl s { t with allocated := share p.allocated p.pos.size reduce } (slice p reduce)
        sS sT sP sSP vault delta price index pLo pHi dec iss p.finalNonce (some l) = .ok c := by
  unfold decrease at h
  rcases e1 : resizeOf p reduce with c1 | ⟨n, rem⟩
  · rw [e1] at h; cases h
  rw [e1] at h
  obtain ⟨-, -, hrem⟩ := resizeOf_ok e1
  cases enc with
  | some k => cases h
  | none =>
    dsimp only at h
    rcases e2 : RealSpec.LiveLiability.resize s.solv sSP p.pos (resized p.pos n) price index
      none with c2 | l
    · rw [e2] at h; cases h
    rw [e2] at h
    exact ⟨n, l, by rw [hrem], rfl, e2, h⟩

/-- What an accepted decrease plans, by the specification (`close_ok` on the slice): the slice
    takes the share `⌊allocated · reduce / |size|⌋` of the position's allocation, at most the
    allocation, and the position keeps the rest; the owner's claim and the fee claim make up the
    gross claim, paid in atoms at the high price (rounded down), at most the backing after the
    debit and added to the claims payable; the margin's backing, the claims payable and the
    bucket's free atoms after the plan are those before plus the share; the allocated total drops
    by the share; the debit is at most the bucket's free atoms plus the share; the slice is
    finalized at the position's next nonce with no beneficiary reward. -/
theorem decrease_accepted_spec {c : Close}
    (h : decrease g cl s t p sS sT sP sSP vault reduce delta price index pLo pHi dec iss enc =
      .ok c) :
    share p.allocated p.pos.size reduce ≤ p.allocated ∧
    share p.allocated p.pos.size reduce + (p.allocated - share p.allocated p.pos.size reduce) =
      p.allocated ∧
    c.ownerClaim + c.feeClaim = c.grossClaim ∧
    payout c.gross pHi dec = .ok c.grossClaim ∧
    payout c.fee pHi dec = .ok c.feeClaim ∧
    c.grossClaim ≤ g.backing + c.debited ∧
    c.claims = g.claims + c.grossClaim ∧
    c.backing + c.claims + c.free =
      g.backing + g.claims + t.free + share p.allocated p.pos.size reduce ∧
    c.alloc + share p.allocated p.pos.size reduce = g.alloc ∧
    c.debited ≤ t.free + share p.allocated p.pos.size reduce ∧
    c.finalNonce = p.finalNonce + 1 ∧ c.finalized = true ∧ c.reward = 0 := by
  obtain ⟨n, l, e1, -, -, hc⟩ := decrease_ok h
  obtain ⟨-, hlt, -⟩ := resizeOf_ok e1
  have hle := share_le (a := p.allocated) hlt
  have k := Headline.LiveClose.close_ok hc
  exact ⟨hle, by omega, k.1, k.2.1, k.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.2.2.2.1,
    k.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.2.2.1,
    k.2.2.2.2.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ### On the extracted planner -/

variable {m : Model}

/-- On every input on which the encoder answers, `plan_live_decrease` returns: no panic, no
    failed arithmetic check, no divergence. -/
theorem decrease_returns (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket) (p : m.Pos)
    (vault reduce : Std.U64) (delta : Std.I128) (price : Std.U64) (index : Std.I128)
    (pLo pHi : Std.U128) (d : Std.U8) (issue : Std.U64) {enc : Option Nat}
    (he : m.encodes p reduce enc) :
    ∃ r, m.plan_live_decrease g s t p vault reduce delta price index pLo pHi d issue = ok r := by
  obtain ⟨r, hr, -⟩ := h.decrease g s t p vault reduce delta price index pLo pHi d issue enc he
  exact ⟨r, hr⟩

/-- What an accepted `plan_live_decrease` plans (`decrease_accepted_spec`), on the accounts read
    through the model. -/
theorem decrease_accepted (h : Refines m) {g : m.Margin} {s : m.Solv} {t : m.Bucket} {p : m.Pos}
    {vault reduce : Std.U64} {delta : Std.I128} {price : Std.U64} {index : Std.I128}
    {pLo pHi : Std.U128} {d : Std.U8} {issue : Std.U64} {enc : Option Nat} {x : m.Dec}
    (he : m.encodes p reduce enc)
    (hx : m.plan_live_decrease g s t p vault reduce delta price index pLo pHi d issue =
      ok (.Ok x)) :
    let P := m.position p
    let sh := share P.allocated P.pos.size reduce.val
    sh ≤ P.allocated ∧ sh + (P.allocated - sh) = P.allocated ∧
    (m.plan x).ownerClaim + (m.plan x).feeClaim = (m.plan x).grossClaim ∧
    payout (m.plan x).gross pHi.val d.val = .ok (m.plan x).grossClaim ∧
    payout (m.plan x).fee pHi.val d.val = .ok (m.plan x).feeClaim ∧
    (m.plan x).grossClaim ≤ (m.margin g).backing + (m.plan x).debited ∧
    (m.plan x).claims = (m.margin g).claims + (m.plan x).grossClaim ∧
    (m.plan x).backing + (m.plan x).claims + (m.plan x).free =
      (m.margin g).backing + (m.margin g).claims + (m.bucket t).free + sh ∧
    (m.plan x).alloc + sh = (m.margin g).alloc ∧
    (m.plan x).debited ≤ (m.bucket t).free + sh ∧
    (m.plan x).finalNonce = P.finalNonce + 1 ∧ (m.plan x).finalized = true ∧
    (m.plan x).reward = 0 :=
  decrease_accepted_spec
    ((h.decrease g s t p vault reduce delta price index pLo pHi d issue enc he).ok_spec hx)

/-- Once the position's shape check passes, a reduction of 0 or of at least the position's
    absolute size is refused with `InvalidArgument` (code `2^32`). -/
theorem decrease_invalid_argument (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket)
    (p : m.Pos) (vault reduce : Std.U64) (delta : Std.I128) (price : Std.U64) (index : Std.I128)
    (pLo pHi : Std.U128) (d : Std.U8) (issue : Std.U64) {enc : Option Nat}
    (he : m.encodes p reduce enc)
    (hs : RealSpec.PositionShape.shape (m.position p).pos = .ok ())
    (hr : reduce.val = 0 ∨ (m.position p).pos.size.natAbs ≤ reduce.val) :
    ∃ e, m.plan_live_decrease g s t p vault reduce delta price index pLo pHi d issue =
      ok (.Err e) ∧ m.code e = 2 ^ 32 :=
  (h.decrease g s t p vault reduce delta price index pLo pHi d issue enc he).spec_err
    (decrease_invalid hs hr)

/-- Once the position's decrease is accepted, a refusal of the encoder with the code `k` is
    returned as it is. -/
theorem decrease_encoder_refused (h : Refines m) (g : m.Margin) (s : m.Solv) (t : m.Bucket)
    (p : m.Pos) (vault reduce : Std.U64) (delta : Std.I128) (price : Std.U64) (index : Std.I128)
    (pLo pHi : Std.U128) (d : Std.U8) (issue : Std.U64) {k : Nat} {n : RealSpec.DecreaseM.Next}
    {rem : Nat} (he : m.encodes p reduce (some k))
    (hr : resizeOf (m.position p) reduce.val = .ok (n, rem)) :
    ∃ e, m.plan_live_decrease g s t p vault reduce delta price index pLo pHi d issue =
      ok (.Err e) ∧ m.code e = k :=
  (h.decrease g s t p vault reduce delta price index pLo pHi d issue (some k) he).spec_err
    (decrease_encoder hr)

end Headline.LiveDecrease
