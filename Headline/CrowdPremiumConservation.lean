/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/
module
public import Headline.OpenFee

/-!
# Where the crowd premium goes: one debit and conservation

The wrapper adds the premium `C` to the spread cost `S` (`programs/colada-wrapper/src/instructions/
collateral_vnext.rs:3601-3603`, refused with `ExecutionBoundsExceeded` past `u64`) and passes
`S + C` as the pool cost of `candidate_open_allocation_with_pool_fee` or
`candidate_increase_allocation_with_pool_fee` (`programs/engine/src/accounting/position.rs`
:103 and :186), which charge it through `candidate_open_pool_fee` (:4), specified by
`Spec.OpenFee.poolFee`. The engine never receives `C` apart from `S`. On that specification,
program commit 5b65de6c:

* `debit_premium`, `poolFee_premium`, `openWithFee_premium`, `increaseWithFee_premium`: the same
  fee, Open or Increase with and without the premium charges the same protocol and creator
  atoms; the debit grows by `d(T + S + C) − d(T + S)` atoms, at least 0 and at most the premium's
  own debit `d(C)`, rounded up once on the sum; the backing gets exactly those atoms and the
  bucket's free atoms pay them; every other field of the margin, the bucket and the claims is the
  same (`Moves`); the allocation does not read the pool cost;
* `pool_fee_premium`, `open_with_fee_premium`, `increase_with_fee_premium`: the same on any model
  that refines `Interface.OpenFee`, so on the extracted functions where an instance exists;
* `poolFee_conserves`, `pool_fee_conserves`: the bucket's free atoms, the backing and the payable
  claims sum to the same total before and after.

The rounding of the premium and an Open whose lead stays in the free part:
`Headline.CrowdPremiumRounding`.

Not in the engine, read from the wrapper only: the sum `S + C` and its refusal (:3601-3603); the
refusal of an order fill with `C > 0` (:3598-3600); the premium passed to the session
authorization (:2585); the check against the backing without the premium (:3337-3345); and that
no other instruction pays `C` out, a statement on the whole program. The position and the live
liability candidates take no premium argument (`candidate_increase_position_at`,
`candidate_open_live_liability`, `candidate_resize_live_liability`); that the wrapper writes them
the same with and without `C` is read from its source. Statements on the specifications and on
any model that refines `Interface.OpenFee`; they do not establish that the wrapper passes
`S + C`, nor anything about an instruction other than these three functions.
-/

@[expose] public section

namespace Headline.CrowdPremiumConservation
open Spec.OpenFee RealSpec.OpenAllocation

/-! ## One debit -/

/-- A quotient rounded up does not decrease when its numerator grows. -/
theorem ceilDiv_mono {x y d : Nat} (h : x ≤ y) :
    ColadaEngineM.ceilDiv x d ≤ ColadaEngineM.ceilDiv y d := by
  unfold ColadaEngineM.ceilDiv
  exact Nat.div_le_div_right (by omega)

/-- A quotient rounded up of a sum is at most the sum of the quotients rounded up. -/
theorem ceilDiv_add_le (x y d : Nat) (hd : 0 < d) :
    ColadaEngineM.ceilDiv (x + y) d ≤ ColadaEngineM.ceilDiv x d + ColadaEngineM.ceilDiv y d := by
  have hx := Headline.OpenFee.ceilDiv_bounds x d hd
  have hy := Headline.OpenFee.ceilDiv_bounds y d hd
  have hxy := Headline.OpenFee.ceilDiv_bounds (x + y) d hd
  have h : ColadaEngineM.ceilDiv (x + y) d * d <
      (ColadaEngineM.ceilDiv x d + ColadaEngineM.ceilDiv y d + 1) * d := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega
  have h2 := Nat.lt_of_mul_lt_mul_right h
  omega

/-- The debit of a charge `q` with the premium `c` added, against the same charge without it: it
    does not decrease, and it grows by at most the premium's own debit. -/
theorem debit_premium (q c p s : Nat) (hp : 0 < p) :
    debitAtoms q p s ≤ debitAtoms (q + c) p s ∧
      debitAtoms (q + c) p s ≤ debitAtoms q p s + debitAtoms c p s := by
  unfold debitAtoms
  have hd : 0 < p * 1000000 := Nat.mul_pos hp (by decide)
  have e : (q + c) * s * 2 ^ 64 = q * s * 2 ^ 64 + c * s * 2 ^ 64 := by
    rw [Nat.add_mul, Nat.add_mul]
  rw [e]
  exact ⟨ceilDiv_mono (Nat.le_add_right _ _), ceilDiv_add_le _ _ _ hd⟩

/-- What the premium `C` changes between two accepted fee answers at the low price `plo` and `dec`
    decimals, `(g1, t1, k1)` with the pool cost `S + C` and `(g0, t0, k0)` with `S`: the same
    protocol and creator atoms; the charge grows by `C`; the debit grows by at least 0 and at
    most the premium's own debit `debitAtoms C plo (10 ^ dec)`; the backing gets exactly that
    growth and the bucket's free atoms pay it; the payable claims and every other field of the
    margin and of the bucket are the same. -/
def Moves (C plo dec : Nat) : Margin × Bucket × Charge → Margin × Bucket × Charge → Prop
  | (g1, t1, k1), (g0, t0, k0) =>
    k1.protocol = k0.protocol ∧ k1.creator = k0.creator ∧ k1.quote = k0.quote + C ∧
      k0.debit ≤ k1.debit ∧ k1.debit ≤ k0.debit + debitAtoms C plo (10 ^ dec) ∧
      g1.backing = g0.backing + (k1.debit - k0.debit) ∧ g1.claims = g0.claims ∧
      t1.free + (k1.debit - k0.debit) = t0.free ∧
      g1 = { g0 with backing := g1.backing } ∧ t1 = { t0 with free := t1.free }

/-- The Open fee with the pool cost `S + C` against the same fee with `S`, both accepted: what
    `Moves` states (the protocol and creator atoms are functions of the notional and the fee
    parameters only, the debit is rounded up once on the sum). -/
theorem poolFee_premium {g : Margin} {t : Bucket} {cs n S C tf ps plo phi dec : Nat}
    {r1 r0 : Margin × Bucket × Charge}
    (h1 : poolFee g t cs n (S + C) tf ps plo phi dec = .ok r1)
    (h0 : poolFee g t cs n S tf ps plo phi dec = .ok r0) : Moves C plo dec r1 r0 := by
  obtain ⟨g1, t1, k1⟩ := r1
  obtain ⟨g0, t0, k0⟩ := r0
  obtain ⟨hplo, -, -, -, -, hq1, -, hd1, hp1, hc1, hpc1, hdf1, ht1, hg1⟩ :=
    Headline.OpenFee.poolFee_ok h1
  obtain ⟨-, -, -, -, -, hq0, -, hd0, hp0, hc0, hpc0, hdf0, ht0, hg0⟩ :=
    Headline.OpenFee.poolFee_ok h0
  have hp : k1.protocol = k0.protocol := by rw [hp1, hp0]
  have hc : k1.creator = k0.creator := by rw [hc1, hc0]
  have hq : k1.quote = k0.quote + C := by rw [hq1, hq0, Nat.add_assoc]
  have hdeb := debit_premium k0.quote C plo (10 ^ dec) hplo
  rw [← hq, ← hd1, ← hd0] at hdeb
  simp only [Moves]
  refine ⟨hp, hc, hq, hdeb.1, hdeb.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg1, hg0]
    show g.backing + (k1.debit - k1.protocol - k1.creator) =
      g.backing + (k0.debit - k0.protocol - k0.creator) + (k1.debit - k0.debit)
    rw [hp, hc]
    omega
  · rw [hg1, hg0]
    show g.claims + k1.protocol + k1.creator = g.claims + k0.protocol + k0.creator
    rw [hp, hc]
  · rw [ht1, ht0]
    show t.free - k1.debit + (k1.debit - k0.debit) = t.free - k0.debit
    omega
  · rw [hg1, hg0, hp, hc]
  · rw [ht1, ht0]

/-- The Open with its fee, `openWithFee`, with the pool cost `S + C` against `S`, both accepted:
    the allocation does not read the pool cost, and the two fees on it differ as `Moves`
    states. -/
theorem openWithFee_premium {g : Margin} {t : Bucket} {same : Bool}
    {cs vault a n S C tf ps plo phi dec : Nat} {r1 r0 : Margin × Bucket × Charge}
    (h1 : openWithFee g t same cs vault a n (S + C) tf ps plo phi dec = .ok r1)
    (h0 : openWithFee g t same cs vault a n S tf ps plo phi dec = .ok r0) :
    Moves C plo dec r1 r0 := by
  unfold openWithFee at h1 h0
  cases hk : openAllocation g t same vault a with
  | error e => rw [hk] at h1; cases h1
  | ok x =>
    obtain ⟨g', t', k⟩ := x
    rw [hk] at h1 h0
    exact poolFee_premium h1 h0

/-- The Increase with its fee, `increaseWithFee`, with the pool cost `S + C` against `S`, both
    accepted: the checks and the allocation do not read the pool cost, and the two fees on the
    same margin and bucket differ as `Moves` states. -/
theorem increaseWithFee_premium {g : Margin} {t : Bucket} {same : Bool}
    {shp : Except Nat Unit} {pa cs vault a n S C tf ps plo phi dec : Nat}
    {r1 r0 : Margin × Bucket × Charge}
    (h1 : increaseWithFee g t same shp pa cs vault a n (S + C) tf ps plo phi dec = .ok r1)
    (h0 : increaseWithFee g t same shp pa cs vault a n S tf ps plo phi dec = .ok r0) :
    Moves C plo dec r1 r0 := by
  obtain ⟨g1, t1, k1⟩ := r1
  obtain ⟨g0, t0, k0⟩ := r0
  exact poolFee_premium (Headline.OpenFee.increaseWithFee_ok h1).2.2.2.2.2.2.2.2.2
    (Headline.OpenFee.increaseWithFee_ok h0).2.2.2.2.2.2.2.2.2

/-- Conservation: an accepted Open fee moves atoms only between the bucket's free atoms, the
    backing and the payable claims, whose sum is the same before and after. -/
theorem poolFee_conserves {g : Margin} {t : Bucket} {cs n c tf ps plo phi dec : Nat}
    {g' : Margin} {t' : Bucket} {k : Charge}
    (h : poolFee g t cs n c tf ps plo phi dec = .ok (g', t', k)) :
    g'.backing + g'.claims + t'.free = g.backing + g.claims + t.free := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hpc, hdf, ht, hg⟩ := Headline.OpenFee.poolFee_ok h
  rw [hg, ht]
  show g.backing + (k.debit - k.protocol - k.creator) + (g.claims + k.protocol + k.creator) +
    (t.free - k.debit) = g.backing + g.claims + t.free
  omega

/-! ## On the function that charges the premium -/

section Extracted
open Aeneas Aeneas.Std Result Interface.OpenFee

variable {m : Model}

/-- `candidate_open_pool_fee` on any model that refines `Interface.OpenFee`, called with the pool
    cost `c1 = c0 + C` and with `c0`, both accepted: the two candidates, read as margin, bucket
    and charge, differ as `Moves` states. -/
theorem pool_fee_premium (h : Refines m) {a : m.A} {n c1 c0 : Std.U64} {tf ps : Std.U16}
    {plo phi : Std.U128} {dec : Std.U8} {C : Nat} {o1 o0 : m.O} (hc : c1.val = c0.val + C)
    (h1 : m.candidate_open_pool_fee a n c1 tf ps plo phi dec = ok (.Ok o1))
    (h0 : m.candidate_open_pool_fee a n c0 tf ps plo phi dec = ok (.Ok o0)) :
    Moves C plo.val dec.val (m.rdO o1) (m.rdO o0) := by
  have hs1 := (h.pool_fee a n c1 tf ps plo phi dec).ok_spec h1
  have hs0 := (h.pool_fee a n c0 tf ps plo phi dec).ok_spec h0
  rw [hc] at hs1
  exact poolFee_premium hs1 hs0

/-- `candidate_open_allocation_with_pool_fee`, which the wrapper calls with the spread cost plus
    the premium, against the same call with `c0`, both accepted: the two candidates differ as
    `Moves` states. -/
theorem open_with_fee_premium (h : Refines m) {g : m.G} {t : m.T} {vault a n c1 c0 : Std.U64}
    {tf ps : Std.U16} {plo phi : Std.U128} {dec : Std.U8} {C : Nat} {o1 o0 : m.O}
    (hc : c1.val = c0.val + C)
    (h1 : m.candidate_open_allocation_with_pool_fee g t vault a n c1 tf ps plo phi dec =
      ok (.Ok o1))
    (h0 : m.candidate_open_allocation_with_pool_fee g t vault a n c0 tf ps plo phi dec =
      ok (.Ok o0)) :
    Moves C plo.val dec.val (m.rdO o1) (m.rdO o0) := by
  have hs1 := (h.open_with_fee g t vault a n c1 tf ps plo phi dec).ok_spec h1
  have hs0 := (h.open_with_fee g t vault a n c0 tf ps plo phi dec).ok_spec h0
  rw [hc] at hs1
  exact openWithFee_premium hs1 hs0

/-- `candidate_increase_allocation_with_pool_fee`, which the wrapper calls with the spread cost
    plus the premium, against the same call with `c0`, both accepted: the two candidates differ as
    `Moves` states. -/
theorem increase_with_fee_premium (h : Refines m) {g : m.G} {t : m.T} {p : m.P}
    {vault a n c1 c0 : Std.U64} {tf ps : Std.U16} {plo phi : Std.U128} {dec : Std.U8} {C : Nat}
    {o1 o0 : m.O} (hc : c1.val = c0.val + C)
    (h1 : m.candidate_increase_allocation_with_pool_fee g t p vault a n c1 tf ps plo phi dec =
      ok (.Ok o1))
    (h0 : m.candidate_increase_allocation_with_pool_fee g t p vault a n c0 tf ps plo phi dec =
      ok (.Ok o0)) :
    Moves C plo.val dec.val (m.rdO o1) (m.rdO o0) := by
  have hs1 := (h.increase_with_fee g t p vault a n c1 tf ps plo phi dec).ok_spec h1
  have hs0 := (h.increase_with_fee g t p vault a n c0 tf ps plo phi dec).ok_spec h0
  rw [hc] at hs1
  exact increaseWithFee_premium hs1 hs0

/-- `candidate_open_pool_fee` on any model that refines `Interface.OpenFee`, accepted: the
    bucket's free atoms, the backing and the payable claims sum to the same total before and
    after. -/
theorem pool_fee_conserves (h : Refines m) {a : m.A} {n c : Std.U64} {tf ps : Std.U16}
    {plo phi : Std.U128} {dec : Std.U8} {o : m.O}
    (hx : m.candidate_open_pool_fee a n c tf ps plo phi dec = ok (.Ok o)) :
    (m.rdG (m.outMargin o)).backing + (m.rdG (m.outMargin o)).claims +
        (m.rdT (m.outBucket o)).free =
      (m.rdG (m.margin a)).backing + (m.rdG (m.margin a)).claims + (m.rdT (m.bucket a)).free := by
  have hs := (h.pool_fee a n c tf ps plo phi dec).ok_spec hx
  unfold Model.rdO at hs
  exact poolFee_conserves hs

end Extracted

/-! ## Concrete inputs -/

/-- A margin of 1,000,000 recognized atoms with nothing allocated, no backing, no claims. -/
def feeMargin : Margin := ⟨true, 0, 1000000, 0, 0, 0, 0, 0⟩

/-- A bucket of 1,000,000 free atoms. -/
def feeBucket : Bucket := ⟨1000000, 0, 0, 0⟩

/-- The hypotheses of `poolFee_premium` hold together: an Open of 100 USDC at a trader fee of
    1,000 centi-bps, a protocol share of 2,000 bps, the price 1 and 6 decimals, with no spread cost
    and a premium of 5,000; the debits are 100,000 and 105,000 atoms. -/
theorem poolFee_premium_witness :
    (poolFee feeMargin feeBucket 0 100000000 (0 + 5000) 1000 2000 (2 ^ 64) (2 ^ 64) 6).toOption.map
        (fun r => r.2.2.debit) = some 105000 ∧
      (poolFee feeMargin feeBucket 0 100000000 0 1000 2000 (2 ^ 64) (2 ^ 64) 6).toOption.map
        (fun r => r.2.2.debit) = some 100000 := by
  decide +kernel

/-- A margin of 1,000,000 recognized atoms of which 200,000 are allocated, at revision 1. -/
def heldMargin : Margin := ⟨true, 0, 1000000, 0, 200000, 0, 0, 1⟩

/-- A bucket with one open position holding 200,000 allocated atoms and 800,000 free atoms. -/
def heldBucket : Bucket := ⟨800000, 200000, 1, 1⟩

/-- The hypotheses of `openWithFee_premium` hold together: an Open allocating 200,000 atoms, with
    the fee of `poolFee_premium_witness`; the debits are 105,000 and 100,000 atoms. -/
theorem openWithFee_premium_witness :
    (openWithFee feeMargin feeBucket true 0 1000000 200000 100000000 (0 + 5000) 1000 2000
        (2 ^ 64) (2 ^ 64) 6).toOption.map (fun r => r.2.2.debit) = some 105000 ∧
      (openWithFee feeMargin feeBucket true 0 1000000 200000 100000000 0 1000 2000 (2 ^ 64)
        (2 ^ 64) 6).toOption.map (fun r => r.2.2.debit) = some 100000 := by
  decide +kernel

/-- The hypotheses of `increaseWithFee_premium` hold together: an Increase of 100,000 atoms on
    the position of `heldBucket`, with the fee of `poolFee_premium_witness`; the debits are
    105,000 and 100,000 atoms. -/
theorem increaseWithFee_premium_witness :
    (increaseWithFee heldMargin heldBucket true (.ok ()) 200000 0 1000000 100000 100000000
        (0 + 5000) 1000 2000 (2 ^ 64) (2 ^ 64) 6).toOption.map (fun r => r.2.2.debit) =
        some 105000 ∧
      (increaseWithFee heldMargin heldBucket true (.ok ()) 200000 0 1000000 100000 100000000 0
        1000 2000 (2 ^ 64) (2 ^ 64) 6).toOption.map (fun r => r.2.2.debit) = some 100000 := by
  decide +kernel

end Headline.CrowdPremiumConservation
