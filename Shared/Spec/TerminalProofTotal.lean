/-
Copyright (c) 2026 QuantuLabs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Colada Engine Contributors
-/

module
public import Shared.Spec.TerminalProof
public import Spec.Stop

/-!
# `validate_lifecycle` on every input

`Shared.Spec.TerminalProof.validateLifecycle` answers `validate_lifecycle`
(`programs/shared/src/terminal_proof.rs:130`, program commit 5b65de6c) with safe reads: a byte
past the end of its slice fails the test. The Rust function reads its bytes in the order of its
`||` chain, each read made only when every earlier test passed: `market[9]`, `runtime[9]`, the
range `runtime[360..362]`, `runtime[362]`, `runtime[363]`, `view[9]` and `view[226]`. A read past
the end of its slice stops the function. `lifecycleStop` is the first such stop, if any
(`arrayOutOfBounds` for a byte, `panic` for the range), and `validateLifecycleTotal` is that stop,
or `validateLifecycle` when no read stops. `validateLifecycleTotal_of_le` shows that it is
`validateLifecycle` when the three slices have at least 10, 364 and 227 bytes.
-/

@[expose] public section

namespace Shared.Spec.TerminalProofTotal
open Shared.Spec.TerminalProof (Abi incompleteLifecycle validateLifecycle)

/-- The first read of `validate_lifecycle` past the end of its slice, if any. Each read is made
    only when every earlier test passed; a byte read past the end is `arrayOutOfBounds`, the
    range `runtime[360..362]` past the end is `panic`. -/
def lifecycleStop (market runtime view : List Nat) : Option RealSpec.Stop :=
  if market.length ≤ 9 then some .arrayOutOfBounds
  else if market[9]? ≠ some 4 then none
  else if runtime.length ≤ 9 then some .arrayOutOfBounds
  else if runtime[9]? ≠ some 2 then none
  else if runtime.length < 362 then some .panic
  else if ¬ (runtime[360]? = some 6 ∧ runtime[361]? = some 3) then none
  else if runtime.length ≤ 362 then some .arrayOutOfBounds
  else if ¬ (runtime[362]? = some 0 ∨ runtime[362]? = some 2) then none
  else if runtime.length ≤ 363 then some .arrayOutOfBounds
  else if runtime[363]? ≠ some 3 then none
  else if view.length ≤ 9 then some .arrayOutOfBounds
  else if view[9]? ≠ some 4 then none
  else if view.length ≤ 226 then some .arrayOutOfBounds
  else none

/-- `validate_lifecycle` on every input: the first read past the end of a slice, or else
    `validateLifecycle`. -/
def validateLifecycleTotal (market runtime view : List Nat) (obligationsZero : Bool) (abi : Abi) :
    Except RealSpec.Stop (Except Nat Unit) :=
  match lifecycleStop market runtime view with
  | some k => .error k
  | none => .ok (validateLifecycle market runtime view obligationsZero abi)

/-- With at least 10 market bytes, 364 runtime bytes and 227 view bytes, no read stops. -/
theorem lifecycleStop_of_le {market runtime view : List Nat} (hm : 10 ≤ market.length)
    (hr : 364 ≤ runtime.length) (hv : 227 ≤ view.length) :
    lifecycleStop market runtime view = none := by
  unfold lifecycleStop
  have h1 : ¬ market.length ≤ 9 := by omega
  have h2 : ¬ runtime.length ≤ 9 := by omega
  have h3 : ¬ runtime.length < 362 := by omega
  have h4 : ¬ runtime.length ≤ 362 := by omega
  have h5 : ¬ runtime.length ≤ 363 := by omega
  have h6 : ¬ view.length ≤ 9 := by omega
  have h7 : ¬ view.length ≤ 226 := by omega
  simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, ite_self]

/-- Inside the premise of `Shared.Interface.TerminalProof.Refines.validate_lifecycle`,
    `validateLifecycleTotal` is `validateLifecycle`. -/
theorem validateLifecycleTotal_of_le {market runtime view : List Nat} (oz : Bool) (abi : Abi)
    (hm : 10 ≤ market.length) (hr : 364 ≤ runtime.length) (hv : 227 ≤ view.length) :
    validateLifecycleTotal market runtime view oz abi =
      .ok (validateLifecycle market runtime view oz abi) := by
  unfold validateLifecycleTotal
  rw [lifecycleStop_of_le hm hr hv]

/-- Witness: three empty slices stop at the first read, `market[9]`. -/
theorem validateLifecycleTotal_empty :
    validateLifecycleTotal [] [] [] true .wrapper = .error .arrayOutOfBounds := rfl

/-- Witness: a market whose byte 9 is not 4 returns the wrapper's incomplete-lifecycle error
    without reading the empty runtime and view. -/
theorem validateLifecycleTotal_early :
    validateLifecycleTotal (List.replicate 10 0) [] [] true .wrapper = .ok (.error 75) := rfl

/-- Witness: a runtime of 10 bytes whose byte 9 is 2 stops at the range `runtime[360..362]`. -/
theorem validateLifecycleTotal_range_stop :
    validateLifecycleTotal (List.replicate 9 0 ++ [4]) (List.replicate 9 0 ++ [2]) [] true
      .matcher = .error .panic := rfl

/-- The market bytes of the witnesses: byte 9 is 4. -/
def witnessMarket : List Nat := List.replicate 9 0 ++ [4]

/-- The runtime bytes of the witnesses: byte 9 is 2, bytes 360 to 363 are 6, 3, 0 and 3. -/
def witnessRuntime : List Nat := List.replicate 9 0 ++ [2] ++ List.replicate 350 0 ++ [6, 3, 0, 3]

/-- The view bytes of the witnesses: byte 9 is 4, byte 226 is 3. -/
def witnessView : List Nat := List.replicate 9 0 ++ [4] ++ List.replicate 216 0 ++ [3]

/-- The witness slices have 10, 364 and 227 bytes and pass every test of `lifecycleDone` but the
    obligations. -/
theorem witness_bytes :
    witnessMarket.length = 10 ∧ witnessRuntime.length = 364 ∧ witnessView.length = 227 ∧
      Shared.Spec.TerminalProof.lifecycleDone witnessMarket witnessRuntime witnessView true =
        true ∧
      Shared.Spec.TerminalProof.lifecycleDone witnessMarket witnessRuntime witnessView false =
        false := by
  simp only [witnessMarket, witnessRuntime, witnessView, Shared.Spec.TerminalProof.lifecycleDone,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    List.getElem?_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.reduceAdd,
    Nat.reduceLT, Nat.reduceSub, Nat.lt_irrefl, ↓reduceIte, Option.some.injEq, Nat.reduceEqDiff,
    decide_true, decide_false, Bool.and_true, Bool.true_or, Bool.and_false, and_self]

/-- Witness: three slices inside the premise whose bytes pass every test, with the obligations
    zero, return `Ok`. -/
theorem validateLifecycleTotal_witness :
    validateLifecycleTotal witnessMarket witnessRuntime witnessView true .wrapper =
      .ok (.ok ()) := by
  obtain ⟨hm, hr, hv, hd, -⟩ := witness_bytes
  rw [validateLifecycleTotal_of_le true .wrapper (by omega) (by omega) (by omega)]
  simp only [validateLifecycle, hd, ↓reduceIte]

/-- Negative control: the same slices with the obligations not zero return the error. -/
theorem validateLifecycleTotal_obligations :
    validateLifecycleTotal witnessMarket witnessRuntime witnessView false .wrapper =
      .ok (.error 75) := by
  obtain ⟨hm, hr, hv, -, hd⟩ := witness_bytes
  rw [validateLifecycleTotal_of_le false .wrapper (by omega) (by omega) (by omega)]
  simp only [validateLifecycle, hd, Bool.false_eq_true, ↓reduceIte, incompleteLifecycle]

end Shared.Spec.TerminalProofTotal
